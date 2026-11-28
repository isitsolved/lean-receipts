"""Minimal make replacement, enough to build PARI/GP's Configure-generated Makefile without GNU make.

Usage: python3 pymake.py [-j N] [-C dir] target
Supports: variable assignments (=, :=, +=, ?=), $(VAR) / ${VAR} expansion, $@ $< $^ $$, rules with ':' or '::',
tab-indented recipes with '-' and '@' prefixes, line continuations.  Targets are built in dependency order, with
independent recipes run in parallel.  Every recipe line runs in /bin/sh from the Makefile's directory.
"""
import os
import re
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor

args = sys.argv[1:]
jobs, cwd = 1, '.'
while args and args[0].startswith('-'):
    if args[0] == '-j':
        jobs = int(args[1]); args = args[2:]
    elif args[0] == '-C':
        cwd = args[1]; args = args[2:]
    else:
        sys.exit(f"unknown option {args[0]}")
target = args[0]
os.chdir(cwd)

text = open('Makefile', encoding='utf-8', errors='replace').read().replace('\\\n', ' ')
vars_, rules = {}, {}
cur = None
for raw in text.split('\n'):
    if raw.startswith('\t'):
        if cur is not None:
            for t in cur:
                rules[t]['recipe'].append(raw[1:])
        continue
    line = raw.split('#', 1)[0].rstrip() if not raw.lstrip().startswith('\t') else raw
    if not line.strip():
        continue
    m = re.match(r'^\s*([A-Za-z0-9_.]+)\s*(\+=|:=|\?=|=)\s*(.*)$', line)
    if m and ':' not in m.group(1):
        name, op, val = m.groups()
        if op == '+=':
            vars_[name] = vars_.get(name, '') + ' ' + val
        elif op == '?=':
            vars_.setdefault(name, val)
        else:
            vars_[name] = val
        cur = None
        continue
    m = re.match(r'^([^:=]+?)\s*(::?)\s*(.*)$', line)
    if m:
        cur = []
        tgts, _, pre = m.groups()
        cur_raw = (tgts, pre)
        cur = [('RAW', tgts, pre)]
        # expansion of target names is deferred until all variables are known
        key = len(rules)
        rules[key] = {'targets': tgts, 'prereqs': pre, 'recipe': []}
        cur = [key]
        continue

env = dict(os.environ)
vars_.setdefault('RM', 'rm -f')
vars_.setdefault('MAKE', 'false')


def expand(s, auto=None, depth=0):
    if depth > 50:
        raise RuntimeError('expansion too deep: ' + s[:80])
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c == '$' and i + 1 < len(s):
            n = s[i + 1]
            if n == '$':
                out.append('$'); i += 2; continue
            if n in '@<^' and auto is not None:
                out.append(auto[n]); i += 2; continue
            if n in '({':
                close = ')' if n == '(' else '}'
                lvl, j = 1, i + 2
                while j < len(s) and lvl:
                    if s[j] == n:
                        lvl += 1
                    elif s[j] == close:
                        lvl -= 1
                    j += 1
                inner = expand(s[i + 2:j - 1], auto, depth + 1)
                if inner.startswith('shell '):
                    out.append(subprocess.run(inner[6:], shell=True, capture_output=True, text=True).stdout.strip())
                elif ' ' in inner.strip():
                    raise RuntimeError('unsupported make function: $(' + inner + ')')
                else:
                    val = vars_.get(inner, env.get(inner, ''))
                    out.append(expand(val, auto, depth + 1))
                i = j
                continue
            out.append(c); i += 1
            continue
        out.append(c); i += 1
    return ''.join(out)


# resolve rules: map each expanded target name to its prerequisites and recipe
R = {}
for key, r in rules.items():
    for t in expand(r['targets']).split():
        e = R.setdefault(t, {'prereqs': [], 'recipe': []})
        e['prereqs'] += expand(r['prereqs']).split()
        if r['recipe']:
            e['recipe'] = r['recipe']

done, lock = {}, threading.Lock()
rebuilt = set()
INTER = set(R.get('.INTERMEDIATE', {}).get('prereqs', []))


def up_to_date(t):
    """make's rule: skip a target that exists and is newer than every prerequisite, none of which was rebuilt"""
    if not os.path.exists(t):
        return False
    mt = os.path.getmtime(t)
    for p in R[t]['prereqs']:
        if p in INTER and p not in rebuilt:
            continue
        if p in rebuilt or not os.path.exists(p) or os.path.getmtime(p) > mt:
            return False
    return True


def intermediate_not_needed(t):
    """GNU make builds an .INTERMEDIATE target only if a file depending on it is older than its prerequisites"""
    deps = [d for d, e in R.items() if t in e['prereqs'] and not re.match(r'^\.[A-Z_]+$', d)]
    if not deps or not all(os.path.exists(d) for d in deps):
        return False
    newest = max((os.path.getmtime(p) for p in R[t]['prereqs'] if os.path.exists(p)), default=0)
    return all(os.path.getmtime(d) >= newest for d in deps)


def run_recipe(t):
    e = R[t]
    pre = e['prereqs']
    if up_to_date(t) or (t in INTER and intermediate_not_needed(t)):
        return
    with lock:
        rebuilt.add(t)
    auto ={'@': t, '<': pre[0] if pre else '', '^': ' '.join(dict.fromkeys(pre))}
    for line in e['recipe']:
        cmd = expand(line, auto)
        ignore = silent = False
        while cmd[:1] in ('-', '@', '+'):
            ignore |= cmd[0] == '-'; silent |= cmd[0] == '@'; cmd = cmd[1:]
        if not silent:
            print(cmd, flush=True)
        rc = subprocess.run(['/bin/sh', '-c', cmd]).returncode
        if rc and not ignore:
            raise RuntimeError(f'recipe for {t} failed ({rc}): {cmd[:200]}')


def order(t, seen, out):
    if t in seen:
        return
    seen.add(t)
    for p in R.get(t, {}).get('prereqs', []):
        order(p, seen, out)
    out.append(t)


topo = []
order(target, set(), topo)
missing = [t for t in topo if t not in R and not os.path.exists(t)]
if missing:
    sys.exit('no rule and no file for: ' + ' '.join(missing[:10]))
# levels: a target can run once all its prerequisites have run
level = {}
for t in topo:
    level[t] = 1 + max([level[p] for p in R.get(t, {}).get('prereqs', []) if p in level] + [0])
for lv in sorted(set(level.values())):
    batch = [t for t in topo if level[t] == lv and t in R and R[t]['recipe']]
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for f in [ex.submit(run_recipe, t) for t in batch]:
            f.result()
print('pymake: built', target)
