"""Collect the round-3 search results (DONE and CHECKED lines) into the tables of §10.2 and §10.5."""
import json
import re
from collections import defaultdict

runs = defaultdict(lambda: {'pairs': 0.0, 'sol': 0, 'cop': 0, 'orders': 0, 'complete': True})
for out, chk in [('r3_out.txt', 'r3_check.txt'), ('r3b_out.txt', 'r3b_check.txt'), ('r3c_out.txt', 'r3c_check.txt'),
                 ('r3d_out.txt', 'r3d_check.txt')]:
    try:
        done = open(out).read().splitlines()
        checked = open(chk).read().splitlines()
    except FileNotFoundError:
        continue
    pairs = {}
    for l in done:
        m = re.match(r'DONE x=(\d+) y=(\d+) z=(\d+) L=([\d.]+) pairs=([\d.e+]+)', l)
        if m:
            pairs[(int(m[1]), int(m[2]), int(m[3]), round(float(m[4]), 2))] = float(m[5])
    for l in checked:
        m = re.match(r'CHECKED x=(\d+) y=(\d+) z=(\d+) L=([\d.]+) candidates=\d+ solutions=(\d+) coprime=(\d+) complete=(\w+)', l)
        if not m:
            continue
        key = (int(m[1]), int(m[2]), int(m[3]), round(float(m[4]), 2))
        sig = tuple(sorted(key[:3])) + (key[3],)
        r = runs[sig]
        r['pairs'] += pairs.get(key, 0.0)
        r['sol'] += int(m[5])
        r['cop'] += int(m[6])
        r['orders'] += 1
        r['complete'] &= m[7] == 'yes'

rob = json.load(open('baker_robust.json'))


def fmt(x):
    e = int(f"{x:.2e}".split('e')[1])
    return f"${x / 10**e:.1f}\\cdot10^{{{e}}}$"


def row(sig, L, bound=None):
    r = runs.get(tuple(sorted(sig)) + (round(L, 2),))
    if r is None:
        return f"| $\\{{{','.join(map(str, sig))}\\}}$ | {'' if bound is None else f'$10^{{{bound:.2f}}}$'} | $10^{{{L:g}}}$ | (not run) | | |"
    assert r['orders'] == 3 and r['complete'], (sig, L, r)
    b = '' if bound is None else f"$10^{{{bound:.2f}}}$"
    return (f"| $\\{{{','.join(map(str, sig))}\\}}$ | {b} | $10^{{{L:g}}}$ | {fmt(r['pairs'])} | {r['sol']} | "
            f"**{r['cop']}** |")


d7 = [((3, 4, 37), 53.37), ((3, 4, 41), 47.57), ((3, 4, 43), 47.22), ((3, 4, 47), 41.81), ((3, 4, 53), 38.77),
      ((3, 4, 157), 24.62), ((3, 5, 13), 53.34), ((3, 5, 17), 44), ((3, 5, 19), 44), ((4, 5, 7), 42)]
print("| signature | Baker bound | searched to | pairs tested | solutions | coprime |")
print("|---|---|---|---|---|---|")
for sig, L in d7:
    print(row(sig, L, rob.get(','.join(map(str, sig)))))
print()
o7 = [((3, 4, 13), 44), ((3, 4, 17), 44), ((3, 4, 19), 44), ((3, 4, 23), 44), ((3, 4, 29), 44), ((3, 4, 31), 44),
      ((3, 5, 7), 42), ((3, 5, 11), 44)]
print("| signature | Baker bound | searched to | pairs tested | solutions | coprime |")
print("|---|---|---|---|---|---|")
for sig, L in o7:
    print(row(sig, L, rob.get(','.join(map(str, sig)))))
tot = sum(r['pairs'] for r in runs.values())
print()
print(f"TOTAL pairs over all round-3 runs: {tot:.3e}; coprime solutions: {sum(r['cop'] for r in runs.values())}; "
      f"incomplete runs: {[k for k, r in runs.items() if not r['complete']]}")
