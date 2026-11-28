"""Write the files in Cert/ from the output of the program kgen.

    lake build kgen
    ./.lake/build/bin/kgen 600 > gen.txt
    python3 tools/gen_cert.py gen.txt

The files in Cert/ contain only statements that the Lean kernel checks with `decide +kernel`.
"""
import sys, os
src = open(sys.argv[1]).read().split('\n')
NMOD = int(sys.argv[2]) if len(sys.argv) > 2 else 40
LIMIT = 600
ords = {}; entries = {}; big = {}; trees = {}; main = None
i = 0
while i < len(src):
    w = src[i].split()
    if not w: i += 1; continue
    if w[0] == 'ORDS':
        r, n = int(w[1]), int(w[2]); ords[r] = src[i + 1:i + 1 + n]; i += 1 + n
    elif w[0] == 'ENTRY':
        entries.setdefault((int(w[1]), int(w[2])), []).append((int(w[3]), int(w[4]), None)); i += 1
    elif w[0] == 'BIGENTRY':
        entries.setdefault((int(w[1]), int(w[2])), []).append((int(w[3]), None, (int(w[4]), int(w[5])))); i += 1
    elif w[0] == 'TREE':
        t = dict(id=int(w[1]), N=int(w[2]), d=int(w[3]), m=int(w[4]), b=int(w[5]), cost=int(w[6]), items=[])
        i += 1
        k, rest = src[i].split(' ', 1); t['key' if k == 'KEY' else 'st'] = rest; i += 1
        while src[i] != 'ENDTREE':
            w2 = src[i].split()
            if w2[0] == 'GROUP':
                n = int(w2[2]); t['items'].append(('G', int(w2[1]), src[i + 1:i + 1 + n])); i += 1 + n
            else:
                t['items'].append(('B', int(w2[1]), src[i + 1])); i += 2
        i += 1; trees[t['id']] = t
    elif w[0] == 'MAIN':
        main = src[i]; i += 1
    else:
        raise Exception(src[i])
assert main == 'MAIN (some 667865)', main

kern = []      # (cost, text) kernel theorems
data = []      # group definitions
asm = []       # assembly proofs (Mathlib)
HDR = "set_option maxRecDepth 1000000 in\n"
gid = [0]
def kth(name, stmt, cost):
    kern.append((cost, f"{HDR}theorem {name} : {stmt} := by decide +kernel\n"))

# trees (children have larger ids than parents; emit proofs in reverse id order)
tree_proofs = {}
for tid in sorted(trees, reverse=True):
    t = trees[tid]; N = t['N']
    st = f"(mkSt {t['key']})" if 'key' in t else t['st']
    parts = []; proof = []
    for kind, a, b in t['items']:
        if kind == 'G':
            g = gid[0]; gid[0] += 1
            data.append(f"def G{g} : List Node := [\n  " + ",\n  ".join(b) + "]\n")
            kth(f"L{g}", f"G{g}.all (fun x => search {N} ({N} - x.1) x.1 x.2.1 x.2.2) = true", a)
            parts.append(f"G{g}"); proof.append(f"(leaf_good H L{g})")
        else:
            parts.append(f"[{b}]"); proof.append(f"(single_good (good{a} H))")
    lst = "[]"; pf = "nil_good"
    for p_, q_ in zip(reversed(parts), reversed(proof)):
        lst = f"({p_} ++ {lst})"; pf = f"(app_good {q_} {pf})"
    kth(f"E{tid}", f"expand {N} {t['d']} {t['m']} {st} {t['b']} = some {lst}", t['cost'])
    asm.append(f"theorem good{tid} (H : Hyp {N}) : Good {N} ({t['m']}, {st}, {t['b']}) :=\n  expand_sound H {t['d']} {t['m']} {st} {t['b']} _ E{tid} {pf}\n")

# entries
cert_rq = {}
for (r, q), es in sorted(entries.items()):
    es.sort(); n = len(ords[r]); assert [e[0] for e in es] == list(range(n))
    pieces = []; a = 0; cost = 0; start = 0
    def flush(end):
        global start, cost
        if end > start:
            nm = f"S_{r}_{q}_{start}"
            if cost > 0: kth(nm, f"((ords{r}.drop {start}).take {end - start}).all (checkEntry {q}) = true", cost)
            else: kth(nm, f"((ords{r}.drop {start}).take {end - start}).all (checkEntry {q}) = true", 1 + (end - start) // 20)
            pieces.append((start, end - start, f"(slice_ok {nm})"))
        start = end; cost = 0
    for idx, c, bg in es:
        if bg is not None:
            flush(idx)
            v, tid = bg; key = ords[r][idx]
            kth(f"B_{r}_{q}_{idx}_key", f"(ords{r}.drop {idx}).take 1 = [{key}]", 1 + idx // 100)
            kth(f"B_{r}_{q}_{idx}_val", f"lookupRaw {key} {q} = some {v}", 1)
            asm.append(f"theorem big_{r}_{q}_{idx} : ∀ x ∈ (ords{r}.drop {idx}).take 1, EG {q} x := by\n  intro x hx\n  rw [B_{r}_{q}_{idx}_key] at hx\n  rw [List.mem_singleton.1 hx]\n  intro v hv H\n  rw [B_{r}_{q}_{idx}_val] at hv\n  have e : {v} = v := by simpa using hv\n  subst e\n  exact good{tid} H\n")
            pieces.append((idx, 1, f"big_{r}_{q}_{idx}"))
            start = idx + 1
        else:
            if cost + c > LIMIT and idx > start: flush(idx)
            cost += c
    flush(n)
    pf = "(cover_nil _ _)"; pos = 0
    lines = [f"theorem eg_{r}_{q} : ∀ key ∈ allOrds {r}, EG {q} key := by", f"  rw [ords_eq_{r}]",
             f"  have h0 : ∀ x ∈ ords{r}.take 0, EG {q} x := cover_nil _ _"]
    k = 0
    for (s0, ln, p_) in pieces:
        assert s0 == pos
        lines.append(f"  have h{k + 1} : ∀ x ∈ ords{r}.take ({pos} + {ln}), EG {q} x := cover_step h{k} {p_}")
        pos += ln; k += 1
    lines.append(f"  exact cover_done h{k} (by rw [ords_len_{r}])")
    asm.append("\n".join(lines) + "\n"); cert_rq[(r, q)] = f"eg_{r}_{q}"

# ords
ordsL = ["import KCheck.Search", "", "/-! The lists of all keys. `tools/gen_cert.py` makes this file. -/", "", "namespace RC", ""]
for r in sorted(ords):
    ks = ords[r]; ch = [ks[j:j + 400] for j in range(0, len(ks), 400)]
    for j, c in enumerate(ch):
        ordsL.append(f"def ords{r}_{j} : List (List Nat) := [\n  " + ",\n  ".join(c) + "]\n")
    ordsL.append(f"def ords{r} : List (List Nat) := " + " ++ ".join(f"ords{r}_{j}" for j in range(len(ch))) + "\n")
    kth(f"ords_eq_{r}", f"allOrds {r} = ords{r}", 1 + len(ks) // 5)
    kth(f"ords_len_{r}", f"ords{r}.length = {len(ks)}", 1 + len(ks) // 50)
ordsL.append("end RC\n")
open('Cert/Ords.lean', 'w').write("\n".join(ordsL))
kth("ords_eq_0", "allOrds 0 = [[]]", 1)
for r in range(0, 8):
    for q in range(0, 16):
        if (r, q) not in cert_rq:
            kth(f"tab0_{r}_{q}", f"tab {r} {q} = 0", 1)
kth("main_lookup", "lookup [] 17 = some 667865", 1)

# data modules
ND = 8
for j in range(ND):
    body = ["import KCheck.Search", "", "/-! Nodes of the search tree. `tools/gen_cert.py` makes this file. -/", "", "namespace RC", ""] + data[j::ND] + ["end RC\n"]
    open(f'Cert/Data{j}.lean', 'w').write("\n".join(body))
# kernel modules, balanced by cost
kern.sort(key=lambda x: -x[0]); mods = [[0, []] for _ in range(NMOD)]
for c, t in kern:
    m_ = min(mods, key=lambda x: x[0]); m_[0] += c; m_[1].append(t)
imports = "import Cert.Ords\n" + "".join(f"import Cert.Data{j}\n" for j in range(ND))
for j, (c, ts) in enumerate(mods):
    open(f'Cert/K{j}.lean', 'w').write(imports + "\nset_option Elab.async false\n" + f"\n/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is {c} nodes. -/\n\nnamespace RC\n\n" + "\n".join(ts) + "\nend RC\n")
# assembly
A = ["import RollerCoaster.KSound"] + [f"import Cert.K{j}" for j in range(NMOD)] + ["",
     "/-! The certificate. `tools/gen_cert.py` makes this file. This file puts the kernel checks together. -/", "", "namespace RC", ""] + asm
for r in range(0, 8):
    A.append(f"theorem cert_r{r} : ∀ q, q ≤ 15 → ∀ key ∈ allOrds {r}, EG q key := by\n  intro q hq\n  interval_cases q")
    for q in range(0, 16):
        A.append(f"  · exact {cert_rq[(r, q)]}" if (r, q) in cert_rq else f"  · exact eg_trivial tab0_{r}_{q}")
    A.append("")
A.append("theorem cert : Cert := by\n  intro r hr\n  interval_cases r\n" + "\n".join(f"  · exact cert_r{r}" for r in range(8)) + "\n")
A.append("end RC\n")
open('Cert/Assemble.lean', 'w').write("\n".join(A))
print('kernel theorems', len(kern), 'groups', gid[0], 'module costs', sorted(m_[0] for m_ in mods)[::8], 'max single', kern[0][0])
