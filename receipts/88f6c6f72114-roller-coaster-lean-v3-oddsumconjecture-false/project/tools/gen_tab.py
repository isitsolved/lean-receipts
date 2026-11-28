"""Write KCheck/Tab.lean from the output of gen7.

    gcc -O2 -o gen7 gen7.c
    ./gen7 17 7 12 12 > raw7.txt
    python3 gen_tab.py raw7.txt > ../KCheck/Tab.lean

The proof does not trust the table. The files in Cert/ check each entry again.
"""
import math, sys
sys.set_int_max_str_digits(0)
F = [math.factorial(i) for i in range(9)]
def lehmer(key):
    r = len(key)
    return sum(sum(1 for b in range(a + 1, r) if key[b] < key[a]) * F[r - 1 - a] for a in range(r))
tabs = {}
for line in open(sys.argv[1]):
    x = list(map(int, line.split())); r, q, v = x[0], x[1], x[2]; key = x[3:]
    assert len(key) == r and r >= 1 and q <= 15 and v + 1 < 2 ** 20
    sh = 20 * lehmer(key); t = tabs.get((r, q), 0)
    assert (t >> sh) & (2 ** 20 - 1) == 0
    tabs[(r, q)] = t | ((v + 1) << sh)
out = ["/-! The table of bounds. `tools/gen7.c` and `tools/gen_tab.py` make this file.",
       "`tab r q` is one number. The entry for a key is the 20-bit field at the position",
       "`20 * lehmer key`. A field holds the bound plus 1. A field that is 0 means that the table has no entry.",
       "The proof does not trust this table. The files in `Cert/` check each entry again. -/", "", "namespace RC", ""]
for (r, q), t in sorted(tabs.items()):
    out.append(f"def tab_{r}_{q} : Nat := {t}")
out.append("")
def tree(items, var):
    if len(items) == 1:
        v, e = items[0]; return f"(if {var} = {v} then {e} else 0)"
    mid = len(items) // 2
    return f"(if {var} < {items[mid][0]} then {tree(items[:mid], var)} else {tree(items[mid:], var)})"
rs = sorted({r for r, q in tabs})
for r in rs:
    qs = sorted(q for rr, q in tabs if rr == r)
    out.append(f"def tabQ{r} (q : Nat) : Nat := {tree([(q, f'tab_{r}_{q}') for q in qs], 'q')}")
out.append("")
out.append("/-- The packed table for keys of length `r` and `q` more positions. -/")
out.append(f"def tab (r q : Nat) : Nat := {tree([(r, f'tabQ{r} q') for r in rs], 'r')}")
out.append("\nend RC\n")
print("\n".join(out), end="")
