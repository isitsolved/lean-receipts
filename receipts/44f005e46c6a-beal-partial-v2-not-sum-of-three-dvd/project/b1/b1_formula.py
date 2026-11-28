"""B1, part 4: the Boolean function of each exact circuit, written as a short formula.

Evaluating a 4x64-gate circuit inside Lean's kernel ran out of memory on this PC, so the circuit itself is checked
here in Python: on every realizable input pattern (patterns of bits [d | e] that some residue e has) its output is
compared with the rule D, and its function is minimized to a sum of products with sympy (unrealizable patterns are
don't-cares). Lean (BealLocal.lean) then proves that formula equal to the rule on every residue triple.

Usage: python b1_formula.py  (writes b1_formula.json)
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from sympy import symbols
from sympy.logic.boolalg import SOPform

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from b1_local import D
from b1_logic import TT, features

HERE = Path(__file__).resolve().parent


def run_circuit(circ, bits):
    a = list(bits)
    for i in range(circ["L"]):
        a = [(TT[o] >> (2 * a[x] + a[y])) & 1 for o, x, y in zip(circ["ops"][i], circ["ia"][i], circ["ib"][i])]
    W = circ["W"]
    return 1 if sum(a[W // 2:]) > sum(a[:W // 2]) else 0


def analyse(l, circ, minimize=True):
    n = l - 1
    divs = [d for d in range(2, l) if n % d == 0]
    per = len(divs)
    real1 = sorted({tuple(features(l, e)) for e in range(n)})          # realizable patterns of one exponent
    names = [f"{v}{d}" for v in "xyz" for d in divs]                      # e.g. x2 means 2 | x
    syms = symbols(" ".join(names))
    minterms, dontcares, agree = [], [], True
    space = (itertools.product((0, 1), repeat=3 * per) if minimize
             else (sum(c, ()) for c in itertools.product(real1, repeat=3)))
    for bits in space:
        trip = (tuple(bits[:per]), tuple(bits[per:2 * per]), tuple(bits[2 * per:]))
        out = run_circuit(circ, bits)
        if all(t in real1 for t in trip):
            # the rule on this pattern: D depends only on the gcds, which the pattern determines
            g = [max([1] + [d for d, b in zip(divs, t) if b]) for t in trip]
            # gcd(e, n) is the largest divisor d of n with d | e (patterns are closed under lcm for realizable ones)
            truth = 1 if D(l, *g) else 0
            if out != truth:
                agree = False
            if out:
                minterms.append(list(bits))
        else:
            dontcares.append(list(bits))
    expr = SOPform(list(syms), minterms, dontcares) if minimize else None
    return {"l": l, "divisors": divs, "names": names, "agrees_with_rule": agree,
            "formula": str(expr) if expr is not None else None, "minterms": len(minterms)}


def lean_expr(formula, divs):
    """sympy SOP string like '(x4 & z4) | (y4 & z4)' -> Lean Bool over ex ey ez."""
    var = {"x": "ex", "y": "ey", "z": "ez"}
    out = formula
    for v in "xyz":
        for d in sorted(divs, key=lambda d: -len(str(d))):
            out = out.replace(f"~{v}{d}", f"!({var[v]} % {d} == 0)")
            out = out.replace(f"{v}{d}", f"({var[v]} % {d} == 0)")
    return out.replace("&", "&&").replace("|", "||")


def main():
    circs = json.loads((HERE / "b1_circuits.json").read_text(encoding="utf-8"))
    res = {}
    for l in (5, 7):
        rec = circs["primes"][str(l)]
        exact = [r for r in rec["all"] if r["exact"]]
        out = [analyse(l, r["circuit"]) for r in exact]
        formulas = sorted({o["formula"] for o in out})
        res[str(l)] = {"seeds": [r["seed"] for r in exact], "all_agree": all(o["agrees_with_rule"] for o in out),
                       "distinct_formulas": formulas, "lean": lean_expr(out[0]["formula"], out[0]["divisors"])}
        print(l, res[str(l)]["all_agree"], formulas)
    long = json.loads((HERE / "b1_logic13_long.json").read_text(encoding="utf-8"))
    ex13 = [r for r in long if r["exact"]]
    out13 = [analyse(13, r["circuit"], minimize=False) for r in ex13]
    res["13"] = {"seeds": [r["seed"] for r in ex13], "W": [r["W"] for r in ex13],
                 "all_agree": all(o["agrees_with_rule"] for o in out13),
                 "positive_patterns": [o["minterms"] for o in out13]}
    print(13, res["13"]["all_agree"], res["13"]["positive_patterns"])
    (HERE / "b1_formula.json").write_text(json.dumps(res, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
