#!/usr/bin/env python3
"""Emulate the Lean chains of ThetaWindow.lean (theorems chain6_00 to chain6_03 and chain5_00 to chain5_03) in Python,
step by step and with the same choices: omegaUpTo (trial division with a budget of k prime factors, stopping once the
cofactor is below d^(k+1)), goodR (the splits k + (r - k) in the order of the list ks), rootFloor (bisection for the
largest s with s^Q <= m^P), searchDown (from m + s downwards, the first odd n in the window that passes goodR) and
chainFrom. Counts the chain steps and the trial-division steps of each segment and checks that every segment ends
past its right end. Writes chain_emulate.json next to this file.

    python chain_emulate.py
"""
import json
import pathlib

# (name, r, P, Q, fuel F of each trial division, list ks, segments [a, b]) as in ThetaWindow.lean
RULES = [
    ("chain6", 6, 3, 5, 2000, [3, 2, 4, 1, 5],
     [(4, 224396), (224397, 524400), (524401, 788058), (788059, 1000000)]),
    ("chain5", 5, 4, 5, 2000, [2, 3, 1, 4],
     [(2, 1573600), (1573601, 5221460), (5221461, 9034456), (9034457, 10000000)]),
]


def omega_up_to(fuel, n, d, k):
    """TwinTheta.omegaUpTo; returns (result, steps)."""
    steps = 0
    while True:
        if fuel == 0:
            return False, steps
        fuel -= 1
        steps += 1
        if n == 1:
            return True, steps
        if k == 0:
            return False, steps
        if n < d ** (k + 1):
            return True, steps
        if n % d == 0:
            n, k = n // d, k - 1
        else:
            d += 1


def good_r(F, r, ks, n):
    """TwinTheta.goodR; returns (result, steps)."""
    total = 0
    for k in ks:
        if k > r:
            continue
        a, s1 = omega_up_to(F, n, 2, k)
        total += s1
        if not a:
            continue
        b, s2 = omega_up_to(F, n + 2, 2, r - k)
        total += s2
        if b:
            return True, total
    return False, total


def root_floor(P, Q, m, fuel, lo, hi):
    """TwinTheta.rootFloor."""
    while fuel > 0:
        fuel -= 1
        if hi <= lo:
            return lo
        mid = (lo + hi + 1) // 2
        if mid ** Q <= m ** P:
            lo = mid
        else:
            hi = mid - 1
    return lo


def step_ok(F, r, P, Q, ks, m, n):
    """TwinTheta.stepOK; returns (result, steps)."""
    if not (m < n and (n - m) ** Q <= m ** P and n % 2 == 1):
        return False, 0
    return good_r(F, r, ks, n)


def chain_from(F, r, P, Q, ks, M, m):
    """TwinTheta.chainFrom with enough fuel: returns (ok, chain steps, trial-division steps, chain elements)."""
    steps, divs, elems = 0, 0, []
    while m <= M:
        s = root_floor(P, Q, m, 64, 0, m)
        found = None
        for t in range(s + 1):
            n = m + s - t
            ok, c = step_ok(F, r, P, Q, ks, m, n)
            divs += c
            if ok:
                found = n
                break
        if found is None:
            return False, steps, divs, elems
        elems.append(found)
        m = found
        steps += 1
    return True, steps, divs, elems


def main():
    out = {}
    for name, r, P, Q, F, ks, segs in RULES:
        rows = []
        for i, (a, b) in enumerate(segs):
            ok, steps, divs, elems = chain_from(F, r, P, Q, ks, b, a)
            assert ok, (name, i, a, b)
            rows.append({"theorem": "%s_%02d" % (name, i), "a": a, "b": b, "chain_steps": steps,
                         "lean_fuel": steps + 10, "trial_division_steps": divs,
                         "first": elems[:3], "last": elems[-3:]})
        assert all(rows[i]["b"] + 1 == rows[i + 1]["a"] for i in range(len(rows) - 1))
        out[name] = {"r": r, "theta": [P, Q], "F": F, "ks": ks, "segments": rows,
                     "chain_steps": sum(x["chain_steps"] for x in rows),
                     "trial_division_steps": sum(x["trial_division_steps"] for x in rows)}
        print(name, "r = %d, theta = %d/%d:" % (r, P, Q), len(rows), "segments,",
              out[name]["chain_steps"], "chain steps,", out[name]["trial_division_steps"], "trial-division steps")
    path = pathlib.Path(__file__).resolve().parent / "chain_emulate.json"
    path.write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
