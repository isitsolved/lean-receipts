#!/usr/bin/env python3
"""Emulate the Lean chains of R7Window.lean (theorems chain_seg_00 to chain_seg_24: chainFrom (b - a + 2) b a s0 on the
segments [242, 4241], [4242, 8241], ..., [96242, 100000]) in Python, step by step and with the same choices (grow with
fuel 8, search downward from m + s for the first odd n in W(m) with Omega(n) + Omega(n+2) <= 7), and count the
trial-division steps of omegaRem. Writes chain_emulate.json next to this file."""
import json
import pathlib


def omega_rem(fuel, n, d, k):
    """Same as TwinAnalysis.omegaRem; returns (result, steps)."""
    steps = 0
    while True:
        if fuel == 0:
            return None, steps
        fuel -= 1
        steps += 1
        if n == 1:
            return k, steps
        if k == 0:
            return None, steps
        if n < d * d:
            return k - 1, steps
        if n % d == 0:
            n, k = n // d, k - 1
        else:
            d += 1


def good(n):
    r, s1 = omega_rem(n + 2, n, 2, 7)
    if r is None:
        return False, s1
    r2, s2 = omega_rem(n + 4, n + 2, 2, r)
    return r2 is not None, s1 + s2


def step_ok(m, n):
    if not (m < n and 16 * (n - m) ** 2 <= m and n % 2 == 1):
        return False, 0
    return good(n)


def grow(fuel, m, s):
    while fuel > 0 and 16 * (s + 1) ** 2 <= m:
        fuel, s = fuel - 1, s + 1
    return s


def run_chain(M, m, s):
    """chainFrom with enough fuel: returns (steps, trial-division steps, elements)."""
    steps, divs, chain = 0, 0, []
    while m <= M:
        s = grow(8, m, s)
        found = None
        for t in range(s + 1):
            n = m + s - t
            ok, c = step_ok(m, n)
            divs += c
            if ok:
                found = n
                break
        assert found is not None, m
        chain.append(found)
        m = found
        steps += 1
    return steps, divs, chain


def segments(lo=242, hi=100000, length=4000):
    out, a = [], lo
    while a <= hi:
        b = min(a + length - 1, hi)
        s0 = 0
        while 16 * (s0 + 1) ** 2 <= a:
            s0 += 1
        out.append((a, b, s0))
        a = b + 1
    return out


def main():
    rows, total_steps, total_divs = [], 0, 0
    for i, (a, b, s0) in enumerate(segments()):
        steps, divs, chain = run_chain(b, a, s0)
        rows.append({"theorem": f"chain_seg_{i:02d}", "segment": [a, b], "s0": s0, "steps": steps,
                     "first": chain[0], "last": chain[-1], "trial_division_steps": divs})
        total_steps += steps
        total_divs += divs
    one_steps, one_divs, one_chain = run_chain(100000, 242, 0)
    out = {"segments": rows, "segment_steps_total": total_steps, "segment_trial_division_steps_total": total_divs,
           "single_chain_from_242": {"steps": one_steps, "first": one_chain[:5], "last": one_chain[-3:],
                                     "trial_division_steps": one_divs}}
    pathlib.Path(__file__).with_name("chain_emulate.json").write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "segments"}, indent=1))
    print(rows[0], rows[-1], sep="\n")


if __name__ == "__main__":
    main()
