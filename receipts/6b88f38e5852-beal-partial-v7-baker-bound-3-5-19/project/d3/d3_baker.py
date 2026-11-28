"""D3: what Baker's explicit abc conjecture says about Beal counterexamples.

Baker (2004): for coprime a + b = c, c < (6/5) N (log N)^w / w!, N = rad(abc), w = number of distinct primes of abc.
A Beal counterexample A^x + B^y = C^z has N = rad(ABC) <= ABC < c^s with s = 1/x + 1/y + 1/z (Lean:
(ABC)^(xyz) < (C^z)^(xy+yz+zx)), and w >= 3 (A, B, C > 1 by Catalan/Mihailescu), with N >= primorial(w).
(log N)^w / w! grows with N once N > e^w... we bound it above by its value at N = c^s whenever that is >= e^w,
and by e^w ... (taking the max over the allowed range). So a counterexample needs, for some w >= 3 with
primorial(w) <= c^s:   c^(1-s) < (6/5) * g(w, c),   g = max over N in [primorial(w), c^s] of (log N)^w / w!.
Since (log N)^w / w! is increasing in N, g = (s log c)^w / w!.

For every unordered signature {x <= y <= z} with x, y, z >= 3 and s > 1/2 (the ones left by D1), this script finds
the largest c allowed by the inequality: Baker's conjecture then implies C^z < c_max. If c_max <= 10^18, our
exhaustive search (no counterexample with C^z <= 10^18) settles that signature conditionally.

Usage: python d3_baker.py  (writes d3_baker.json)
"""
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


P = primes(100000)
LOGPRIMORIAL = [0.0]
for p in P:
    LOGPRIMORIAL.append(LOGPRIMORIAL[-1] + math.log(p))


import bisect


def allowed(lc, s):
    """True if c = e^lc can satisfy c^(1-s) < 1.2 (s lc)^w / w! for some admissible w >= 3.
    w log L - log w! increases in w while w < L, so the best admissible w is min(w_max, floor(L)),
    where w_max is the largest w with primorial(w) <= N <= c^s."""
    L = s * lc                       # log N <= L
    lhs = (1 - s) * lc
    wmax = bisect.bisect_right(LOGPRIMORIAL, L) - 1
    if wmax < 3:
        return False
    best = -1e300
    for w in {min(wmax, max(3, int(L))), min(wmax, max(3, int(L) + 1)), 3}:
        if 3 <= w <= wmax:
            best = max(best, math.log(1.2) + w * math.log(L) - math.lgamma(w + 1))
    return best > lhs


def cmax(s):
    """Largest log c allowed (scan, then bisection on the last allowed interval)."""
    lc, step, last = 1.0, 0.25, None
    while lc < 2.0e6:
        if allowed(lc, s):
            last = lc
        elif last is not None and lc > 4 * last + 200:
            break
        lc += step if lc < 200 else lc * 0.01
    if last is None:
        return 0.0
    lo, hi = last, last * 1.02 + 1
    for _ in range(60):
        mid = (lo + hi) / 2
        if allowed(mid, s):
            lo = mid
        else:
            hi = mid
    return lo


def signatures():
    out = []
    for x in range(3, 7):
        for y in range(x, 120):
            for z in range(y, 120):
                s = 1 / x + 1 / y + 1 / z
                if s > 0.5 and not (x == y == z == 3):
                    out.append((x, y, z, s))
    return out


def main():
    rows = []
    cache = {}
    for x, y, z, s in signatures():
        key = round(s, 12)
        if key not in cache:
            cache[key] = cmax(s)
        lc = cache[key]
        rows.append({"sig": [x, y, z], "s": s, "log10_cmax": lc / math.log(10)})
    settled = [r for r in rows if r["log10_cmax"] <= 18]
    fam = {}
    for r in rows:
        x, y, z = r["sig"]
        fam.setdefault((x, y), []).append(r)
    summary = {}
    for (x, y), rs in sorted(fam.items()):
        ok = [r["sig"][2] for r in rs if r["log10_cmax"] <= 18]
        summary[f"{x},{y}"] = {"z_range": [rs[0]["sig"][2], rs[-1]["sig"][2]],
                               "settled_z": ok[:5] + (["..."] if len(ok) > 5 else []),
                               "n_settled": len(ok), "n": len(rs),
                               "log10_cmax_first": round(rs[0]["log10_cmax"], 1),
                               "log10_cmax_last": round(rs[-1]["log10_cmax"], 1)}
    res = {"rows": rows, "settled_by_search_1e18": [r["sig"] for r in settled], "families": summary}
    (HERE / "d3_baker.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    for k, v in summary.items():
        print(k, v)
    print("signatures with s > 1/2 (z < 200):", len(rows), "settled under Baker by the 1e18 search:", len(settled))
    for sig in [(3, 3, 4), (3, 3, 5), (3, 4, 4), (3, 4, 5), (4, 4, 5), (3, 5, 5), (3, 6, 7), (3, 7, 41), (4, 5, 19), (5, 5, 9), (5, 6, 7)]:
        s = sum(1 / v for v in sig)
        print(sig, round(s, 4), "log10 cmax =", round(cmax(s) / math.log(10), 2))


if __name__ == "__main__":
    main()
