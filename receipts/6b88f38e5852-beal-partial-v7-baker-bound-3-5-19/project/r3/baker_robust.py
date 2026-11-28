"""Robust recomputation of the Baker bounds: log c is admissible iff for some omega >= 3,
f_w(t) = log(6/5) + w log(s t) - log(w!) - (1 - s) t > 0 and theta_w <= s t (N >= primorial(w), N <= c^s).
For each omega the admissible t form an interval; the bound is the largest right end over all omega."""
import json, math, sys
def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
P = primes(400000); TH = [0.0]
for p in P: TH.append(TH[-1] + math.log(p))
def f(t, s, w): return math.log(1.2) + w * math.log(s * t) - math.lgamma(w + 1) - (1 - s) * t
def t2(s, w):
    tp = w / (1 - s)
    if f(tp, s, w) <= 0: return None
    lo, hi = tp, 2 * tp + 10
    while f(hi, s, w) > 0: hi *= 2
    for _ in range(200):
        m = (lo + hi) / 2
        if f(m, s, w) > 0: lo = m
        else: hi = m
    return lo
def bound_log10(s, wmax=20000):
    best = None
    for w in range(3, wmax):
        T = t2(s, w)
        if T is None:
            continue
        if TH[w] / s < T and (best is None or T > best):
            best = T
    return None if best is None else best / math.log(10)
if __name__ == '__main__':
    out = {}
    old = {p: b for p, b, _ in json.load(open('d4_bounds.json'))}
    worst = 0
    for p in [q for q in P if 13 <= q <= 768]:
        b = bound_log10(1/3 + 1/4 + 1/p, 3000)
        out[f"3,4,{p}"] = b
        worst = max(worst, b - old[p])
    print("max increase over d4_bounds.json:", round(worst, 3))
    for sig in [(3,4,13),(3,4,29),(3,4,31),(3,4,37),(3,4,41),(3,4,43),(3,4,47),(3,4,53),(3,4,59),(3,4,61),(3,4,67),(3,4,71),(3,4,73),
                (3,5,7),(3,5,11),(3,5,13),(3,5,17),(3,5,19),(4,5,7),(3,4,11)]:
        b = bound_log10(sum(1/e for e in sig), 3000)
        out[",".join(map(str, sig))] = b
        print(sig, "robust log10 bound = %.3f" % b, " (old %.2f)" % old.get(sig[2], float('nan')) if sig[:2] == (3,4) and sig[2] in old else "")
    json.dump(out, open('baker_robust.json', 'w'), indent=1)
