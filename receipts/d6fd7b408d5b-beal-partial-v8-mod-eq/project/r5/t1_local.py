"""T1: local obstructions for a fixed base b in the three orders of {3,4,p}.

Orders (b is the base of the p-th power, K = b^p):
  (i)   A^3 + B^4 = b^p      ->  X^3 + Y^4 = K
  (ii)  A^3 + b^p = C^4      ->  (-A)^3 + C^4 = K, the same equation X^3 + Y^4 = K
  (iii) A^4 + b^p = C^3      ->  X^3 - Y^4 = K
A primitive solution needs X, Y to be units at every prime dividing b, and not both divisible by l elsewhere.
For l not dividing 6, any such solution mod l is a non-singular point and lifts to Z_l (Hensel), so local
solvability at l is decided mod l.  This script lists, for every prime l < 200, the residues K mod l for which there is
no primitive solution mod l, for both equations.
"""
import sys


def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = [False] * len(s[i * i::i])
    return [i for i in range(n + 1) if s[i]]


def exceptional(l, sign):
    cubes = [pow(x, 3, l) for x in range(l)]
    fourth = [pow(y, 4, l) for y in range(l)]
    bad = []
    for K in range(l):
        ok = False
        for x in range(l):
            for y in range(l):
                if K == 0 and (x == 0 or y == 0):
                    continue            # l | b: X and Y must be units
                if K != 0 and x == 0 and y == 0:
                    continue
                if (cubes[x] + sign * fourth[y] - K) % l == 0:
                    ok = True
                    break
            if ok:
                break
        if not ok:
            bad.append(K)
    return bad


if __name__ == '__main__':
    res = {}
    for l in primes(200):
        if l in (2, 3):
            continue
        bp, bm = exceptional(l, +1), exceptional(l, -1)
        if bp or bm:
            res[l] = (bp, bm)
    print("primes l < 200 (l not 2, 3) with obstructions:", res)

    # translate to classes of b mod 13 for p = 13, 17, 19, 23
    if 13 in res:
        bp, bm = res[13]
        for p in (11, 13, 17, 19, 23):
            cls_i = sorted(b for b in range(13) if pow(b, p, 13) in bp)
            cls_iii = sorted(b for b in range(13) if pow(b, p, 13) in bm)
            print(f"p = {p}: orders (i),(ii) impossible for b mod 13 in {cls_i}; order (iii) impossible for b mod 13 in {cls_iii}")

    # 2-adic and 3-adic sanity check: solutions mod 2^k, 3^k with the right unit conditions exist for every K
    for l, k in ((2, 6), (3, 5)):
        m = l ** k
        for sign in (+1, -1):
            miss = []
            for K in range(m):
                found = False
                Kb = K % l == 0
                for x in range(m):
                    c = pow(x, 3, m)
                    for y in range(0, m):
                        if Kb and (x % l == 0 or y % l == 0):
                            continue
                        if not Kb and x % l == 0 and y % l == 0:
                            continue
                        if (c + sign * pow(y, 4, m) - K) % m == 0:
                            found = True
                            break
                    if found:
                        break
                if not found:
                    miss.append(K)
            print(f"mod {l}^{k}, sign {sign:+d}: residues K with no primitive solution: {miss[:20]} (count {len(miss)})")
