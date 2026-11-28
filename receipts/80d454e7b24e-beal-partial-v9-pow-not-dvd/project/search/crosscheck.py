"""Independent check of beal_search.c (mode beal) for small N: loops over the target w first.

Counts every u + v = w with u <= v and u, v, w perfect powers of exponent >= 3 (1 included), w <= N,
and the coprime ones. beal_search.c gives 68 solutions at N = 10^9 and 142 at N = 10^11, none coprime.
"""
import math
import sys


def powers(N):
    s = {1}
    e = 3
    while 2 ** e <= N:
        b = 2
        while b ** e <= N:
            s.add(b ** e)
            b += 1
        e += 1
    return s


def main():
    for N in (10 ** 9, 10 ** 11):
        S = powers(N)
        L = sorted(S)
        sols = cop = 0
        for w in L:
            for u in L:
                if 2 * u > w:
                    break
                if (w - u) in S:
                    sols += 1
                    if math.gcd(u, w - u) == 1:
                        cop += 1
        print(f"N={N} values={len(S)} solutions={sols} coprime={cop}")


if __name__ == "__main__":
    sys.exit(main())
