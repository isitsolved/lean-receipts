"""Direct square scan and exact interior check for Huber's 95th triangle."""
from fractions import Fraction
from math import gcd, isqrt

def triples(perimeter):
    candidates = []
    for z in range(1, perimeter//2 + 1):
        for y in range(isqrt(z*z//2)+1, z):
            xx = (z-y)*(z+y)
            x = isqrt(xx)
            if 0 < x < y and x*x == xx and x+y+z <= perimeter and gcd(x,y)==1:
                candidates.append((x+y+z, x*y, (x,y,z)))
    return sorted(candidates)


def check_prefix():
    chain = []
    # Any passed smaller candidate fails a coordinate inequality forever.
    for _, _, t in triples(20706):
        if not chain or all(a < b for a, b in zip(chain[-1], t)):
            chain.append(t)
    assert len(chain) == 95
    assert chain[-2:] == [(5445,6308,8333), (5568,6545,8593)]
    return chain


def check_isometry():
    D = 70705505
    c, s = Fraction(70690376,D), Fraction(1462593,D)
    dx, dy = Fraction(9226036644,D)+Fraction(1,10), Fraction(1,10)
    assert c*c + s*s == 1
    for x,y in [(0,0),(5445,0),(0,6308)]:
        X, Y = c*x-s*y+dx, s*x+c*y+dy
        assert X>0 and Y>0 and X/5676+Y/6307<1
    assert gcd(5676,6307)==1 and 5676**2 + 6307**2 == 8485**2
    assert (5676+6307+8485)//2 == 10234 < 10353


if __name__ == "__main__":
    check_prefix()
    check_isometry()
    print("95 greedy triangles and strict containment checked using integer squares and exact fractions.")
