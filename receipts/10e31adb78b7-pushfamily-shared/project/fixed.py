"""Independent direct count in SL(2,8), modulo X^3+X+1. Standard Python 3."""
from itertools import product


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return z


def mm(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (mul(a, e) ^ mul(b, g), mul(a, f) ^ mul(b, h),
            mul(c, e) ^ mul(d, g), mul(c, f) ^ mul(d, h))


def main():
    powers = [1]
    for _ in range(6):
        powers.append(mul(powers[-1], 2))
    assert len(set(powers)) == 7 and mul(powers[-1], 2) == 1
    traces = [powers[i] ^ powers[-i] for i in [1, 2, 3]]
    group = [g for g in product(range(8), repeat=4)
             if mul(g[0], g[3]) ^ mul(g[1], g[2]) == 1]
    classes = [[g for g in group if g[0] ^ g[3] == t] for t in traces]
    assert len(group) == 504 and list(map(len, classes)) == [72]*3
    target = {g: 0 for g in group if g[2] == 0 and g[0] != 1}
    bad = 0
    for A, B in product(*classes[:2]):
        AB = mm(A, B)
        for C in classes[2]:
            P = mm(AB, C)
            if P in target:
                target[P] += 1
                bad += int(A[2] == B[2] == C[2] == 0)
    assert len(target) == 48 and set(target.values()) == {743}
    J = (1, 1, 0, 1)
    centralizer = sum(mm(g, J) == mm(J, g) for g in group)
    total = sum(target.values())
    assert (total, bad, centralizer) == (35664, 3072, 8)
    real, remainder = divmod(total - bad, centralizer)
    assert real == 4074 and remainder == 0
    # Jordan normal form (x,y,z) -> (x+y,y,z) on the three-space.
    lines = [(1,y,z) for y,z in product(range(8), repeat=2)]
    lines += [(0,1,z) for z in range(8)] + [(0,0,1)]
    fixed = sum((x ^ y,y,z) == (x,y,z) for x,y,z in lines)
    assert len(lines) == 73 and fixed == 9
    print("triple count", total, "excluded", bad, "centralizer", centralizer)
    print("inner", real, "projective per point", fixed, "total", real * fixed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
