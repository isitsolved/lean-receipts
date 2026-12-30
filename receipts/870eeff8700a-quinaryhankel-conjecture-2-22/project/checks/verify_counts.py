"""Check the published state table and discrepancy by independent integer arithmetic.
Run with Python 3.10+ and assertions enabled. No Lean output is used.
"""
from verify_hankel import bit, continuants

# Rows in the order (triple, delta, L, U, children with increments).
TABLE = """| A | 000 | 1 | 4 | 1 | (A, 0) | (A, −1) | (A, −2) | (E, −3) | (F, −4) |
| B | 001 | 0 | 1 | 3 | (B, 0) | (C, 2) | (B, 1) | (F, 3) | (E, 5) |
| C | 010 | 1 | 4 | 1 | (C, 0) | (B, −1) | (C, 1) | (D, 0) | (D, −1) |
| D | 100 | 0 | 1 | 2 | (B, 0) | (C, 2) | (D, 1) | (D, 0) | (D, −1) |
| E | 101 | 1 | 4 | 1 | (A, 0) | (A, −1) | (E, −2) | (F, −3) | (E, −1) |
| F | 110 | 1 | 4 | 2 | (C, 0) | (B, −1) | (F, 1) | (E, 3) | (F, 2) |"""

def read_table():
    rows = {}
    for line in TABLE.splitlines():
        parts = [x.strip() for x in line.replace("−","-").split("|")[1:-1]]
        label, triple = parts[:2]
        data = tuple(map(int, parts[2:5]))
        edges = [(v[1], int(v[4:-1])) for v in parts[5:]]
        assert len(edges) == 5
        rows[label] = (tuple(map(int, triple)), *data, edges)
    assert len(rows) == 6
    return rows

def check_table(rows):
    codes = {data[0]: name for name, data in rows.items()}
    for i, ((e, u, v), delta, lower, cap, edges) in rows.items():
        assert lower == 1 + 3*delta and cap + 3*delta >= 2
        w = 1-u-v
        f = [u,w,u,v,u,v] if e else [u,v,u,v,w,v]
        bits = [0,0,e,1,1]
        b = [f[r] if bits[r] else f[r+1] for r in range(5)]
        assert sum(f[:5]) == 1 + u + (u if e else v)
        assert sum(b) == 1 + 2*(u if e else v)
        for r,(j,t) in enumerate(edges):
            assert j == codes[(bits[r], f[r], f[r+1])]
            assert t == 3*sum(b[:r])-r
            _, delta2, lower2, cap2, _ = rows[j]
            assert delta2 == delta + sum(b[:r])-sum(f[:r])
            assert lower2 <= 2*(3 if i=="C" else lower)+t
            assert cap2 <= 2*cap-t
    print("All 30 transitions and inequalities agree.")
    return codes

def check_counts(rows, codes, depth=8):
    d = list(continuants(5**depth+1))
    t = s = k = 0
    lo = hi = 0
    for n in range(5**depth+1):
        f, v = 1-d[n]%2, 1-d[n+1]%2
        e = bit(n)
        if n == 5**k:
            assert 3*t == 3*s == n-2**k and f == 0
            if k >= 2:
                assert (lo, hi) == (1-2**k, 2**k-2)
            print("power", k, "count", t, "discrepancy extrema", lo, hi)
            if k == depth:
                break
            k += 1
        diff = 3*t - n
        lo, hi = min(lo, diff), max(hi, diff)
        if n > 0:
            label = codes[e,f,v]
            _, delta, lower, cap, _ = rows[label]
            assert s-t == delta
            assert lower-int(n==2)-2**k <= 3*s-n <= 2**k-cap
            if k >= 2:
                assert 1-2**k <= diff <= 2**k-2
                if n == 5**k-1:
                    assert diff == 1-2**k
                if n == (5**k+1)//2:
                    assert diff == 2**k-2
        t += f
        s += f if e else v
    print("All counts checked through",5**depth)

if __name__ == "__main__":
    assert __debug__
    rows = read_table()
    check_counts(rows, check_table(rows))
