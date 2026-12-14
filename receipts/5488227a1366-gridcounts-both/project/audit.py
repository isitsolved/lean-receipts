"""Independent finite tests for both conjectures. Python >= 3.10, no dependencies."""
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial
from pathlib import Path
import sys

def close(x, rows, cols, power=True):
    """Bit-parallel form of the eight unordered pairs in Figure 2."""
    all_bits = (1 << (rows * cols)) - 1
    first = all_bits // ((1 << cols) - 1)
    last = first << (cols - 1)
    while True:
        east = (x & ~first) >> 1
        west = (x & ~last) << 1
        north = (x << cols) & all_bits
        south = x >> cols
        z = x | (east & west) | (north & south) | ((east | west) & (north | south))
        if power:
            z |= ((east >> cols) & (west << cols)) | ((west >> cols) & (east << cols))
        if x == z:
            return z
        x = z

def slow(x, rows, cols, power=True):
    """Reference implementation using explicit pairs, with no row bit operations."""
    points = [(r, c) for r in range(rows) for c in range(cols)]
    on = {p for j, p in enumerate(points) if x >> j & 1}
    while True:
        old = len(on)
        for r, c in points:
            cross = [(r-1,c), (r+1,c), (r,c-1), (r,c+1)]
            if (sum(p in on for p in cross) >= 2 or
                (power and any((r-1,c-s) in on and (r+1,c+s) in on for s in (-1,1)))):
                on.add((r,c))
        if len(on) == old:
            return sum(1 << (r*cols+c) for r, c in on)

def strip_test(x,m):
    r = [(j, ((x>>j)&1) + 2*((x>>(j+m))&1)) for j in range(m)]
    v = [(j,t) for j,t in r if t]
    if not v or v[0][0] != 0 or v[-1][0] != m-1:
        return False
    spark = any(t==3 for j,t in v)
    for (i,t),(j,u) in zip(v,v[1:]):
        if j-i>2:
            return False
        spark |= (j==i+1 and t != u)
    return spark

def poly(m):
    # Index = number of seeds. Pick occupied columns, then colour them.
    c = Counter()
    for r in range(1,m+1):
        if m-r>r-1:
            continue
        choices = comb(r-1,m-r)
        for d in range(r+1):
            c[r+d] += choices * comb(r,d) * 2**(r-d)
        c[r] -= choices * 2**(m-r+1)
    return +c

def strips(lines):
    for m in range(1,10):
        counts = Counter()
        for x in range(1 << (2*m)):
            full = close(x,2,m)==(1<<(2*m))-1
            assert full == strip_test(x,m), (m,x)
            if full:
                counts[x.bit_count()] += 1
        assert counts==poly(m)
    for k in range(1,7):
        m = 2*k+1
        count = [0,0]
        for c in combinations(range(2*m),k+2):
            x = sum(1<<j for j in c)
            if close(x,2,m) == (1<<(2*m))-1:
                count[len({j%m for j in c})==k+2] += 1
        assert count==[(k+1)*2**k, 3*k*(k+1)*2**(k-1)]
        assert sum(count)==poly(m)[k+2]==(k+1)*(3*k+2)*2**(k-1)
        lines.append(f'strip,{m},{comb(2*m,k+2)},{sum(count)},{count[0]},{count[1]}')

def separable(p):
    # First available direct / skew cut. No geometric closure here.
    if len(p)==1:
        return True
    for j in range(1,len(p)):
        a,b=p[:j],p[j:]
        if max(a)<min(b) or min(a)>max(b):
            return separable(a) and separable(b)
    return False

def terminal(p,reverse):
    # Coordinates are coarse inclusive endpoints.
    v=[(i,i,j,j) for i,j in enumerate(p)]
    while True:
        indices=range(len(v)-1)
        for i in reversed(indices) if reverse else indices:
            l,r,b,t=v[i]
            L,R,B,T=v[i+1]
            if t+1==B or T+1==b:
                v[i:i+2]=[(l,R,min(b,B),max(t,T))]
                break
        else:
            return v

def rectmask(v,scale,n):
    m=scale*(n-1)+1
    return sum(((1<<(scale*(r-l)+1))-1) << (j*m+scale*l)
               for l,r,b,t in v for j in range(scale*b,scale*t+1))

def expand(x,n):
    m=2*n-1
    rows=[]
    for i in range(n):
        line=(x>>(n*i)) & ((1<<n)-1)
        u=sum(((line>>j)&1)<<(2*j) for j in range(n))
        rows.append(u | ((u<<1)&(u>>1)))
    out=sum(row<<(2*i*m) for i,row in enumerate(rows))
    return out | ((out<<m)&(out>>m))

def compositions(n):
    if n==0:
        yield ()
    for i in range(1,n+1):
        for rest in compositions(n-i):
            yield (i,)+rest

def squares(lines):
    sch=[1]
    totals=[]
    bondless=[0]
    for n in range(1,9):
        m=2*n-1
        if n>1:
            sch.append(sch[-1]+sum(sch[i]*sch[-1-i] for i in range(n-1)))
        dist=Counter()
        q=0
        for p in permutations(range(n)):
            x=sum(1<<(i+n*j) for i,j in enumerate(p))
            y=sum(1<<(2*i+2*m*j) for i,j in enumerate(p))
            u=close(x,n,n,False)
            v=close(y,m,m)
            if n<=5:
                assert slow(x,n,n,False)==u and slow(y,m,m)==v
            assert expand(u,n)==v, p
            blocks=terminal(p,False)
            assert blocks==terminal(p,True), p
            assert rectmask(blocks,1,n)==u and rectmask(blocks,2,n)==v, p
            assert separable(p)==(len(blocks)==1)==(v==(1<<(m*m))-1), p
            dist[tuple(r-l+1 for l,r,b,t in blocks)] += 1
            q+=all(abs(a-b)!=1 for a,b in zip(p,p[1:]))
        bondless.append(q)
        for sizes in compositions(n):
            num=bondless[len(sizes)]
            for s in sizes:
                num*=sch[s-1]
            assert dist[sizes]==num,(n,sizes)
        assert dist[n,]==sch[n-1] and sum(dist.values())==factorial(n)
        lines.append(f'square,{m},{factorial(n)},{dist[n,]},,')
        totals.append(sum(dist.values()))
    assert sum(totals[1:])==46232

def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    for mask in range(512):
        for power in (True,False):
            assert close(mask,3,3,power)==slow(mask,3,3,power)
    lines=['family,width,candidates,spanning,double_column,singletons_only']
    strips(lines)
    squares(lines)
    text='\n'.join(lines)+'\n'
    f=Path(__file__).with_name('checks.csv')
    if '--write' in sys.argv:
        f.write_bytes(text.encode())
    if f.exists():
        assert f.read_text(encoding='ascii')==text
    print(text,end='')
    print('All checks passed.')

if __name__=='__main__':
    main()

