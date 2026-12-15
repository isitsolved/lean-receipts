"""Independent enumeration of signed tableaus and modular subset sums."""
from itertools import product
from math import gcd, comb
from collections import Counter

def tri(m):
    return m*(m-1)//2

def ballot(n, prefix=(), balance=0):
    if len(prefix)==n:
        yield prefix
        return
    yield from ballot(n,prefix+(0,),balance+1)
    if balance:
        yield from ballot(n,prefix+(1,),balance-1)

def key(n,m,r):
    return gcd(n,m,r-tri(m))

def first(n,m,r,j,s):
    d=gcd(n,m)
    for h in range(2,d+1):
        if d%h==0 and ((r-tri(m))%h==0) != ((s-tri(j))%h==0):
            return h, 1 if (r-tri(m))%h==0 else -1
    return 0,0

def tableaux():
    total=pairs=0
    for n in range(1,11):
        freq=Counter()
        for row in ballot(n):
            t=sum(row)
            down=[row[i-1]<row[i] for i in range(1,n)]
            for signs in product(range(2),repeat=n):
                M=sum(i for i in range(1,n)
                      if (not signs[i] if down[i-1] else signs[i-1]))
                freq[t,sum(signs),M%n]+=1
                total+=1
        for m in range(n+1):
            for j in {m,n-m}:
                for r,s in product(range(n),repeat=2):
                    pairs+=1
                    h,sign=first(n,m,r,j,s)
                    diff=[freq[t,m,r]-freq[t,j,s] for t in range(n//2+1)]
                    assert (not any(diff))==(key(n,m,r)==key(n,j,s))==(h==0)
                    if not h:
                        continue
                    if 0<m<n:
                        assert sign*diff[0]>0
                    elif n in (key(n,m,r),key(n,j,s)):
                        assert diff[0]==sign
                        if h<n:
                            assert diff[h]==sign
                    else:
                        assert not any(diff[:h]) and diff[h]==sign, (n,m,r,j,s,h,diff)
    print('signed two-row tableaux, comparisons',total,pairs)

def rows(limit=120):
    pairs=0
    for n in range(2,limit+1):
        dp=[[0]*n for _ in range(n+1)]
        dp[0][0]=1
        for i in range(n):
            for k in range(i+1,0,-1):
                prev=dp[k-1]
                dp[k]=[u+prev[r-i] for r,u in enumerate(dp[k])]
        for m in range(1,n):
            d=gcd(n,m)
            reps={}
            for r,count in enumerate(dp[m]):
                assert reps.setdefault(key(n,m,r),count)==count
                assert dp[n-m][(r-tri(m)+tri(n-m))%n]==count
            assert sum(dp[m])==comb(n,m)
            for x,y in product(reps,repeat=2):
                h,sign=first(n,m,x+tri(m),m,y+tri(m))
                if h:
                    assert sign*(reps[x]-reps[y])>0
                pairs+=1
    print('subset DP to n, comparisons of gcd classes',limit,pairs)

if __name__=='__main__':
    assert __debug__
    tableaux()
    rows()
