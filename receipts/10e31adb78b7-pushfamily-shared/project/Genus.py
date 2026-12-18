"""Pair collisions for the explicit pencil. Independent group-algebra computation."""
from RealBraid import *
from collections import Counter
import math
els=[a for a in it.product(K,repeat=4) if det(a)==1]
assert len(els)==504
idx={g:i for i,g in enumerate(els)}
table=[[idx[mult(x,y)]for y in els]for x in els]
iv=[idx[inv(g)]for g in els]
one=idx[I]
def order(x):
    y=x
    for i in range(1,505):
        if y==one:return i
        y=table[x][y]
    assert False
orders=list(map(order,range(504)))
def diag(i):return idx[(P[4*i%7],0,0,P[-4*i%7])]
def cc(x):return sorted({table[table[i][x]][iv[i]] for i in range(504)})
labels=[1,2,4,-4,-2,-1,0]
C=[cc(diag(i) if i else idx[J])for i in labels]
assert [len(x)for x in C]==[72]*6+[63]
def coeff(l):
    a=Counter({one:1})
    for j in l:
        b=Counter()
        for x,n in a.items():
            for y in C[j]:b[table[x][y]]+=n
        a=b
    return a
def index(i,j):
    rest=[k for k in range(7) if k not in (i,j)]
    count=coeff(rest)
    tally=Counter()
    for x,y in it.product(C[i],C[j]):
        z=table[x][y]
        m=1 if table[y][x]==z else orders[z]
        tally[m]+=count[iv[z]]
    assert sum(tally.values())==17415143424
    # If the complementary five matrices commute, they belong to the same split torus.
    # Such tuples are fixed as inner classes. Correct before removing point stabilizers.
    if j==6:
        t=0
        for sign in it.product([-1,1],repeat=5):
            n=sum(s*labels[k] for s,k in zip(sign,rest))%7
            t+=sum(table[iv[x]][diag(-n)] in C[j] for x in C[i])
        tally[7]-=36*t;tally[1]+=36*t
    # Remove all reducible tuples. Work in a single affine point stabilizer.
    # When both elements are split and their eigenvalue ratios cancel, the product
    # is either 1 or a translation. Count commuting pairs by a common finite point.
    for sign in it.product([-1,1],repeat=6):
        w=[a*b for a,b in zip(sign,labels)]+[0]
        if sum(w)%7: continue
        if j==6:
            # There are 8^5 choices of translations for the five complementary
            # affine elements. Eight share a common second fixed point.
            tally[1]-=9*7*8
            tally[7]-=9*7*(8**5-8)
        else:
            tally[1]-=9*7*8**4
            tally[7 if (w[i]+w[j])%7 else 2]-=9*7*7*8**4
    assert sum(tally.values())==504*34512896
    assert all(n>=0 and n%(504*m)==0 for m,n in tally.items()),tally
    cycles={m:n//(504*m) for m,n in sorted(tally.items()) if n}
    return 34512896-sum(cycles.values()),cycles
if __name__=='__main__':
    cache={}
    tot=0
    for i,j in it.combinations(range(7),2):
        k=0 if j==6 else min(labels[j]*pow(labels[i],-1,7)%7,-labels[j]*pow(labels[i],-1,7)%7)
        pair=index(i,j)
        if k not in cache:cache[k]=pair
        assert cache[k]==pair
        h,cycles=cache[k]
        print(i,j,k,h,cycles)
        tot+=h
    assert tot==572162088 and 1+tot//2-34512896==251568149
    print('ramification',tot,'genus',1+tot//2-34512896)
