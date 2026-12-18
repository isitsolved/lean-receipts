"""Count all labelled candidates, including the test for connectedness."""
from collections import Counter
import itertools

def pairs(a):
    if not a:
        yield ()
        return
    for i in range(1,len(a)):
        for t in pairs(a[1:i]+a[i+1:]):
            yield ((a[0],a[i]),)+t

def cycles(s):
    left=set(s)
    lengths=[]
    while left:
        i=min(left)
        j=0
        while i in left:
            left.remove(i)
            j+=1
            i=s[i]
        lengths.append(j)
    return sorted(lengths)

def count(a,b,target):
    n=1+a+b
    v=list(range(n))
    s=[0]+v[2:a+1]+[1]+v[a+2:]+[a+1]
    matches=Counter()
    for M in pairs(v):
        t=v[:]
        for x,y in M:
            t[x]=y
            t[y]=x
        if cycles([s[j] for j in t])!=target: continue
        cross=any(1<=x<=a<y for x,y in M)
        matches[cross,M[0][1]<=a]+=1
    print(n, matches,'connected',sum(i for (x,y),i in matches.items() if x)//(a*b))
    return sum(i for (x,y),i in matches.items() if x)

def choices():
    u=(1,2,3,-1,-2,-3)
    v=[tuple(a+7*b for a,b in zip(u,z))for z in itertools.product(range(-1,2),repeat=6)]
    return [(w,-sum(w))for w in v if abs(sum(w))<=7 and sum(map(abs,w))+abs(sum(w))<=16+4*(sum(w)!=0) and (sum(map(abs,w))+abs(sum(w)))%4==0]

if __name__=='__main__':
    if not __debug__: raise SystemExit('enable assertions')
    print(choices())
    assert len(choices())==5
    assert count(3,4,[1,2,5])==12
    assert count(2,7,[1,2,3,4])==70
