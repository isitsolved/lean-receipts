"""Run with Python 3.11+ and assertions on. No external dependencies."""
from collections import Counter
from itertools import product
import sys
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")

def closure(h,w,s):
    # Literal rule iteration on a padded bit board. s counts letters left of the seam.
    n=len(w)
    width=2*n-1-(s>0)
    stride=width+2
    mask=sum(((1<<width)-1)<<(r*stride) for r in range(h))
    v=sum(1<<(r*stride+2*i-(0<s<=i)) for i,r in enumerate(w))
    while True:
        u,d,l,r=v>>stride,v<<stride,v>>1,v<<1
        z=v | (mask & ((u&d)|(l&r)|((u|d)&(l|r))|((u>>1)&(d<<1))|((u<<1)&(d>>1))))
        if v==z:return v==mask
        v=z

def boxes(h,w,s):
    st=[]
    for i,y in enumerate(w):
        a=b=y
        j=i
        while st:
            l,r,k=st[-1]
            near=max(l-b,a-r,0)
            far=max(b-l,r-a)
            if j==s:
                contact=near<=1 or (near==2 and (j-k>1 or i-j>0))
            else:
                contact=near==0 or near<=2<=far
            if not contact:break
            st.pop()
            j=k
            a,b=min(l,a),max(r,b)
        st.append((a,b,j))
    return len(st)==1 and st[0][:2]==(0,h-1)

def check_words(h,n):
    # Every occurrence and every seam. Tables store all word tests for direct use.
    def flags(m,s):
        d={}
        for w in product(range(h),repeat=m):
            yes=closure(h,w,s)
            assert yes==boxes(h,w,s),(h,w,s)
            d[w]=yes
        return d
    F={(m,s):flags(m,s) for m in range(1,n+1) for s in range(m)}
    for s in range(n):
        hist=Counter()
        for w in product(range(h),repeat=n):
            def hit(i,j):
                return F[j-i,s-i if i<s<j else 0][w[i:j]]
            longest=0
            for m in range(1,n+1):
                fail=[not hit(i,i+m) for i in range(n-m+1)]
                if any(fail):longest=m
                starts=[i for i in range(n-m) if fail[i+1] and hit(i,i+m+1)]
                assert any(fail)==(fail[0] or bool(starts))
                for i in starts:
                    b=next(j for j in range(i+1,i+m+2) if hit(i,j))
                    assert all(not hit(i+1,j) for j in range(i+2,b+1))
                    for k in starts:
                        if k<i<=k+m: assert b>k+m+1
            hist[longest]+=1
        assert sum(hist.values())==h**n
        for m in range(1,n+2):
            assert sum(hist[i] for i in range(m))==below(h,n,m,s)
        yield [h,n,s]+[hist[i] for i in range(1,n+1)]

def below(h,n,m,s=0):
    # L < m iff each length-m test passes. Store at most m-1 letters.
    if m>n:return h**n
    dp={():1}
    for j in range(1,n+1):
        nextdp=Counter()
        cut=s-(j-m) if j-m<s<j and s else 0
        for u,count in dp.items():
            for a in range(h):
                v=u+(a,)
                if len(v)<m:nextdp[v]+=count
                elif boxes(h,v,cut):nextdp[v[1:]]+=count
        dp=nextdp
    return sum(dp.values())

def main():
    rows=[]
    for h,n in [(3,6),(4,6),(5,6),(6,5),(7,5)]:
        for row in check_words(h,n):
            rows.append(row+[0]*(9-len(row)))
        print(h,n,rows[-n],rows[-n+n//2],flush=True)
    table=['height,n,seam,L1,L2,L3,L4,L5,L6']+[','.join(map(str,row)) for row in rows]
    more=['height,n,seam,m,count_L_less_than_m']
    for h,n,m in [(3,100,6),(4,80,5),(5,60,5),(6,50,5),(7,40,5)]:
        for s in [0,1,n//2,n-1]:
            count=below(h,n,m,s)
            assert count==below(h,n,m,n-s if s else 0)
            more.append(','.join(map(str,(h,n,s,m,count))))
    for name,data in [('hist.csv',table),('windows.csv',more)]:
        text='\n'.join(data)+'\n'
        if sys.argv[1:]==['--generate']:Path(name).write_bytes(text.encode('ascii'))
        assert Path(name).read_bytes()==text.encode('ascii')
    print("Both exact tables verified;",sum(h**n*n for h,n in [(3,6),(4,6),(5,6),(6,5),(7,5)]),"marked or ordinary samples")
if __name__=="__main__":main()

