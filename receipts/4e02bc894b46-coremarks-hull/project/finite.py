"""Direct eight-rule computations of the finite-height cluster counts.
Compare an independent interval stack, including optional short steps.
"""
from collections import Counter
from itertools import product
import sys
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


def count(h,n):
    table={}
    for m in range(1,n+1):
        for s in range(m):
            W=set()
            for w in product(range(h),repeat=m):
                z=closure(h,w,s)
                assert z==boxes(h,w,s)
                if z:W.add(w)
            table[m,s]=W
    for s in range(n):
        hist=Counter()
        for w in product(range(h),repeat=n):
            def hit(i,j):
                return i<j and w[i:j] in table[j-i,s-i if i<s<j else 0]
            cores=[]
            for i in range(n):
                for j in range(i+1,n+1):
                    if hit(i,j):
                        if not hit(i+1,j):cores.append((i,j))
                        break
            assert bool(cores)==hit(0,n)
            end=k=0
            for i,j in cores:
                assert j>end
                if i>=end and k:hist[k]+=1;k=0
                end=j;k+=1
            if k:hist[k]+=1
            else:hist[0]+=1
        yield [h,n,s]+[hist[i] for i in range(n+1)]
def main():
    for h,n in [(3,6),(4,6),(5,6),(6,5),(7,5)]:
        data=list(count(h,n))
        for s in range(1,n):assert data[s][3:]==data[n-s][3:]
        for row in data:print(','.join(map(str,row)),flush=True)
if __name__=="__main__":main()

