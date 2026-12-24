"""Arithmetic of the rows at 2f, in the gap and at 3f. Python 3.12."""
from itertools import product
def rows(v):
    # v contributes coordinates of all double pairs except PQ.
    # A PQ has coordinates (0,1,-1).
    # All coefficients are strictly greater than 1/100, by .77<a<.78.
    c,d,e=v
    for s,w in product(range(8),range(21)):
        j=1-c+2*s-w
        if j<0:continue
        for r in range(2):
            t=s+w+r+e
            p=j-2*s+2*w-t-d
            if min(t,p)>=0:yield j,s,w,p,r,t
def main():
    if not __debug__:raise RuntimeError('Assertions required')
    pre=list(rows((0,0,0)))
    at2=[x for x in pre if x[-1]==1]
    def trace(x):
        j,s,w,p,r,t=x
        return 3*j-10*s-w+2*t
    print('second',[(x,trace(x)) for x in at2])
    assert len(at2)==3
    assert [x for x in at2 if 0<=trace(x)<=3 and x[0]<=1]==[(0,0,1,1,0,1)]
    gap=[x for x in pre if 0<=trace(x)<=3]
    assert len(gap)==4
    print('gap',gap)
    for name,v,offset in [('W',(2,-1,-2),8),('S',(2,-4,2),0)]:
        out=[(x,trace(x)+offset) for x in rows(v)]
        print(name,out)
        assert all(j+s+w>0 for (j,s,w,p,r,t),q in out)
        assert [(x,q)for x,q in out if 0<=q<=3]==([((1,1,0,0,1,0),1)] if name=='W' else [])
    print('OK')
if __name__=="__main__":main()
