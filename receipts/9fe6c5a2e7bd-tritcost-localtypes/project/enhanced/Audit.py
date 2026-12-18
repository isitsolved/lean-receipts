"""Independent high-precision check of every short tree on the cyclic control."""
from Center import T,collide,components,exact_tree,raw_square,nearest,improved,costs
from math import isqrt
from fractions import Fraction


def run():
    assert 8*(Fraction(13,10)*73-72)**2 >=64**2
    for side in range(2):
        x=sum(k for h,v,k in costs(side))
        assert x==(4708,5592)[side]
        print('coefficient cost',side,x)
    a=[4,-4]+[0]*71
    B=9377
    H=T.Local(a,60)
    views={k:T.Local(a,k)for k in range(1,60)}
    counts=[0,0,0]
    for d in range(4,10):
        for s,t in T.shapes(d):
            q=improved(s,t,T.B)
            assert q[2]<q[1]
            k,h,fused=collide(s,t,T.B)
            counts[0 if h==4 else 1 if not fused else 2]+=1
            r=nearest(H.value(('T',s,t)),H.m,0)
            assert H.m>2*isqrt(raw_square(s,t,B))
            assert r*r<raw_square(s,t,B)
            l,w,m=collide(s,t,B)
            assert exact_tree(views[l],s,t,B)==r
    assert counts==[191,43,6]
    print('all 240 labels checked',counts)


if __name__=='__main__':run()
