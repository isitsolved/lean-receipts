"""Independent composite test. Global group of this control is cyclic."""
from Local157 import Oracle
from CRT import encode,decode,reconstruct,side_costs,bill
import sys
if not __debug__:raise SystemExit('enable assertions')
def test():
    # Use a scalar multiple to force the zero vector at 157. Its mod-3
    # reduction remains primitive. Check every coefficient by homogeneity.
    z=157
    a=[4*z,-4*z]+[0]*71
    B=9376*z*z+1
    cap=([1]*73,[1]*73)
    res=Oracle(0)
    k,l=[side_costs(i,B,cap)[1]for i in range(2)]
    print('scaled cyclic costs, precision',*bill(a,B,cap),k,l,flush=True)
    data=encode(a,B,cap)
    c=decode(data,res,B,cap)
    assert c==[x%3**k for x in a]
    f,g=reconstruct(c,res,B,cap)
    from Trees import reconstruct as plain,parameters
    F,G=plain([4,-4]+[0]*71,parameters(9377,cap))
    for u,v in [(f,F),(g,G)]:
        assert len(u)==len(v)==74
        assert u==[b*z**j for j,b in enumerate(v)]
    print('all 148 coefficients match scaled cyclic control',f[2],g[2],flush=True)
if __name__=='__main__':test()
