"""Produce a density certificate using degree 65 polynomials with integral coefficients."""
from Cert import cert,tr,square,ev,shift,comb,mul,Path,json
from math import gcd
assert __debug__
x=[30+7*j+j*j//16 for j in range(1,17)]
y=[30]+x[:-1]
p,q,u,z=cert(30,x,y)
g=gcd(*p,*q,*u,*z)
p,q,u,z=[[v//g for v in b]for b in (p,q,u,z)]
assert p==mul(mul([30,-1],square(x)),u)
assert q==tr(p)==mul(square(y),z)
assert min(shift(u,30))>=0
assert min(shift(z,16))>=0
assert min(sum(z[i]*16**i*comb(33-i,j-i)for i in range(j+1))for j in range(34))>=0
assert p[0]>0 and q[0]>0
assert 30**36*p[0]*1000**36*106**36<333**36*9541**36*q[0]
assert 9541**72*73*2**304*157**32<1789**72*1000**72
def data(t,v,s='Int'):return 'def '+t+' : List '+s+' := [\n  '+',\n  '.join(map(str,v))+']\n'
head='import Std\nset_option autoImplicit false\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 8192\nnamespace Density72\n'
Path('Design.lean').write_bytes((head+data('u',u)+data('z',z)+data('xs',x)+data('ys',y)+'end Density72\n').encode())
Path('density.json').write_bytes((json.dumps(dict(x=x,y=y,p=p,q=q,u=u,z=z),separators=(',',':'))+'\n').encode())
print('design degrees',*[len(a)-1 for a in (p,q,u,z)],flush=True)
