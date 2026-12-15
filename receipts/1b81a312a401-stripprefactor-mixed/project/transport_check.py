import sys
sys.path.insert(0,'.deps')
from sympy import symbols, sqrt, diff, cancel, factor, together
v=symbols('v');r=sqrt(2);c=1-r/2
def f(x):return cancel(together(x))
X=v*(1-2*v)/(1-v);y=v*(2+r)
b=v/(1-v)
def D(g):return f(2*X/diff(X,v)*diff(g,v))
db=D(b);dv=D(v)
det=1-2*v-b
t1=f((b*v/X+X*(v-1))/det)
b1=2*t1;g1=t1
fc=-2*b+X+v/X-1
hc=-X*(v/X-1-b)+X*(v-X)+X**2*v
bc=2*(db-b)-X-2*(db+b-X)*v
gc=bc-db+b-v+X+X*b
t2=f((bc*v+b*gc+X*b1*g1+b1*v+b*g1+X**2*g1+b*fc+hc)/det)
b2=f(2*t2+bc);g2=f(t2+gc)
d=(1-X)/2
p=f(c*diff(X,v)/(2*X))
R=f((y-v)/(1+b));Rp=-c*diff(R,v)
tb1=f(X*g1+v)
tg1=f(X*b1+b+X**2)
# x times order s coefficient
lb=f(tb1-d*dv); lg=f(tg1-d*db)
R1=f(-(lb+lg*R)/(1+b))
assert f(y*lb+lg*R+b*R1)==0 and R1==0
F2=g2+g1+fc
tb2=F2-2*b+X
tg2=b2+b1+b/X-1+X+X**2
ub2=y*F2+dv-2*v-2*b+X
ug2=tg2-db-b+X
def sec(V0,V1):
    return f(-d/X*(D(V1)-V1)+(d**2/X+p)*D(D(V0))/2)
lb2=sec(v,tb1);lg2=sec(b,tg1)
q=f(lg2*R+lg*R1/X-db*Rp)
e=f(-(tb2+lb2+tg2*R+q+R-X)/(1+b))
ef=f((dv+db*R)/(1+b))
a=f(ub2+y*lb2+ug2*R+q+b*e)
z=f(-y*dv-db*R+b*ef)
J=f(-a/z)
partial=-v-r**2/4+3/(2*(1-y))+(1-r/4)/y-(r+6)/(2*(2*v-2-r))+(9-5*r)/(2*(2*v-1))+(-3+4*r)/(4*(v-1))+(1-r)/(4*(v-1)**2)
assert f(J-partial)==0
R2=f(e+ef*J)
assert cancel((1-y)*J,extension=r).subs(v,c).simplify()==3*r*r/4
assert f(y*J).subs(v,0).simplify()==1-r/4
assert f(y*v+b*R-y*y/2)==0
assert f(R-y+v+b*R)==0
print("characteristic and transport identities checked")
print("J =",partial)
print("R2 =",factor(R2,extension=r))

