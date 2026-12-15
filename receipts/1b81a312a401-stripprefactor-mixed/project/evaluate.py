"""Numerical diagnostics only. No external Python modules required."""
from decimal import Decimal as D,getcontext
from pathlib import Path

getcontext().prec=50
getcontext().Emax=10000000
q=D(2).sqrt();c=1-1/q;a=q-1;gamma=1-q/4
C=(1+c*(1+q).ln()+(2+q)*q.ln())/2
D0=D('1.82537741053116390964')
delta=a*(1-c).sqrt();j0=q/3
pi=D('3.1415926535897932384626433832795028841971693993751')
L0=6*delta*j0/(a*pi.sqrt())
# integral from v=0 to c, divided by c
corr=(-c/2-D(1)/2+(-(q+6)/4*(1-2*c/(2+q)).ln()+(9-5*q)/4*(1-2*c).ln()
      +(-3+4*q)/4*(1-c).ln()+(1-q)/4*(1/(1-c)-1))/c)
L1=L0*corr.exp()
def top(M):
    def trial(k):
        x=D(k)
        return (x/2*((c*x).ln()-1)-(x/c).sqrt()-gamma*x.ln()).exp()
    b,d,e,f=map(trial,range(M,M+4))
    for k in range(M-1,0,-1):
        b,d,e,f=2*((2*k+1)*b+2*k*d-2*e-f)/k**2,b,d,e
    return 2*L1*(b-2*e-f)
if __name__=='__main__':
    print("L0, integral, L1", L0,corr,L1)
    for M in (100,1000,10000,100000,1000000):
        K=top(M)
        print(M,K,K.ln())
    for i in [200,500,501,1000]:
        h,p,l,u=map(int,Path('cert%d.txt'%i).read_text().split())
        assert i==h and l>0 and u>l and 10**22*(u-l)<l
        h=D(h)
        gap=D(l+u)/D(2)**(p+1)
        E=gap.ln()+h*h.ln()/2-C*h-D0*h.sqrt()
        print(f'{h} {gap:.12E} {E:.8f} {E+D("1.25")*h.ln():.8f} {E+(2-gamma)*h.ln():.8f}')

