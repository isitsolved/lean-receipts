"""An enclosure of D using only exact integer operations."""
from math import comb,isqrt
from fractions import Fraction as F
from decimal import Decimal as Dec,getcontext
getcontext().prec=60

def decimal(x):return Dec(x.numerator)/Dec(x.denominator)
def integral(N=100,T=10**30):
    g=isqrt(T*T//2)
    a,b=T-g-1,T-g
    l,r=isqrt(a*T),isqrt(b*T)+1
    assert 0<l*l<=a*T<b*T<=r*r and 10*b<3*T
    P=M=0
    for n in range(N+1):
        B=sum(2**i*comb(2*i,i)*comb(2*(n-i),n-i) for i in range(n+1))
        if n>0:assert n*B==(12*n-6)*prev-32*(n-1)*older
        older,prev=(prev if n>0 else 0),B
        # lower / upper for T times each of three terms before division by sqrt(c)
        def term(x,j):return T*B*x**(n+j)*(1 if j==0 else 2)//(4**n*T**(n+j)*(2*n+2*j+1))
        P+=term(a,0)-term(b,1)-1+term(a,2)
        M+=term(b,0)+1-term(a,1)+term(b,2)+1
    L,U=F(P,r),F(M,l)
    R=F(3,5)
    tail=2*R**(N+1)*((N+2)-(N+1)*R)/(1-R)**2
    return L,U+tail,tail
if __name__=='__main__':
    for x in integral():print(decimal(x))
