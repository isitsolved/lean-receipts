"""A short modular continued-fraction certificate independent of walk enumeration."""
from math import prod

M=5**10

def fraction():
    assert prod((2*h+1)**2 for h in range(18))%M==0
    a=b=[1]
    for h in reversed(range(17)):
        new=b+[0]*max(0,len(a)+1-len(b))
        for j,x in enumerate(a,1):
            new[j]=(new[j]-(2*h+1)**2*x)%M
        a,b=b,new
    return a,b


def remainder(a,b,den):
    d=len(den)-1
    c=[0]*(2*d-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    for k in range(len(c)-1,d-1,-1):
        lead=c[k]%M
        for i in range(1,d+1):
            c[k-i]-=lead*den[i]
    return [x%M for x in c[:d]]


def initial_terms(numerator,den):
    d=len(den)-1
    initial=[]
    for n in range(d):
        a=numerator[n] if n<len(numerator) else 0
        initial.append((a-sum(den[j]*initial[n-j] for j in range(1,n+1)))%M)
    return initial


def reduce_power(exponent,den):
    d=len(den)-1
    result=[1]+[0]*(d-1)
    power=[0,1]+[0]*(d-2)
    while exponent:
        if exponent%2:
            result=remainder(result,power,den)
        exponent//=2
        power=remainder(power,power,den)
    return result


if __name__=='__main__':
    numerator,den=fraction()
    initial=initial_terms(numerator,den)
    result=reduce_power(785,den)
    residue=sum(x*y for x,y in zip(initial,result))%M
    assert residue==4*5**9==7812500
    print('numerator',numerator,'denominator',den,sep='\n')
    print('initial values',initial,'remainder of X^785',result,sep='\n')
    print('dot product modulo 5^10:',residue)
    # Nine consecutive equal terms of a monic recurrence propagate forever.
    values=lambda n: sum(x*y for x,y in zip(initial,reduce_power(n,den)))%M
    before=[values(785+j) for j in range(9)]
    after=[values(785+156250+j) for j in range(9)]
    assert before==after
    assert values(19535)==4687500
    large=(5**101+15)//4
    assert (large-19535)%156250==0 and values(large)==4687500
    print('equal length-9 blocks at 785 and 157035:',before)
    print('L_19535 modulo 5^10:',values(19535))
    # An exact valuation below ten is determined by the indicated residue.
    for n in range(4,785):
        predicted=2
        if n%2:
            u=4*n-15
            predicted=3
            while u%5==0:
                u//=5
                predicted+=1
        assert predicted<10 and values(n)%5**(predicted+1) in [
            c*5**predicted for c in range(1,5)]
    print('all earlier eligible orders 4 through 784 agree')
