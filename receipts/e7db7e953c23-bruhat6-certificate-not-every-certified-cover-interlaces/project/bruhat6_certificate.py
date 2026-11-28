"""Standalone exact certificate, independent of the truncated-jet search. Python 3."""
from fractions import Fraction
from functools import lru_cache
from math import comb, prod


def one_line(word):
    v = list(range(1,7))
    for k in word:
        v[k-1],v[k] = v[k],v[k-1]
    return v


def length(w):
    return sum(a>b for i,a in enumerate(w) for b in w[i+1:])


def dimension(word, j):
    # At (1+z,1+2z,...,1+6z) this homogeneous key is a polynomial
    # of degree at most 15*j. Extrapolate from positive integers to 0.
    D = 15*j
    def sample(z):
        @lru_cache(None)
        def rec(pos,x):
            if pos==len(word):
                return prod(a**(j*(5-i)) for i,a in enumerate(x))
            i = word[pos]-1
            y = x[:i]+(x[i+1],x[i])+x[i+2:]
            value, remainder = divmod(x[i]*rec(pos+1,x)-x[i+1]*rec(pos+1,y), x[i]-x[i+1])
            assert remainder==0
            return value
        value = rec(0,tuple(1+i*z for i in range(1,7)))
        rec.cache_clear()
        return value
    return sum((-1)**(s-1)*comb(D+1,s)*sample(s) for s in range(1,D+2))


def eval_at(coeff,x):
    return sum(a*x**k for k,a in enumerate(coeff))


def check():
    words = [(3,4,5,3,4,1),(3,4,5,1,2,3,4)]
    u,v = map(one_line,words)
    assert u==[2,1,5,6,4,3] and v==[2,4,5,6,1,3]
    assert length(u)==len(words[0])==6 and length(v)==len(words[1])==7
    changed = u[:]
    changed[1],changed[4]=changed[4],changed[1]
    assert changed==v
    polys=[]
    for word in words:
        d=len(word)
        vals=[dimension(word,j) for j in range(d+2)]
        coeff=[sum((-1)**k*comb(d+1,k)*vals[h-k] for k in range(h+1))
               for h in range(d+2)]
        assert coeff[-1]==0
        while coeff[-1]==0:
            coeff.pop()
        assert sum(coeff)!=0
        polys.append(coeff)
    p,q=polys
    assert p==[1,81,512,592,131,3]
    assert q==[1,698,13492,44537,34836,6086,135]
    r=Fraction(-116,3)
    assert eval_at(p,-39)<0<eval_at(p,r)
    points=[r,-38,-4,-1,Fraction(-1,4),Fraction(-1,16),0]
    assert all((-1)**i*eval_at(q,x)>0 for i,x in enumerate(points))
    print('Bruhat cover',u,v)
    print('numerator rows',p,q)
    print('p has a real zero left of -116/3; all six zeros of q are right of it.')


if __name__=='__main__':
    check()
