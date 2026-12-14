"""Audit the integral and numerical comparisons using Python 3.11+."""
from decimal import Decimal as D,getcontext
from fractions import Fraction as F
import csv,hashlib
from pathlib import Path
from integral import integral,decimal
from math import asin,sqrt,sin
import check

def elliptic(n=4096):
    c=1-1/sqrt(2)
    a=asin(sqrt(2*c))
    step=a/n
    v=0
    for j in range(n+1):
        m=1 if j in (0,n) else (4 if j%2 else 2)
        v+=m/sqrt(1-sin(step*j)**2/2)
    return 1/3+sqrt(2)*v*step/(9*c)

def compare():
    lo,hi,tail=integral()
    assert F('1.8253774105311639096')<lo<hi<F('1.8253774105311639097')
    assert abs(float(lo)-elliptic())<1e-12
    print('enclosure',decimal(lo),decimal(hi))
    print('tail',decimal(tail))
    print('elliptic diagnostic',elliptic())
    getcontext().prec=60
    s=D(2).sqrt()
    C=(1+(1-1/s)*(1+s).ln()+(2+s)*s.ln())/2
    constant=(decimal(lo)+decimal(hi))/2
    path=Path('certificates.csv')
    assert hashlib.sha256(path.read_bytes()).hexdigest()=='a0b6dfb242b3258683ddd22a9b11fba28c5c7b6e589ea777b057e511bbbe3ddd'
    lines=['h,gap,S,residual,residual_over_log']
    for h,P,d,v in list(csv.reader(open(path)))[1:]:
        h=D(h)
        gap=D(d)/2**int(P)
        err=D(v)/2**int(P)
        z=gap.ln()+h*h.ln()/2-C*h
        S=z/h.sqrt();r=z-h.sqrt()*constant
        assert err/gap<D('1e-8')
        row=f'{h},{gap:.10E},{S:.8f},{r:.8f},{r/h.ln():.8f}'
        lines.append(row)
        if int(h) in (40,64,80,100,128,160,200):print(row)
    Path('comparison.csv').write_bytes(('\n'.join(lines)+'\n').encode())
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    compare()
    check.atom_checks()
    check.examples()
