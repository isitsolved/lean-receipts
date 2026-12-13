#!/usr/bin/env python3
"""Produce finite linear case splits. The emitted Lean files prove their own
coverage, including every discarded branch, by integer linear arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from pathlib import Path

J = [(1, 1, 2), (1, 1, -1), (-1, 2, 1), (-1, 2, -5), (2, -1, 1), (2, -1, -5)]


def solve(*equations):
    """Solve an affine system A x = b; the last column of each row is b."""
    a = [list(map(F, r)) for r in equations]
    for i in range(len(a)):
        piv = next((j for j in range(i, len(a)) if a[j][i]), None)
        if piv is None:
            raise ValueError(equations)
        a[i], a[piv] = a[piv], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(len(a)):
            if j != i:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return tuple(r[-1] for r in a)


def normalize(*row):
    a = lcm(*(r.denominator for r in row))
    shape = tuple(int(a*r) for r in row)
    assert gcd(*shape) == 1
    return shape


def atom(k):
    return f'({k})' if k < 0 else str(k)


def line(a, x, b, y, c):
    lhs = {(1,1):f'{x}+{y}', (-1,2):f'2*{y}-{x}',(2,-1):f'2*{x}-{y}'}[a,b]
    rhs = {2:'2*h', -1:'-h', 1:'h', -5:'-5*h'}[c]
    return f'{lhs} = {rhs}'


def alternatives(labels):
    return '|'.join(labels)


def close(row, ind='  ', unit='(Or.inl hu)', name='B'):
    args = ' '.join(map(atom, normalize(*row)))
    return f'{ind}exact {name}.shape {unit} {args} (by omega) (by decide +kernel)'


def split_options(options, var, ind, proof='omega', unit='(Or.inl hu)', name='B'):
    if not options:
        return [ind + proof]
    cases = sorted(options)
    es = ' ∨ '.join(f'{r.denominator}*{var} = {r.numerator}*h' for r in cases)
    out = [ind + f'have cut : {es} := by {proof}']
    if len(cases) == 1:
        out.append(close(options[cases[0]], ind, unit, name))
    else:
        out.append(ind + 'rcases cut with ' + alternatives(['cut']*len(cases)))
        for r in cases:
            out.append(close(options[r], ind+'· ', unit, name))
    return out


def triple_cases():
    out = []
    args = '''{h x y z : ℤ} (B : Trapped h x y z)
    (hh : 0 < h) (hu : h%3 ≠ 0) (hx : Free h x) (hy : Free h y) (hz : Free h z)
    (xy : x ≤ y) (yz : y ≤ z)'''
    for i, (a,b,c) in enumerate(J):
        out += [f'private theorem triple{i} {args}',
                f'    (p : {line(a,"x",b,"y",c)}) (q : Jam h x z) (r : Jam h y z) : False := by',
                '  unfold Jam at q r', '  unfold Free at hx hy hz', '  rcases q with q|q|q|q|q|q']
        for d,e,f in J:
            opts = {}
            for g,j,k in J:
                x,y,z = solve((a,b,0,c),(d,0,e,f),(0,g,j,k))
                if x <= y <= z and all(abs(v) != 1 for v in (x,y,z)):
                    opts[x] = (1,x,y,z)
            lines = split_options(opts,'x','    ')
            lines[0] = '  · '+lines[0].strip()
            out += lines
        out += ['']
    out += [f'theorem Trapped.threeLinear {args}',
            '    (p : Jam h x y) (q : Jam h x z) (r : Jam h y z) : False := by',
            '  unfold Jam at p', '  rcases p with p|p|p|p|p|p']
    out += [f'  · exact triple{i} B hh hu hx hy hz xy yz p q r' for i in range(6)]
    return out+['']


def mixed_cases(one):
    def init(a,b,c,d,e,f):
        return solve((-a,b,c),(-d,-e,f))
    def works(u,v):
        return any(a*u+b*v == c for a,b,c in J)
    pairs = {init(*p,*q) for p,q in product(J,repeat=2)}
    pairs = sorted((x,y) for x,y in pairs if abs(x) != 1 and y>=0)
    out = []
    name = 'one' if one else 'two'
    u,v,pr,qr = ('y','z','-x','z') if one else ('z','y','-y','z')
    args = '''{h x y z : ℤ} (B : Trapped h x y z)
    (hh : 0 < h) (hu : h%3 ≠ 0) (hx : Free h x)'''
    args += (' (y0 : 0 ≤ y) (yz : y ≤ z)' if one else
             ' (hy : Free h y) (z0 : 0 ≤ z) (xy : x ≤ y)')
    rest = f'(r : Jam h ({pr}) {qr}) (s : Jam h ({pr}) (-{qr}))'
    if not one:
        rest += ' (t : Jam h x y)'
    for i,(a,b,c) in enumerate(J):
        out += [f'private theorem {name}{i} {args}',
                f'    (p : {line(a,"(-x)",b,u,c)}) (q : Jam h (-x) (-{u}))',
                f'    {rest} : False := by',
                '  unfold Jam at q r s'+('' if one else ' t'),
                '  unfold Free at hx'+('' if one else ' hy'),
                '  rcases q with q|q|q|q|q|q']
        for d,e,f in J:
            x,w = init(a,b,c,d,e,f)
            opts = {}
            if (x,w) in pairs:
                if one:
                    opts = {z:(1,x,w,z) for a1,z in pairs if a1==x and w<=z}
                else:
                    opts = {y:(1,x,y,w) for y,c1 in pairs if c1==w and x<=y and works(x,y)}
            lines = split_options(opts,v,'    ')
            lines[0] = '  · '+lines[0].strip()
            out += lines
        out += ['']
    out += [f'theorem Trapped.{name}Linear {args}',
            f'    (p : Jam h (-x) {u}) (q : Jam h (-x) (-{u}))',
            f'    {rest} : False := by',
            '  unfold Jam at p', '  rcases p with p|p|p|p|p|p']
    callargs = 'y0 yz p q r s' if one else 'hy z0 xy p q r s t'
    out += [f'  · exact {name}{i} B hh hu hx {callargs}' for i in range(6)]
    return out+['']


def write(name, imports, body):
    header = ['import ' + s for s in imports] + [
        '', '/- Generated by finite.py. Every case split is proved in this file. -/',
        'namespace ForbiddenBase','set_option linter.unusedVariables false','']
    Path(name+'.lean').write_text('\n'.join(header+body+['end ForbiddenBase','']))


PAIRS = [(1,-1),(1,2),(1,5),(1,-7),(4,-7),(5,-5),(7,11)]
CLIP = sorted({x for a,b in PAIRS for t in (a,b,3) for x in [t,-t]})


def inject(i, n):
    term = '(by omega)'
    if i < n-1:
        term = '(Or.inl ' + term + ')'
    for _ in range(i):
        term = '(Or.inr ' + term + ')'
    return 'exact ' + term


def jam_cases(signed):
    out = ['  unfold Jam at p q', '  unfold '+('Opp' if signed else 'Clip'),
           '  rcases p with p|p|p|p|p|p <;> rcases q with q|q|q|q|q|q']
    for (a,b,c),(d,e,f) in product(J,repeat=2):
        if a*e==b*d:
            out.append('  · omega')
            continue
        x,y=solve((a,b,3*c),(d,e,-3*f))
        if signed and (x<0 or x>abs(y)):
            out.append('  · omega')
            continue
        choices=PAIRS if signed else CLIP
        out.append('  · '+inject(choices.index((x,y) if signed else x),len(choices)))
    return out+['']


def pair_forms():
    out = ['def Clip (h w : ℤ) : Prop :=',
           '  ' + ' ∨ '.join(f'w={i}*h' for i in CLIP),
           '', 'def Band (h x y z : ℤ) : Prop :=',
           '  Clip h (2*y+2*z-x) ∨ Clip h (2*x+2*z-y) ∨ Clip h (2*x+2*y-z)','']
    for nm in ['Opp','PosPair']:
        out += [f'def {nm} (h x y : ℤ) : Prop :=',
                '  '+' ∨\n  '.join(f'(3*x={a}*h ∧ 3*y={b if nm=="Opp" else abs(b)}*h)' for a,b in PAIRS),'']
    out += ['theorem tiny {h x y : ℤ} (hh : 0<h) (p : Jam h x y) (q : Jam h (-x) (-y)) :',
            '    Clip h (3*x) := by']
    out += jam_cases(False)
    out += ['theorem opposite {h x y : ℤ} (hh : 0<h) (x0 : 0 ≤ x) (xy : x ≤ y ∨ x ≤ -y)',
            '    (p : Jam h x y) (q : Jam h (-x) (-y)) : Opp h x y := by']
    out += jam_cases(True)
    out += ['theorem Opp.positive {h x y : ℤ} (p : Opp h x y) (hh : 0<h) :',
            '    PosPair h x y.natAbs := by','  unfold Opp at p','  unfold PosPair',
            '  rcases p with p|p|p|p|p|p|p']
    out += ['  · '+inject(i,len(PAIRS)) for i in range(len(PAIRS))]
    return out+['']


def p_units():
    pairs = [(a,abs(b)) for a,b in PAIRS]
    out = ['theorem Trapped.threeReduced {h x y z : ℤ} (B : Trapped h x y z)',
           '    (hh : 0<h) (hu : x%3 ≠ 0) (p : PosPair h x y)',
           '    (q : PosPair h x z) (r : PosPair h y z) : False := by',
           '  unfold PosPair at p q r', '  rcases p with p|p|p|p|p|p|p']
    for a,b in pairs:
        opts = {F(c,3):(3,a,b,c) for x,c in pairs if x==a and (b,c) in pairs}
        part = split_options(opts, 'z', '    ', unit='(Or.inr hu)')
        part[0] = '  · ' + part[0].strip()
        out+=part
    out += ['', 'theorem Trapped.repeatedReduced {h x y : ℤ} (B : Trapped h x y h)',
            '    (hu : x%3 ≠ 0) (p : Opp h x y) : False := by',
            '  unfold Opp at p','  rcases p with p|p|p|p|p|p|p']
    out += [close((3,a,b,3),'  · ','(Or.inr hu)') for a,b in PAIRS]
    return out + ['']


def bands(start, end):
    out=[]
    for i,(x,y) in enumerate(PAIRS):
        if not start<=i<end:
            continue
        out += [f'theorem band{i} {{h x y z : ℤ}} (B : Trapped h x y z)',
                f'    (hh : 0<h) (hu : x%3 ≠ 0) (z0 : 0≤z) (p : 3*x={x}*h ∧ 3*y={y}*h)',
                '    (q : Band h x y z) : False := by',
                '  unfold Band Clip at q','  rcases q with q|q|q']
        for c,k in [(x-2*y,2),(y-2*x,2),(2*x+2*y,1)]:
            out.append('  · rcases q with ' + alternatives(['q']*len(CLIP)))
            for j in CLIP:
                z = F((3*j if k==2 else -3*j)+c,k)
                if z<0:
                    out.append('    · omega')
                else:
                    out.append(close((3,x,y,z),'    · ',unit='(Or.inr hu)'))
        out+=['']
    return out


def combine_bands():
    out=['theorem Trapped.twoReduced {h x y z : ℤ} (B : Trapped h x y z)',
          '    (hh : 0<h) (hu : x%3 ≠ 0) (z0 : 0≤z) (p : Opp h x y)',
          '    (q : Band h x y z) : False := by','  unfold Opp at p',
          '  rcases p with p|p|p|p|p|p|p']
    out += [f'  · exact band{i} B hh hu z0 p q' for i in range(len(PAIRS))]
    return out+['']


if __name__ == '__main__':
    write('UnitCases',['Scale'],triple_cases()+mixed_cases(True)+mixed_cases(False))
    write('Pairs',['Scale'],pair_forms()+p_units())
    write('BandA',['Pairs'],bands(0,2))
    write('BandB',['Pairs'],bands(2,4))
    write('BandC',['Pairs'],bands(4,6))
    write('BandD',['Pairs'],bands(6,7))
    write('ThreeCases',['BandA','BandB','BandC','BandD'],combine_bands())
