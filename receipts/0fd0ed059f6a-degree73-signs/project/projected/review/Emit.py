"""Emit an exact kernel arithmetic replay for the fixed, declared input tables."""
from Saving import *
from pathlib import Path
assert __debug__
out=[]
def emit(s):out.append(s)
def ls(a):return '['+',\n '.join(map(str,a))+']'
emit("""import Std
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 20000

namespace Search73
/- Inputs are the 37 angular majorants, branch counts by prime and prefix,
   and first-layer moments. All are recomputed by external exact verifiers.
   This file certifies the remaining integer calculations only. -/
""")
emit('def angular : List Nat := '+ls([int(angles[i]*256000000) for i in range(37)]))
emit("""
def angle (j : Nat) := angular[min j (73-j)]!
def fits (b j m : Nat) : Bool :=
  (j == 2 && b ≤ 1000*m) ||
  (4 * (angle j)^2 * b^j * 73^(73-j) ≤
    (256000000*m)^2 * 1000^j * j^j * (73-j)^(73-j))

def prec (b m k : Nat) : Bool :=
  let js := (List.range 72).map (· + 2)
  js.all (fun j => fits b j (m*3^k)) &&
    js.any (fun j => !(fits b j (m*3^(k-1))))

def mult (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => mult n k * (n+k) / (k+1)

def orbits (d : Nat) :=
  ((List.range d).map (fun i => 157 ^ Nat.gcd d i)).sum / d

def tame : Nat :=
  mult (orbits 1) 2 * orbits 7 *
    (mult (orbits 1) 4 * mult (orbits 7) 4 +
     mult (orbits 2) 2 * mult (orbits 14) 2) / 157

/- For each coefficient, include the prime factors and branch multipliers
   imposed just before it, and an integer upper bound for the slot count. -/
abbrev Step := List (Nat × Nat) × Nat
def certify (b j m : Nat) : List Step → Bool
 | [] => j == 74
 | (ps,l)::xs =>
   let m' := m * (ps.map Prod.fst).prod
   fits b j (m'*l) && !(fits b j (m'*(l-1))) && certify b (j+1) m' xs

def size (steps : List Step) : Nat :=
  (steps.map fun r => r.2 * (r.1.map Prod.snd).prod).prod

/- For f = 1 or 2, count one residue root at exponent at most u. -/
def cap (f c u : Nat) : Nat :=
  if u == 0 then 0 else 2^(f*(c-(c+u-1)/u))
def both (f c u v : Nat) := cap f c u + cap f c v
def weight (d u top : Nat) : Int :=
  if u == top then 2^(d*top) else 2^(d*u) - 2^(d*(u+1))
def linearMoment (f c r : Nat) : Int :=
  let t := max c 8
  let us := List.range (t+1)
  (us.map fun u => weight 1 u t *
     (us.map fun v => weight 1 v t *
       Int.ofNat (both 1 1 u v * both 1 8 u v * (both f c u v)^r)).sum).sum
def quadraticMoment (c i : Nat) : Int :=
  ((List.range (c+1)).map fun w => weight 2 w c * Int.ofNat ((2*cap 2 c w)^i)).sum
def moment (f c r : Nat) : Int :=
  if f == 1 then linearMoment f c r
  else ((List.range (r+1)).map fun i =>
       Int.ofNat (mult (r-i+1) i) * linearMoment f c (r-i) * quadraticMoment c i).sum
""")
theorems=[]
def th(name,s):
    theorems.append(name)
    emit('theorem '+name+' : '+s+' := by decide +kernel')
for m,k in [(1,81),(157,76),(256,76),(40192,71)]:
    th('precision'+str(m),'prec 745383 '+str(m)+' '+str(k)+' = true')
th('linePrecision','prec 5963064 1 148 = true')
tame=sum(prod(comb(pop(157,d)+m-1,m)for d,m in mult)//157
   for mult in (((1,2),(7,1),(1,4),(7,4)),((1,2),(7,1),(2,2),(14,2))))
th('tameCount',f'tame = {tame}')
plain=weighted=base=0
for a,h,c in [(156,0,1),(190,3,16),(222,4,32),(226,4,96)]:
    start=M=157*2**(2*h)
    B=ceil_B(a)
    b=int(B*1000)
    steps=[]
    cost=1
    loose=[]
    for j in range(2,74):
        ps=[]
        for q,k in sched.get(str(a),[]):
            if k==j-1:
                assert M%q
                M*=q
                u=tail(q,k)
                ps.append(f'({q},{u})')
                cost*=u
        l=L(B,M,j)
        cost*=l
        steps.append('('+ls(ps)+','+str(l)+')')
        loose.append(L(B,start,j))
    emit(f'def steps{a} : List Step := '+ls(steps))
    th(f'intervals{a}',f'certify {b} 2 {start} steps{a} = true')
    e=144*h-(a if h else 0)
    emit(f'def cost{a} := 37 * tame * 2^{e} * size steps{a}')
    n=37*tame*2**e*cost
    t=trits(n)
    th(f'stratum{a}',f'cost{a} < 3^{t}')
    plain+=c*n
    base+=c*37*tame*2**e*prod(loose)
    if h:
        forms=sorted([r['point'] for r in rows if r['a']==a],key=lambda r:-len(r))
        f,g=[saving(r,h)[0]for r in forms]
        for field,v in enumerate([f,g],1):
            cut={190:4,222:12,226:22}[a]
            r=(2 if a==226 else 4)//field
            nbits=9+field*cut*r
            th(f'moment{a}f{field}',f'moment {field} {cut} {r} * {v.denominator} = {v.numerator} * (2:Int)^(2*{nbits})')
        d=2 if a==226 else 4
        w=(f+(d-1)*g)/d
        assert (n*w).denominator==1
        emit(f'def refined{a} := cost{a} * ({f.numerator} + {d-1} * {g.numerator}) / ({d} * {g.denominator})')
        assert f.denominator==g.denominator
        weighted+=c*int(n*w)
    else:
        weighted+=n
    print(a,b,t,trits(37*tame*2**e*prod(loose)))
print('before good primes',trits(base),float(F(base,3**trits(base))))
for tag,N in [('cost',plain),('refined',weighted)]:
    exp=trits(N)
    print(tag,exp,float(F(N,3**exp)))
    expr=f'cost156 + 16*{tag}190 + 32*{tag}222 + 96*{tag}226'
    th(tag+'Total',f'{expr} < 3^{exp}')
th('orientedTotal','cost156 + 8*refined190 + 16*refined222 + 48*refined226 < 3^3377')
for a in [190,222,226]:
    th('exactDivision'+str(a),f'cost{a} % { (2 if a==226 else 4)*saving(next(r["point"] for r in rows if r["a"]==a),3 if a==190 else 4)[0].denominator } = 0')
for s in theorems:emit('#print axioms '+s)
emit('end Search73\n')
(P/'ProjectedBudget.lean').write_bytes('\n'.join(out).encode())
