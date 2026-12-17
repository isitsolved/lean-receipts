"""Write exact rational certificates for the two coefficient envelopes."""
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
import CRT
from Envelope import sqrt_floor,attenuation,powers
if not __debug__:raise SystemExit('enable assertions')
def witness(j):
    v=[]
    for i in range(64):
        z=2*i*i if i<32 else i*64
        a=sqrt_floor(Q(2*j*(73-j)*(z*1000)**2,73*4096**2))
        h=sum((factorial(18)//factorial(k))*1000**(18-k)*a**k for k in range(19))
        q=Q((1000+a)*1000**19*factorial(18),h)
        r=sqrt_floor(q)
        r+=int(r*r<q)
        assert r<=1000
        v.append((a,r))
    assert Q(sum(r for a,r in v),64000)==attenuation(j)
    return '['+','.join(f'({a},{r})'for a,r in v)+']'
head="""import Std
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192
namespace TritCost
def poly (a : Nat) : Nat := """
p='1'
for k in reversed(range(18)):
    p=f'{(factorial(18)//factorial(k))*1000**(18-k)} + a*({p})'
head+=p+'\n'
head+=r"""
def sample (j i a r : Nat) : Bool :=
  let z := if i < 32 then 2*i*i else i*64
  decide (a^2*73*4096^2 ≤ 2*j*(73-j)*(z*1000)^2 ∧
          (1000+a)*1000^19*6402373705728000 ≤ r^2*poly a)
def grid (j : Nat) (w : List (Nat × Nat)) :=
  w.length == 64 && w.zipIdx.all fun t => sample j t.2 t.1.1 t.1.2

def enough (j B v k A : Nat) : Prop :=
  4*A^2*B^j*73^(73-j) < (64000*157*2^v*3^k)^2*j^j*(73-j)^(73-j)
instance (j B v k A : Nat) : Decidable (enough j B v k A) := by
  unfold enough
  infer_instance
abbrev Data := Nat × Nat × Nat × Nat × List (Nat × Nat)
def checkRow (i : Nat) (x : Data) :=
  let (v,k,u,l,w) := x
  let j := i+2
  let A := (w.map Prod.snd).sum
  grid j w && decide (0 < k ∧ k ≤ 92 ∧ 0 < l ∧ l ≤ 114 ∧
    enough j 1315 v k A ∧ enough j 2630 u l A)

"""
rows=[]
for j in range(2,74):
    (_,v,k),(_,u,l)=[CRT.coeff(('F',s,j)) for s in (0,1)]
    head+=f'def row{j} : Data := ({v},{k},{u},{l},{witness(j)})\n'
    rows.append(f'row{j}')
head+='def data : List Data := ['
tail=r"""
]
def representatives : List (Nat × Nat) :=
  [(0,2),(0,3),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7)]
def sq (u : Nat) :=
  (u%2) ^^^ (((u/2)%2)*4) ^^^ (((u/4)%2)*6)
def orbit (p : Nat × Nat) :=
  let (u,d) := p
  let a : List (Nat × Nat) := [(u,d),(sq u,sq d),(sq (sq u),sq (sq d))]
  a ++ a.map (fun (x : Nat × Nat) => (x.1 ^^^ 1,x.2))
theorem localTypes : (representatives.flatMap orbit).Perm
    ((List.range 8).flatMap fun u => (List.range 6).map fun i => (u,i+2)) := by decide +kernel
theorem period : ((List.range 42).map fun i => 157^i % 43).Perm
    ((List.range 42).map fun i => i+1) := by decide +kernel
theorem overhead : 3^185 < 8*157^40 ∧ 8*157^40 < (3:Nat)^186 := by decide +kernel
theorem intervals : data.length = 72 ∧
    (data.zipIdx.all fun p => checkRow p.2 p.1) = true := by decide +kernel
theorem totals :
    (data.map fun t => t.2.1).sum + 186 = 4558 ∧
    (data.map fun t => t.2.2.2.1).sum = 5255 ∧
    1365 + 186 = 1551 := by decide +kernel
#print axioms localTypes
#print axioms period
#print axioms overhead
#print axioms intervals
#print axioms totals
end TritCost
"""
s=(head+',\n'.join(rows)+tail).encode()
path=Path('TritCost.lean')
if '--write' in __import__('sys').argv:path.write_bytes(s)
elif path.exists():assert path.read_bytes()==s
else:path.write_bytes(s)
print('TritCost.lean validated',len(s))
