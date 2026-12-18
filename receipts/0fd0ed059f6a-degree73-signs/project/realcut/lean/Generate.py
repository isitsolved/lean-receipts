"""Emit Radial99.lean from the signed hexadecimal coefficient certificate."""
from pathlib import Path
import json
import sys

if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
proof=Path(sys.argv[1])if len(sys.argv)>1 else base.parent/'Proof.json'
data=json.loads(proof.read_bytes())


def height(a):
    target=9493**72*2**a*157**32
    l,r=0,2000000
    while l+1<r:
        m=(l+r)//2
        if 73*m**72>=target:r=m
        else:l=m
    assert 73*(r-1)**72<target<=73*r**72
    return r


def coeffs(name,entries):
    vals=[str(v)if isinstance(v,int)else hex(int(v,16))for v in entries]
    return 'def '+name+' : List Int := [\n  '+',\n  '.join(vals)+']\n'


header="""import Std
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 16384

namespace Radial99
"""
body="""
def add : List Int → List Int → List Int
  | [], t => t
  | t, [] => t
  | a::r, b::s => (a+b)::add r s
def scale (c : Int) (p : List Int) := p.map (fun x => c*x)
def linear (c : Int) (p : List Int) := add (scale c p) (0::p)
def squares (roots : List Int) (p : List Int) :=
  roots.foldl (fun w c => linear (-c) (linear (-c) w)) p
def p := scale (-1) (linear (-240) (squares xs u))
def q := squares ys z
def shift (c : Int) (a : List Int) :=
  a.foldr (fun b t => match t with
    | [] => [b]
    | _ => add [b] (linear c t)) []
def pos (a : List Int) := a.all (fun x => decide (0 ≤ x))
def reverseAt (a : List Int) (r : Int) := ((List.range a.length).zip a).map
  (fun t => r^t.1 * t.2)

theorem signs : u.length = 51 ∧ z.length = 50 ∧ xs.length = 24 ∧ ys.length = 25 ∧
    pos (shift 240 u) = true ∧ pos (shift 256 z) = true ∧
    pos (shift 1 (reverseAt z 256).reverse) = true := by decide +kernel

/-- Descending terms of c times the transform of w^j, w = 8*pi*||x||^2.
The absolute coefficient ratio at the step (i+1) to i is
8*(i+1)*(36+i)/(j-i). -/
def down (j : Nat) (c : Int) : Nat → Int → List Int
  | 0, w => [c*w]
  | i+1, w => (if (i+1)%2=0 then c*w else -(c*w)) ::
      down j c i (8 * w * (i+1 : Nat) * (36+i : Nat) / (j-i : Nat))
def fourier (a : List Int) :=
  ((List.range a.length).zip a).foldl
    (fun s t => add s (down t.1 t.2 t.1 1).reverse) []
theorem transform : p.length = 100 ∧ q.length = 100 ∧ fourier p = q := by decide +kernel

def p0 := p.headD 0
def q0 := q.headD 0
theorem ratio : 0 < p0 ∧ 0 < q0 ∧
    (30*106*1000)^36*p0 < (333*9493)^36*q0 := by decide +kernel

theorem halfRadius :
    9493^72*73*2^272*157^32 < (1308*1000:Nat)^72 := by decide +kernel
theorem rawRadius :
    9493^72*73*2^232*157^32 < (890*1000:Nat)^72 := by decide +kernel

/-- The projected lattice has squared covolume 2^a * 157^32 / 73.
The least sufficient upper rounding, in thousandths, is b. -/
def rounding (a b : Nat) : Prop :=
  73*(b-1)^72 < 9493^72*2^a*157^32 ∧ 9493^72*2^a*157^32 ≤ 73*b^72
"""
exponents=[156,190,222,226]
rows=''
for a in exponents:
    b=height(a)
    rows+=f'theorem projected{a} : rounding {a} {b} := by unfold rounding; decide +kernel\n'
    print(a,b)
proofs=['signs','transform','ratio','halfRadius','rawRadius']+['projected'+str(a)for a in exponents]
src=header+''.join(coeffs(n,data[k])for n,k in [('xs','X'),('ys','Y'),('u','u'),('z','z')])
src+=body+rows+'\n'+''.join('#print axioms '+n+'\n'for n in proofs)+'end Radial99\n'
(base/'Radial99.lean').write_bytes(src.encode('utf8'))
