import Design
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace Density72
def add : List Int → List Int → List Int
  | [], t => t
  | t, [] => t
  | a::r, b::s => (a+b)::add r s
def scale (c : Int) (p : List Int) := p.map (fun x => c*x)
def linear (c : Int) (p : List Int) := add (scale c p) (0::p)
def squares (roots : List Int) (p : List Int) :=
  roots.foldl (fun w c => linear (-c) (linear (-c) w)) p
def p := scale (-1) (linear (-30) (squares xs u))
def q := squares ys z
def shift (c : Int) (a : List Int) :=
  a.foldr (fun b t => match t with
    | [] => [b]
    | _ => add [b] (linear c t)) []
def pos (a : List Int) := a.all (fun x => decide (0 ≤ x))
def reverseAt (a : List Int) (r : Int) := ((List.range a.length).zip a).map
  (fun t => r^t.1 * t.2)
theorem signs : u.length = 33 ∧ z.length = 34 ∧ xs.length = 16 ∧ ys.length = 16 ∧
    pos (shift 30 u) = true ∧ pos (shift 16 z) = true ∧
    pos (shift 1 (reverseAt z 16).reverse) = true := by decide +kernel

/-- Multiply j! L_j^35 by the coefficient of degree j.
Contributions to the transformed polynomial in descending degree order. -/
def down (j : Nat) (c : Int) : Nat → Int → List Int
  | 0, w => [c*w]
  | i+1, w => (if (i+1)%2=0 then c*w else -(c*w)) ::
      down j c i (w * (i+1 : Nat) * (36+i : Nat) / (j-i : Nat))
def fourier (a : List Int) :=
  ((List.range a.length).zip a).foldl
    (fun s t => add s (down t.1 t.2 t.1 1).reverse) []
theorem transform : p.length = 66 ∧ q.length = 66 ∧ fourier p = q := by decide +kernel
def p0 := p.headD 0
def q0 := q.headD 0
theorem ratio : 0 < p0 ∧ 0 < q0 ∧
    (30*106*1000)^36*p0 < (333*9541)^36*q0 := by decide +kernel
theorem radius :
    9541^72*73*2^304*157^32 < (1789*1000:Nat)^72 := by decide +kernel
#print axioms signs
#print axioms transform
#print axioms ratio
#print axioms radius
end Density72
