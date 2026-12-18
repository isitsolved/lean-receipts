import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace SepticGeo
variable {R : Type} [Lean.Grind.CommRing R]

def den (k v : R) : R := k*(v+1)+2
def num (k v : R) : R := -den k v-v-1

def A (k v : R) : R := -num k v - 2*v*den k v
def B (k v : R) : R := 2*v*num k v + v^2*den k v
def C (k v : R) : R := -v^2*num k v

theorem expansion (k v s : R) :
  (den k v*s-num k v)*(s-v)^2 =
  den k v*s^3 + A k v*s^2 + B k v*s + C k v := by
  unfold A B C
  grind

/-- D_j(s+t) gives the divided difference of the j-th powers when s*t=1. -/
def D2 (x : R) : R := x
def D3 (x : R) : R := x^2-1
def D4 (x : R) : R := x^3-2*x
def D5 (x : R) : R := x^4-3*x^2+1

theorem differences (s t : R) (h : s*t=1) :
   ((s-t)*D2 (s+t)=s^2-t^2) ∧ ((s-t)*D3 (s+t)=s^3-t^3) ∧
   ((s-t)*D4 (s+t)=s^4-t^4) ∧ ((s-t)*D5 (s+t)=s^5-t^5) := by
  unfold D2 D3 D4 D5
  grind

def q8b (v : R) := A 1 v - 2*den 1 v
def q8c (v : R) := B 1 v + 2*den 1 v - 2*A 1 v
def q10b (v : R) := A 2 v - 2*den 2 v
def q10c (v : R) := B 2 v + den 2 v - 2*A 2 v
def q10d (v : R) := C 2 v - 2*B 2 v - 2*den 2 v + 2*A 2 v

theorem divide8 (v x : R) :
    den 1 v*D4 x + A 1 v*D3 x + B 1 v*D2 x + C 1 v =
    (x+2)*(den 1 v*x^2+q8b v*x+q8c v) := by
  unfold D4 D3 D2 q8b q8c C B A num den
  grind

theorem divide10 (v x : R) :
    den 2 v*D5 x + A 2 v*D4 x + B 2 v*D3 x + C 2 v*D2 x =
    (x+2)*(den 2 v*x^3+q10b v*x^2+q10c v*x+q10d v) := by
  unfold D5 D4 D3 D2 q10b q10c q10d C B A num den
  grind

def disc2 (a b c : R) : R := b^2-4*a*c
def disc3 (a b c d : R) : R :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

theorem repeated (a f g : R) :
    disc2 a (-2*a*f) (a*f^2) = 0 ∧
    disc3 a (-(2*f+g)*a) ((f^2+2*f*g)*a) (-f^2*g*a) = 0 := by
  unfold disc2 disc3
  grind

def poly (v : R) : R := 24*v^5 + 116*v^4 + 274*v^3 + 783*v^2 + 1620*v + 1215

theorem disc8 (v : R) :
   disc2 (den 1 v) (q8b v) (q8c v) = 8*v+28 := by
  unfold disc2 q8b q8c B A num den
  grind

theorem disc10 (v : R) :
   disc3 (den 2 v) (q10b v) (q10c v) (q10d v) = 4*poly v := by
  unfold disc3 q10b q10c q10d C B A num den poly
  grind

theorem ratio (v : R) :
    ((num 2 v-den 2 v)*(v+1))^2 = (5*v+9)^2*(v+1)^2 ∧
    ((num 2 v+den 2 v)*(v-1))^2 = (v-1)^2*(v+1)^2 := by
  unfold num den
  grind

/-- Remainder of the quintic modulo X²+pX+q. -/
def rem0 (p q : R) : R :=
  1215 - 783*q + 274*p*q + 116*(q^2-p^2*q) + 24*(p^3*q-2*p*q^2)
def rem1 (p q : R) : R :=
  1620 - 783*p + 274*(p^2-q) + 116*(2*p*q-p^3) + 24*(p^4-3*p^2*q+q^2)

theorem division (p q x : R) :
  poly x = (x^2+p*x+q)*
   (24*x^3+(116-24*p)*x^2+(274-116*p+24*(p^2-q))*x+
   (783-274*p+116*(p^2-q)+24*(2*p*q-p^3))) + rem1 p q*x + rem0 p q := by
  unfold poly rem1 rem0
  grind

theorem mod11 :
    (∀ i : Fin 11, poly (i.val : Int) % 11 ≠ 0) ∧
    (∀ i j : Fin 11, let p : Int := i.val
                     let q : Int := j.val
                     rem0 p q % 11 ≠ 0 ∨ rem1 p q % 11 ≠ 0) := by
  decide +kernel

theorem doubleRoot (a f g : R) :
   let b := -(2*f+g)*a
   let c := (f^2+2*f*g)*a
   let d := -f^2*g*a
   b^2-3*a*c = a^2*(f-g)^2 ∧ 9*a*d-b*c = 2*f*(b^2-3*a*c) := by
  grind

theorem coordinates8 :
   let v : Rat := -7/2
   let u := num 1 v / den 1 v
   let a := u+1/u
   let b := v+1/v
   let f := -q8b v / (2 * den 1 v)
   u = -6 ∧ a = -37/6 ∧ b = -53/14 ∧ f = -11/2 ∧
   (a-b)*(2-b)-(-2-b)*(f-b) = -75/7 := by
  decide +kernel

#print axioms expansion
#print axioms differences
#print axioms divide8
#print axioms divide10
#print axioms repeated
#print axioms disc8
#print axioms disc10
#print axioms ratio
#print axioms division
#print axioms mod11
#print axioms doubleRoot
#print axioms coordinates8
end SepticGeo
