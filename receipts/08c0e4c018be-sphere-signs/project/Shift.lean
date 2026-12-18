import Std
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
namespace Shift

/-- Each slot determines the target branch and a residue modulo 7. -/
structure Slot where
  pos : Bool
  e : Nat

def slot (k : Nat) (i : Fin 4) : Slot :=
  ⟨decide (i.val < 2), k * (if i.val % 2 = 0 then 1 else 6) *
     (if i.val < 2 then 1 else 4) % 7⟩

def row (x : Slot) (side : Bool) : Nat := if x.pos = side then x.e else 0
def weight (x y : Slot) : Nat := if x.pos = y.pos then x.e else 6*x.e

def total (a b c d e f : Slot) (side : Bool) :=
  row a side + row b side + row c side + row d side + row e side + row f side
def dot (a b c d e f : Slot) :=
  weight a b + weight b c + weight c d + weight d e + weight e f + weight f a

def check (a b c d e f : Slot) : Bool :=
  total a b c d e f true % 7 != total a b c d e f false % 7 ||
  dot a b c d e f % 7 != 0 || dot f e d c b a % 7 != 0 ||
  total a b c d e f true % 7 == 0

theorem signs : ∀ a b c d e f : Fin 4,
    check (slot 1 a) (slot 2 b) (slot 4 c) (slot 1 d) (slot 2 e) (slot 4 f) = true := by
  decide +kernel

theorem divisible (a b c d e f : Fin 4) (m : Nat)
    (hu : total (slot 1 a) (slot 2 b) (slot 4 c) (slot 1 d) (slot 2 e) (slot 4 f) true % 7 = m % 7)
    (hv : total (slot 1 a) (slot 2 b) (slot 4 c) (slot 1 d) (slot 2 e) (slot 4 f) false % 7 = m % 7)
    (plus : dot (slot 1 a) (slot 2 b) (slot 4 c) (slot 1 d) (slot 2 e) (slot 4 f) % 7 = 0)
    (minus : dot (slot 4 f) (slot 2 e) (slot 1 d) (slot 4 c) (slot 2 b) (slot 1 a) % 7 = 0) :
    7 ∣ m := by
  have h := signs a b c d e f
  simp [check, hu, hv, plus, minus] at h
  exact Nat.dvd_of_mod_eq_zero h

theorem primeCase (d : Nat) (odd : d % 2 = 1) (bound : d ≤ 17) (dv : 7 ∣ d) :
    d=7 := by omega

theorem twoCurves (g : Nat) (rh : 2*g=2+504*3/14)
    (top : Nat) (area : 2*top=2+504*51/14) :
    7*g+7*g+(7-1)*(7-1)<top := by omega

#print axioms signs
#print axioms divisible
#print axioms primeCase
#print axioms twoCurves
end Shift
