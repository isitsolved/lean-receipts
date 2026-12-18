import Std
namespace Trace47
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Lean.Grind
variable {K : Type} [Field K]

private theorem cancelDiff (b x y : K) (h : x ≠ y) (e : b*(x-y)=0) : b=0 := by
  have inv := Field.mul_inv_cancel (a:=x-y) (by grind)
  grind

-- Three shifts of a four-term relation isolate the first coefficient.
private theorem four (b c B C x y u v : K)
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v)
    (r : ∀ i : Nat, i<4 → b*x^i+c*y^i=B*u^i+C*v^i) : b=0 := by
  have h : ∀ i : Nat, i<3 →
      b*(x-v)*x^i + c*(y-v)*y^i = B*(u-v)*u^i := by
    intro i hi
    have e := r i (by omega)
    have f := r (i+1) (by omega)
    simp only [Semiring.pow_succ] at f
    grind
  have k : ∀ i : Nat, i<2 →
      b*(x-v)*(x-u)*x^i + c*(y-v)*(y-u)*y^i = 0 := by
    intro i hi
    have e := h i (by omega)
    have f := h (i+1) (by omega)
    simp only [Semiring.pow_succ] at f
    grind
  have e := k 0 (by decide)
  have f := k 1 (by decide)
  simp only [Semiring.pow_zero, Semiring.pow_one, Semiring.mul_one] at e f
  apply cancelDiff _ _ _ xv
  apply cancelDiff _ _ _ xu
  apply cancelDiff _ _ _ xy
  grind

theorem separate (a b c A B C x y u v : K)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (xy : x ≠ y)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (r : ∀ i : Nat, i<5 → a+b*x^i+c*y^i=A+B*u^i+C*v^i) :
    b=0 ∧ c=0 := by
  have h : ∀ i : Nat, i<4 →
      b*(x-1)*x^i + c*(y-1)*y^i = B*(u-1)*u^i + C*(v-1)*v^i := by
    intro i hi
    have e := r i (by omega)
    have f := r (i+1) (by omega)
    simp only [Semiring.pow_succ] at f
    grind
  constructor
  · exact cancelDiff _ _ _ x1 (four _ _ _ _ x y u v xy xu xv h)
  · apply cancelDiff _ _ _ y1
    apply four _ (b*(x-1)) (B*(u-1)) (C*(v-1)) y x u v (Ne.symm xy) yu yv
    intro i hi
    rw [Semiring.add_comm, h i hi]

theorem powers (x : K) (m n : Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

variable [IsCharP K 2]
theorem frobenius (x y : K) (m : Nat) : (x+y)^(2^m) = x^(2^m)+y^(2^m) := by
  induction m with
  | zero => simp only [Nat.pow_zero, Semiring.pow_one]
  | succ m ih =>
    rw [Nat.pow_succ, powers, powers x, powers y, ih]
    grind

theorem fixed (a b c x y : K) (m : Nat)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (xy : x ≠ y)
    (xx : x ≠ x^(2^m)) (yx : y ≠ x^(2^m))
    (xy' : x ≠ y^(2^m)) (yy : y ≠ y^(2^m))
    (h : ∀ i : Nat, i<5 → a+b*x^i+c*y^i=(a+b*x^i+c*y^i)^(2^m)) :
    b=0 ∧ c=0 := by
  apply separate a b c (a^(2^m)) (b^(2^m)) (c^(2^m)) x y _ _ x1 y1 xy xx xy' yx yy
  intro i hi
  have e := h i hi
  rw [frobenius, frobenius, CommSemiring.mul_pow, CommSemiring.mul_pow,
      ← powers x, ← powers y, Nat.mul_comm i, powers x, powers y] at e
  exact e

def Allowed (d : Nat) := d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=10

theorem table : 2^(6*3)%47=25 ∧ 2^(6*4)%47=2 ∧ 2^(6*5)%47=34 ∧
    2^(6*6)%47=14 ∧ 2^(6*10)%47=28 := by decide +kernel

theorem residues (d : Nat) (hd : Allowed d) :
    2^(6*d)%47 ≠ 1 ∧ 2^(6*d)%47 ≠ 46 ∧
    (2 * 2^(6*d))%47 ≠ 2 ∧ (2 * 2^(6*d))%47 ≠ 45 ∧
    (45 * 2^(6*d))%47 ≠ 2 ∧ (45 * 2^(6*d))%47 ≠ 45 := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- The exponent criterion is the exact-order condition on z.
def Primitive47 (z : K) := ∀ i j : Nat, z^i = z^j ↔ i%47 = j%47

theorem central (z a b c : K) (d : Nat) (hd : Allowed d)
    (primitive : Primitive47 z)
    (values : ∀ i : Nat, i<5 →
      a+b*(z^2)^i+c*(z^45)^i=(a+b*(z^2)^i+c*(z^45)^i)^(2^(6*d))) :
    b=0 ∧ c=0 := by
  obtain ⟨_,_,u2,u45,v2,v45⟩ := residues d hd
  refine fixed a b c (z^2) (z^45) (6*d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ values
  · intro h
    rw [← Semiring.pow_zero z] at h
    exact (by decide : (2:Nat)%47 ≠ 0%47) ((primitive _ _).mp h)
  · intro h
    rw [← Semiring.pow_zero z] at h
    exact (by decide : (45:Nat)%47 ≠ 0%47) ((primitive _ _).mp h)
  · intro h
    exact (by decide : (2:Nat)%47 ≠ 45%47) ((primitive _ _).mp h)
  · intro h
    rw [← powers] at h
    exact u2 ((primitive _ _).mp h.symm)
  · intro h
    rw [← powers] at h
    exact u45 ((primitive _ _).mp h.symm)
  · intro h
    rw [← powers] at h
    exact v2 ((primitive _ _).mp h.symm)
  · intro h
    rw [← powers] at h
    exact v45 ((primitive _ _).mp h.symm)

theorem subfield (z a b c : K) (d : Nat) (hd : Allowed d)
    (primitive : Primitive47 z) (inL : K → Prop)
    (frobL : ∀ t : K, inL t → t^(2^(6*d))=t)
    (values : ∀ i : Nat, i<47 → inL (a+b*(z^2)^i+c*(z^45)^i)) :
    b=0 ∧ c=0 := by
  apply central z a b c d hd primitive
  intro i hi
  exact (frobL _ (values i (by omega))).symm

#print axioms table
#print axioms residues
#print axioms central
#print axioms subfield
#print axioms separate
#print axioms powers
#print axioms frobenius
#print axioms fixed
end Trace47
