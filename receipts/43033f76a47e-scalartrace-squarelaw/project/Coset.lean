import Std
namespace TraceCoset
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Lean.Grind
variable {K : Type} [Field K]

private theorem cancelDiff (b x y : K) (h : x ≠ y) (e : b*(x-y)=0) : b=0 := by
  have inv := Field.mul_inv_cancel (a:=x-y) (by grind)
  grind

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

def Fix (d : Nat) (t : K) := t^(2^d)=t

theorem addFix {d : Nat} {s t : K} (hs : Fix d s) (ht : Fix d t) :
    Fix d (s+t) := by
  unfold Fix at *
  rw [frobenius, hs, ht]

theorem threeRoots (a b c x y w : K) (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w)
    (hx : a+b*x+c*x^2=0) (hy : a+b*y+c*y^2=0) (hw : a+b*w+c*w^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have p : b+c*(x+y)=0 := by
    apply cancelDiff _ _ _ xy
    grind
  have r : b+c*(x+w)=0 := by
    apply cancelDiff _ _ _ xw
    grind
  have : c=0 := by
    apply cancelDiff _ _ _ yw
    grind
  grind

theorem translate (d : Nat) (a b c x : K) (ha : Fix d a) (hb : Fix d b)
    (hc : Fix d c) (h : a+b*x+c*x^2=0) :
    a+b*x^(2^d)+c*(x^(2^d))^2=0 := by
  have e := congrArg (fun t : K => t^(2^d)) h
  change (a+b*x+c*x^2)^(2^d) = (0:K)^(2^d) at e
  unfold Fix at *
  rw [frobenius, frobenius, CommSemiring.mul_pow, CommSemiring.mul_pow,
      ha, hb, hc, ← powers x 2, Nat.mul_comm 2, powers] at e
  have zero : ∀ n : Nat, (0:K)^(2^n)=0 := by
    intro n
    induction n with
    | zero => rw [Nat.pow_zero, Semiring.pow_one]
    | succ n ih =>
      rw [Nat.pow_succ, powers, ih]
      grind
  exact e.trans (zero d)

def Allowed (d : Nat) := d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=10
def Primitive47 (z : K) := ∀ i j : Nat, z^i = z^j ↔ i%47 = j%47

theorem residues (d : Nat) (hd : Allowed d) :
    (2*2^d)%47 ≠ 2 ∧ (2*2^d*2^d)%47 ≠ 2 ∧ (2*2^d*2^d)%47 ≠ (2*2^d)%47 := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem independent (d : Nat) (hd : Allowed d) (z : K) (hz : Primitive47 z)
    (a b c : K) (ha : Fix d a) (hb : Fix d b) (hc : Fix d c)
    (h : a+b*z^2+c*(z^2)^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h' := translate d a b c _ ha hb hc h
  have h'' := translate d a b c _ ha hb hc h'
  obtain ⟨pq,pr,qr⟩ := residues d hd
  refine threeRoots a b c _ _ _ ?_ ?_ ?_ h h' h''
  · intro e
    rw [← powers] at e
    exact pq ((hz _ _).mp e.symm)
  · intro e
    rw [← powers z, ← powers z] at e
    exact pr ((hz _ _).mp e.symm)
  · intro e
    simp only [← powers] at e
    exact qr ((hz _ _).mp e.symm)

theorem recover (d : Nat) (hd : Allowed d) (z : K) (hz : Primitive47 z)
    (A B a₁ b₁ a₂ b₂ : K) (h₀ : Fix d (A+B))
    (ha₁ : Fix d a₁) (hb₁ : Fix d b₁) (ha₂ : Fix d a₂) (hb₂ : Fix d b₂)
    (h₁ : A+z^2*B=a₁+z^2*b₁) (h₂ : A+(z^2)^2*B=a₂+(z^2)^2*b₂) :
    A=a₁ ∧ B=b₁ ∧ A=a₂ ∧ B=b₂ ∧ Fix d A ∧ Fix d B := by
  have poly : (a₁+a₂)+(A+B+a₁+b₁)*z^2+(b₁+b₂)*(z^2)^2=0 := by grind
  obtain ⟨e,f,g⟩ := independent d hd z hz _ _ _ (addFix ha₁ ha₂)
    (addFix (addFix h₀ ha₁) hb₁) (addFix hb₁ hb₂) poly
  have h : z^2 ≠ 1 := by
    intro h
    rw [← Semiring.pow_zero z] at h
    exact (by decide : (2:Nat)%47 ≠ 0%47) ((hz _ _).mp h)
  have : B-b₁=0 := by
    apply cancelDiff _ _ _ h
    grind
  grind

-- Multiply the j-th unnormalised trace equation by z^j.
theorem normalize (x y A B a b : K) (xy : x*y=1)
    (h : y*A+x*B=y*a+x*b) : A+x^2*B=a+x^2*b := by
  grind

theorem cosets (d : Nat) (hd : Allowed d) (z : K) (hz : Primitive47 z)
    (A B a₀ b₀ a₁ b₁ a₂ b₂ : K)
    (ha₀ : Fix d a₀) (hb₀ : Fix d b₀)
    (ha₁ : Fix d a₁) (hb₁ : Fix d b₁) (ha₂ : Fix d a₂) (hb₂ : Fix d b₂)
    (h₀ : A+B=a₀+b₀)
    (h₁ : z^46*A+z*B=z^46*a₁+z*b₁)
    (h₂ : z^45*A+z^2*B=z^45*a₂+z^2*b₂) :
    A=a₁ ∧ B=b₁ ∧ A=a₂ ∧ B=b₂ ∧ Fix d A ∧ Fix d B := by
  have p : z^47=1 := ((hz 47 0).mpr (by decide)).trans (Semiring.pow_zero _)
  have e : z*z^46=1 := by
    have t : z^1*z^46=1 := by
      rw [← Semiring.pow_add]
      exact p
    rw [Semiring.pow_one] at t
    exact t
  have f : z^2*z^45=1 := by
    rw [← Semiring.pow_add]
    exact p
  exact recover d hd z hz A B a₁ b₁ a₂ b₂ (by rw [h₀]; exact addFix ha₀ hb₀)
    ha₁ hb₁ ha₂ hb₂ (normalize _ _ _ _ _ _ e h₁) (normalize _ _ _ _ _ _ f h₂)

#print axioms powers
#print axioms frobenius
#print axioms addFix
#print axioms threeRoots
#print axioms translate
#print axioms normalize
#print axioms cosets
#print axioms residues
#print axioms independent
#print axioms recover
end TraceCoset
