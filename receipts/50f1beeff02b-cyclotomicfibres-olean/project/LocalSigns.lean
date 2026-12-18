import Std
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192
namespace Septic.LocalSigns

abbrev R := Fin 7
-- A label i denotes σ_{i⁻¹} x, hence leading coefficient i^{−s}.
def a (s : Nat) (i : R) : R := (i^5)^s
def V (s : Nat) (i : R) : R := (a s i - a s 1) * (a s i - a s 3)
def ratio (x y q : R) : Prop := x = q*q*y
instance (x y q : R) : Decidable (ratio x y q) := by unfold ratio; infer_instance

-- At s = 1 or 5 neither the degree-six nor the degree-eight test passes.
theorem distinct : ∀ s ∈ [1,5], V s 6 ≠ 0 ∧ V s 4 ≠ 0 ∧ V s 2 ≠ 0 ∧
    ∀ q : R, ¬ratio (V s 4) (V s 6) q ∧ ¬ratio (V s 2) (V s 6) q :=
  by decide +kernel

-- At s = 2 or 4 exactly one factor in V(b₁) collides.
theorem paired : ∀ s ∈ [2,4], a s 6 = a s 1 ∧ a s 6 ≠ a s 3 ∧ V s 5 ≠ 0 :=
  by decide +kernel

def prod (x : R) : Nat → R
  | 0 => 1
  | n+1 => prod x n * x

theorem odd_difference (v : Nat) (h : prod (-1) v = -1) : v % 2 = 1 := by
  have val : prod (-1) v = (if v % 2 = 0 then 1 else -1) := by
    clear h
    induction v with
    | zero => rfl
    | succ n ih =>
      rw [prod,ih]
      split <;> split <;> first | decide | omega
  rw [val] at h
  split at h
  · exact False.elim ((by decide : (1 : R) ≠ -1) h)
  · omega

theorem parity (s v : Nat) (hs : s ∈ [2,4]) (hv : v % 2 = 1) :
    (v+s)%2 ≠ (s+s)%2 := by
  simp at hs
  omega

-- At s = 3, σ₂ takes (b₁,a₃) to (a₃,b₂).
theorem triples : a 3 6 = a 3 5 ∧ a 3 5 = a 3 3 ∧ a 3 6 ≠ a 3 1 ∧
    (2: R)*3 = 6 ∧ (2 : R)*5 = 3 := by decide +kernel

theorem nonsquare (k : Nat) (q : R) : q*q ≠ -(prod 2 k) := by
  have val : prod 2 k ∈ [1,2,4] := by
    induction k with
    | zero => decide
    | succ n ih =>
      rw [prod]
      exact (by decide : ∀ x : R, x ∈ [1,2,4] → x*2 ∈ [1,2,4]) _ ih
  exact (by decide : ∀ r ∈ [(1:R),2,4], ∀ z : R, z*z ≠ -r) _ val q

-- d = 10. The residual linear form is pT+q, possibly constant.
def value (s : Nat) (p q i : R) : R :=
  (p*a s i + q)^5 * (a s i - a s 1) * (a s i - a s 2)^2 * (a s i)^2 * i^4

theorem four_poles : ∀ s ∈ [1,5], ∀ p q : R, (p,q) ≠ (0,0) →
    ¬ (value s p q 3 = value s p q 6 ∧ value s p q 6 = value s p q 5 ∧
       value s p q 5 = value s p q 4) := by decide +kernel

#print axioms distinct
#print axioms paired
#print axioms odd_difference
#print axioms parity
#print axioms triples
#print axioms nonsquare
#print axioms four_poles
end Septic.LocalSigns
