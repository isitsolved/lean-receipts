import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Bessel antidiagonal comparison from Sections 3 and 4.
    r a m k denotes r_k(m), specified here by its triangular recurrence. -/
namespace Bessel
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def r (a : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1,k => ∑ i ∈ range k, r a m (i+2) / ((a+i)*(a+i+1))

theorem step (a : ℝ) (m k : ℕ) :
    r a (m+1) (k+1) = r a (m+1) k + r a m (k+2) / ((a+k)*(a+k+1)) := by
  rw [r, sum_range_succ]; rfl

theorem r_positive {a : ℝ} (ha : 0 < a) (m k : ℕ) (hk : 0 < k) : 0 < r a m k := by
  induction m generalizing k with
  | zero => simp [r]
  | succ m ih =>
    rw [r]
    apply sum_pos
    · intro i _
      have := ih (i+2) (by omega)
      positivity
    · exact ⟨0,mem_range.mpr hk⟩

theorem r1 {a : ℝ} (ha : 0 < a) (k : ℕ) :
    r a 1 k = k / (a*(a+k)) := by
  induction k with
  | zero => simp [r]
  | succ k ih =>
    rw [step a 0 k, ih, r]
    push_cast
    field_simp
    ring

theorem r2 {a : ℝ} (ha : 0 < a) (k : ℕ) :
    r a 2 k = k * ((a+2)*k+3*a+2) / (2*a^2*(a+1)*(a+k)*(a+k+1)) := by
  induction k with
  | zero => simp [r]
  | succ k ih =>
    rw [step a 1 k, ih, r1 ha]
    push_cast
    field_simp
    ring

def X (a k : ℝ) := (2*a+2*k-1)*(2*a+k-2)*(a+k-1)
def Y (a k : ℝ) := (2*a+2*k-3)*(2*a+k-1)*(a+k)
def lambda (a k m : ℝ) := X a k * (k+2*m+1) / (Y a k * (k+2*m))

theorem lambda_lt_one {a k m : ℝ} (ha : 0 < a) (hk : 2 ≤ k) (hm : a ≤ m) :
    lambda a k m < 1 := by
  have h1 : 0 < 2*a+2*k-3 := by linarith
  have h2 : 0 < 2*a+k-1 := by linarith
  have h3 : 0 < a+k := by linarith
  have h4 : 0 < k+2*m := by linarith
  have hp : 0 < Y a k * (k+2*m) := by unfold Y; positivity
  have gap : 0 < Y a k - X a k := by
    rw [show Y a k - X a k = 2*(a+k-1)^2-a by unfold X Y; ring]
    nlinarith [sq_nonneg (a+k-2)]
  unfold lambda
  rw [div_lt_iff₀ hp, one_mul, ← sub_pos]
  rw [show Y a k * (k+2*m) - X a k * (k+2*m+1) =
      (k-1)*(4*a+3*k-2) + 2*(m-a)*(Y a k-X a k) by unfold X Y; ring]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) gap.le)

/-- Exact reduction for all m ≥ a. The input inequality is the prior
antidiagonal theorem, explicitly separated from the new scaling step. -/
theorem large_m {a : ℝ} (ha : 0 < a) {k m : ℕ} (hk : 2 ≤ k) (hm : a ≤ m)
    (prior : r a (m+1) (k-1) * r a (m-1) (k+1) ≤ (r a m k)^2) :
    lambda a k m * r a (m+1) (k-1) * r a (m-1) (k+1) < (r a m k)^2 := by
  rw [mul_assoc]
  exact lt_of_lt_of_le (mul_lt_of_lt_one_left
    (mul_pos (r_positive ha _ _ (by omega)) (r_positive ha _ _ (by omega)))
    (lambda_lt_one ha (by exact_mod_cast hk) hm)) prior

lemma polynomial_positive {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    (2*a+2*(v+2)-1)*(2*a+(v+2)-2)*((v+2)+3)*((v+2)-1)*
      ((a+2)*((v+2)-1)+3*a+2) <
    2*(a+1)*(2*a+2*(v+2)-3)*(2*a+(v+2)-1)*((v+2)+2)*(v+2)^2 := by
  rw [← sub_pos]
  have p : 0 < 4*a^3*v^3+24*a^3*v^2+44*a^3*v+48*a^3+
      6*a^2*v^4+38*a^2*v^3+70*a^2*v^2+82*a^2*v+56*a^2+
      2*a*v^5+15*a*v^4+38*a*v^3+77*a*v^2+104*a*v+40*a+
      14*v^3+58*v^2+76*v+32 := by positivity
  exact p.trans_eq (by ring)

/-- The full m=1 comparison for all positive real a and integer k≥2,
without a coefficient certificate or an external inequality. -/
theorem first_diagonal {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : 2 ≤ k) :
    lambda a k 1 * r a 2 (k-1) * r a 0 (k+1) < (r a 1 k)^2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < 2*a+2*(k:ℝ)-3 := by linarith
  have h2 : 0 < 2*a+(k:ℝ)-1 := by linarith
  have h3 : 0 < a+((k:ℝ)-1) := by linarith
  have h4 : 0 < a+((k:ℝ)-1)+1 := by linarith
  rw [r2 ha,r1 ha,show r a 0 (k+1) = 1 from rfl, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have p := polynomial_positive ha (sub_nonneg.mpr hk')
  rw [sub_add_cancel] at p
  unfold lambda X Y
  rw [show a+((k:ℝ)-1)+1 = a+k by ring, show a+((k:ℝ)-1)=a+k-1 by ring]
  have h5 : 0 < a+(k:ℝ)-1 := by linarith
  field_simp
  rw [div_lt_iff₀ (show 0 < 2*(a+(k:ℝ))-3 by linarith)]
  linarith only [p]

#print axioms first_diagonal
#print axioms large_m
end
end Bessel
