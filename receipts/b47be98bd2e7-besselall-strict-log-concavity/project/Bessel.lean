import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The triangular array for the normalized Bessel series.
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

end
end Bessel
