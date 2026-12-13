import Erdos104Expander
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-! Positive-density role restriction preserves scarcity in the other roles. -/

namespace Erdos104Expander
open Finset
open scoped BigOperators

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def bearing (edges : Finset E) (support : E → Finset V) (W A : Finset V) : Finset E :=
  (internal edges support W).filter (fun e => (support e ∩ A).Nonempty)

omit [DecidableEq E] in
private theorem to_real_sums (edges : Finset E) (support : E → Finset V)
    (W A : Finset V) :
    (∑ v ∈ A, (degree edges support W v : ℝ)) =
      ∑ e ∈ internal edges support W, ((support e ∩ A).card : ℝ) := by
  classical
  have right (e : E) :
      (∑ v ∈ A, if v ∈ support e then (1 : ℝ) else 0) =
        ((support e ∩ A).card : ℝ) := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter, inter_comm]
  have left (v : V) :
      (∑ e ∈ internal edges support W, if v ∈ support e then (1 : ℝ) else 0) =
        degree edges support W v := by
    rw [← sum_filter]
    simp [degree]
  simp only [← left, ← right]
  rw [sum_comm]

omit [DecidableEq E] in
/-- Incidence of a role that occurs at most once in each edge is a disjoint edge count. -/
theorem bearing_lower (edges : Finset E) (support : E → Finset V)
    (W A : Finset V) {low : ℝ} (hl : ∀ v ∈ A, low ≤ degree edges support W v)
    (unique : ∀ e ∈ internal edges support W, (support e ∩ A).card ≤ 1) :
    low * (A.card : ℝ) ≤ (bearing edges support W A).card := by
  classical
  have h₁ : low * (A.card : ℝ) ≤ ∑ v ∈ A, (degree edges support W v : ℝ) := by
    have h := sum_le_sum hl
    simpa [nsmul_eq_mul, mul_comm] using h
  have h₂ : (∑ e ∈ internal edges support W, ((support e ∩ A).card : ℝ)) ≤
      ∑ e ∈ internal edges support W, if (support e ∩ A).Nonempty then (1 : ℝ) else 0 := by
    apply sum_le_sum
    intro e he
    by_cases ht : (support e ∩ A).Nonempty
    · rw [if_pos ht]
      exact_mod_cast unique e he
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  rw [to_real_sums] at h₁
  refine h₁.trans (h₂.trans_eq ?_)
  rw [← sum_filter]
  simp [bearing]

/-- Convert any fixed positive integer power saving into a uniform density loss.
The threshold depends on the constants, not the actual finite sequence. -/
theorem density_bound (p : ℕ) (hp : 0 < p) (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n U : ℕ), n₀ ≤ n →
      (U : ℝ)^p * n ≤ C * ((n : ℝ)^2)^p → (U : ℝ) ≤ ε*(n : ℝ)^2 := by
  have hpow : 0 < ε^p := pow_pos hε _
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 (C / ε^p))
  refine ⟨n₀, fun n U hn hb => ?_⟩
  have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith [le_max_left (1 : ℝ) (C/ε^p)]
  have hc : C < ε^p * (n : ℝ) := by
    have hh : C / ε^p < (n : ℝ) :=
      (lt_of_le_of_lt (le_max_right (1 : ℝ) (C/ε^p)) hn₀).trans_le hnn
    simpa [mul_comm] using (div_lt_iff₀ hpow).mp hh
  by_contra! hu
  have hp' : (ε * (n : ℝ)^2)^p < (U : ℝ)^p :=
    pow_lt_pow_left₀ hu (mul_nonneg hε.le (sq_nonneg _)) hp.ne'
  rw [mul_pow] at hp'
  have ht := mul_lt_mul_of_pos_right hp' hpos
  have hnn' := pow_pos (sq_pos_of_ne_zero hpos.ne') p
  have hh := mul_lt_mul_of_pos_right hc hnn'
  nlinarith [mul_assoc (ε^p) (((n : ℝ)^2)^p) (n : ℝ)]

end Erdos104Expander

#print axioms Erdos104Expander.extract
#print axioms Erdos104Expander.bearing_lower
#print axioms Erdos104Expander.density_bound
