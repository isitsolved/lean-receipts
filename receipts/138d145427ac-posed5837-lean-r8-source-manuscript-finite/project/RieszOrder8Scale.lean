import RieszOrder8Support
import Mathlib.GroupTheory.Index

/-! §7 to §8. A quantitative version of the last scale comparison.
M>0, 1≤log M, cM≤log |G|, and index≤CM suffice once 8C≤c²M. -/
noncomputable section
namespace Trinomial.LabelSupport
open Real
variable {M c C : ℝ}

lemma lower_constant_pos (hc₀ : 0 < c) : 0 < min 1 (c/(384*exp 1)) := by
  exact lt_min zero_lt_one (by positivity)

lemma log_index_small {r : ℝ} (hM : 0 < M) (hc₀ : 0 < c)
    (hr : 0 < r) (hi : r ≤ C*M) (hsize : 8*C ≤ c^2*M) :
    log r ≤ c*M/2 := by
  apply (log_le_iff_le_exp hr).mpr
  have ht := Real.pow_div_factorial_le_exp (c*M/2) (by positivity) 2
  apply hi.trans
  apply le_trans _ ht
  norm_num [Nat.factorial]
  linarith [mul_le_mul_of_nonneg_right hsize hM.le]

lemma compare_Q {q D : ℝ} (hM : 0 < M) (hlog : 1 ≤ log M)
    (hq : 1 ≤ q) (hL : c*M/2 ≤ D)
    (hD : D ≤ 48 * exp 1 * q * log (2*q)^2) :
    min 1 (c/(384*exp 1)) * M / (log M)^2 ≤ q := by
  have ht : 0 < log M := by linarith
  rw [div_le_iff₀ (by positivity : 0 < (log M)^2)]
  rcases le_total q M with h|h
  · have h2 : 2 ≤ M := by linarith [log_le_sub_one_of_pos hM]
    have ha : log (2*q) ≤ 2 * log M := by
      have h' := log_le_log (by linarith : 0 < 2*q)
        (show 2*q ≤ M^2 by nlinarith)
      simpa only [log_pow,Nat.cast_ofNat] using h'
    have hb := (hL.trans hD).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 2*q)) ha 2)
        (by have : 0 < q := by linarith
            positivity))
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le) ?_
    rw [one_mul]
    exact h.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog))

variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G] [IsAddCyclic G]
  {g : I → G} {x : I → ℂ} {Q : ℕ} {m : I → ℕ}

/-- The section 7 lower bound, with the index of the difference subgroup
as support period. The right side is cast into ℝ to plug into §8. -/
theorem support_Q_lower (hg : Function.Injective g)
    (hf : flat g (autocorr x) ((Q^2:ℕ):ℂ)) (hx : ∀ i, ‖x i‖^2 = (m i:ℝ))
    (hm : ∀ i, 0 < m i) (hc : Nat.Coprime (Q^2) (Fintype.card G))
    (hM : 0 < M) (hlog : 1 ≤ log M) (hc₀ : 0 < c)
    (hL : c*M ≤ log (Fintype.card G : ℝ))
    (hi : ((differences g).index:ℝ) ≤ C*M) (hsize : 8*C ≤ c^2*M) :
    min 1 (c/(384*exp 1)) * M / (log M)^2 ≤ (Q:ℝ) := by
  have hf' : flat g (autocorr x) (((Q:ℝ)^2 : ℝ):ℂ) := by simpa using hf
  have hw := weight_one hg hf' (unit_of_mass hx hm)
  have hQ : 1 ≤ (Q:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) Q]
  apply compare_Q hM hlog hQ _ (support_log_square hg hf hx hm hc)
  have hcard : (differences g).index * Nat.card (differences g) = Fintype.card G := by
    rw [AddSubgroup.index_mul_card,Nat.card_eq_fintype_card]
  have hpos : 0 < (differences g).index * Nat.card (differences g) := by
    rw [hcard]; exact Fintype.card_pos
  have hr : 0 < (differences g).index := Nat.pos_of_mul_pos_right hpos
  have hd : 0 < Nat.card (differences g) := Nat.card_pos
  have hi' := log_index_small hM hc₀ (by exact_mod_cast hr) hi hsize
  rw [← hcard,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hL
  linarith

#print axioms support_Q_lower
end Trinomial.LabelSupport
