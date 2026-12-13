import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A clipped Newton-polygon comparison; no independence of square roots.
One large order paired to one small order would require a different branch
at each of nine disjoint scales. -/

namespace Erdos104C3
open Finset
noncomputable section

abbrev Sign := Bool × Bool × Bool

def threshold (R b : ℝ) (j : ℕ) := (16 * R)^j * (2*b)

theorem threshold_step (R b : ℝ) (j : ℕ) :
    threshold R b (j+1) = 16 * (R*threshold R b j) := by
  unfold threshold
  rw [pow_succ]; ring

theorem threshold_mono {R b : ℝ} (hr : 1 ≤ R) (hb : 0 ≤ b) :
    Monotone (threshold R b) := by
  intro i j le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 16*R) le)
    (by positivity)

variable {R b T : ℝ} {p q : Sign → ℝ} {a : Sign}

theorem witness (hr : 1 ≤ R) (ht : 0 < T) (hq : ∀ i, q i ≤ p i)
    (high : T ≤ p a) (low : q a ≤ T/2)
    (bill : ∑ i, min T (p i / R) ≤ ∑ i, min T (q i)) :
    ∃ i, T / 16 ≤ p i ∧ p i < R*T := by
  by_contra miss
  have r : 0 < R := by linarith
  have small (i : Sign) : min T (p i) < min T (p i/R) + T/16 := by
    by_cases h : T/16 ≤ p i
    · have l : R*T ≤ p i := le_of_not_gt (fun u => miss ⟨i,h,u⟩)
      rw [min_eq_left ((le_div_iff₀ r).mpr (by rwa [mul_comm]))]
      linarith only [ht,min_le_left T (p i)]
    have u : p i < T/16 := lt_of_not_ge h
    have k : p i < p i/R + T/16 := by
      by_cases g : 0 ≤ p i
      · linarith only [u,div_nonneg g r.le]
      · have e : p i ≤ p i/R := (le_div_iff₀ r).mpr (by nlinarith)
        linarith only [e,ht]
    rw [min_eq_right (show p i ≤ T by linarith)]
    rcases min_choice T (p i/R) with z|z <;> rw [z] <;> linarith
  have h : ∑ i, min T (p i) < ∑ i, (min T (p i/R)+T/16) :=
    Finset.sum_lt_sum (fun i _ => (small i).le) ⟨a,mem_univ _,small a⟩
  have k : ∑ i, (min T (q i) + (if i=a then T/2 else 0)) ≤ ∑ i, min T (p i) := by
    apply sum_le_sum
    intro i _
    by_cases e : i=a
    · subst i
      rw [if_pos rfl,min_eq_left high]
      linarith only [low,min_le_right T (q a)]
    rw [if_neg e,add_zero]
    exact min_le_min_left T (hq i)
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at k
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  have size : (Fintype.card Sign : ℝ) = 8 := by
    exact_mod_cast (by decide : Fintype.card Sign = 8)
  rw [size] at h
  linarith only [bill,h,k]

theorem paired (hr : 1 ≤ R) (hb : 0 < b) (hq : ∀ i, q i ≤ p i)
    (high : threshold R b 8 ≤ p a)
    (bill : ∀ t : ℝ, 0 < t → t ≤ threshold R b 8 →
      ∑ i, min t (p i / R) ≤ ∑ i, min t (q i)) :
    b < q a := by
  by_contra! low
  have mono := threshold_mono hr hb.le
  have pos (j : ℕ) : 0 < threshold R b j :=
    lt_of_lt_of_le (show 0 < threshold R b 0 by simpa [threshold]) (mono (Nat.zero_le _))
  have get (j : Fin 9) : ∃ i, threshold R b j / 16 ≤ p i ∧ p i < R * threshold R b j := by
    have small := mono (show j.val ≤ 8 by omega)
    have base : threshold R b 0 ≤ threshold R b j := mono (Nat.zero_le _)
    rw [show threshold R b 0 = 2*b by simp [threshold]] at base
    exact witness hr (pos _) hq (small.trans high) (by linarith only [base,low])
      (bill _ (pos _) small)
  choose f hf using get
  have sep (i j : Fin 9) (h : i < j) : p (f i) < p (f j) := by
    have b := mono (show i.val+1 ≤ j.val from h)
    rw [threshold_step] at b
    linarith only [b,(hf i).2,(hf j).1]
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((sep i j h).ne (congrArg p eq)).elim
    · exact h
    · exact ((sep j i h).ne (congrArg p eq.symm)).elim
  exact (by decide : ¬Fintype.card (Fin 9) ≤ Fintype.card Sign)
    (Fintype.card_le_of_injective f inj)

end
end Erdos104C3
#print axioms Erdos104C3.paired
