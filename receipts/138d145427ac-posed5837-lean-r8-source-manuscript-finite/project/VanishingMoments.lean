import InfiniteCommutator

/-! §9, Lemma 1. Geometric truncation with near and far estimates.
The far estimate absorbs quadratic growth into two of the four spare
decay powers. -/
noncomputable section
namespace Trinomial.VanishingMoments
open Finset
variable {m : ℕ} {n j A B K E R : ℝ}

def truncation (m : ℕ) (A B n j : ℝ) := A + B/n * ∑ i ∈ range m, (-j/n)^i

def cost (m : ℕ) (A B K : ℝ) := 9*K + |A| + |B| *(m+1)

lemma geometric_identity (m : ℕ) (A B : ℝ) (hn : 0 < n) (hj : 0 < n+j) :
    A + B/(n+j) - truncation m A B n j = B/(n+j)*(-j/n)^m := by
  have h := mul_neg_geom_sum (-j/n) m
  have hz : (n+j)/n = 1- -j/n := by field_simp; ring
  rw [← hz] at h
  unfold truncation
  rw [div_mul_eq_mul_div] at h
  field_simp at h ⊢
  linarith [congrArg (fun z : ℝ => B*z) h]

lemma near_estimate (m : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ n+j)
    (he : |R-(A+B/(n+j))| ≤ E) :
    |R-truncation m A B n j| ≤ E+|B| *(2*(1+|j|)/n)^m := by
  have hp : 0 < n := by linarith
  have hp' : 0 < n+j := by linarith
  refine (abs_sub_le R (A+B/(n+j)) _).trans (add_le_add he ?_)
  rw [geometric_identity m A B hp hp',abs_mul,abs_div,abs_pow,abs_div,
    abs_neg,abs_of_pos hp,abs_of_pos hp']
  exact mul_le_mul (div_le_self (abs_nonneg _) hj)
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg j]) hp.le) _)
    (by positivity) (abs_nonneg _)

lemma far_truncation (m : ℕ) (A B : ℝ) (hn : 1 ≤ n) (hj : n ≤ 2*|j|) :
    |truncation m A B n j| ≤ (|A|+|B| *m)*(2*(1+|j|)/n)^m := by
  have hp : 0 < n := by linarith
  let r := 2*(1+|j|)/n
  have hr : 1 ≤ r := (one_le_div hp).mpr (by linarith)
  have hs : |∑ i ∈ range m, (-j/n)^i| ≤ (m:ℝ)*r^m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h (i : ℕ) (hi : i ∈ range m) : |(-j/n)^i| ≤ r^m := by
      rw [abs_pow,abs_div,abs_neg,abs_of_pos hp]
      exact (pow_le_pow_left₀ (by positivity)
        (show |j|/n ≤ r from div_le_div_of_nonneg_right (by linarith [abs_nonneg j]) hp.le) i).trans
        (pow_le_pow_right₀ hr (mem_range.mp hi).le)
    simpa using sum_le_sum (s:=range m) h
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos hp,add_mul,mul_assoc]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr))
    (mul_le_mul (div_le_self (abs_nonneg _) hn) hs (abs_nonneg _) (abs_nonneg _))

theorem pointwise (m : ℕ) (hn : 2 ≤ n) (hK : 0 ≤ K) (he : 0 ≤ E)
    (h20 : 2*|j| ≤ n → |R-(A+B/(n+j))| ≤ E)
    (h15 : |R| ≤ K*(1+|n+j|)^2) :
    |R-truncation m A B n j| ≤ E + cost m A B K*(2/n)^m*(1+|j|)^(m+2) := by
  have hn' : 1 ≤ n := by linarith
  have hp : 0 < n := by linarith
  let r := 2*(1+|j|)/n
  have hr : 0 ≤ r := by unfold r; positivity
  have hx : 1 ≤ (1+|j|)^2 := one_le_pow₀ (by linarith [abs_nonneg j])
  have hid : cost m A B K*(2/n)^m*(1+|j|)^(m+2) = cost m A B K*(1+|j|)^2*r^m := by
    unfold r
    rw [pow_add,show 2*(1+|j|)/n = 2/n*(1+|j|) by ring,mul_pow]
    ring
  rw [hid]
  by_cases h : 2*|j| ≤ n
  · have hj : 1 ≤ n+j := by linarith [neg_le_abs j]
    refine (near_estimate m hn' hj (h20 h)).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr m)
    have hB : |B| ≤ cost m A B K := by
      unfold cost
      nlinarith [abs_nonneg A,mul_nonneg (abs_nonneg B) (Nat.cast_nonneg (α:=ℝ) m)]
    exact hB.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hB) hx)
  · have hr1 : 1 ≤ r := (one_le_div hp).mpr (by linarith)
    have hx' : 1+|n+j| ≤ 3*(1+|j|) := by
      have hu := abs_add_le n j
      rw [abs_of_pos hp] at hu
      linarith
    have hR : |R| ≤ 9*K*(1+|j|)^2*r^m := by
      refine h15.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1)))
      have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' 2) hK
      linarith
    have ht := far_truncation m A B hn' (le_of_not_ge h)
    have ht' : |truncation m A B n j| ≤ (|A|+|B| *m)*(1+|j|)^2*r^m :=
      ht.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hx)
        (pow_nonneg hr _))
    refine (abs_sub _ _).trans ((add_le_add hR ht').trans ?_)
    unfold cost
    linarith [mul_nonneg (mul_nonneg (abs_nonneg B) (sq_nonneg (1+|j|))) (pow_nonneg hr m)]

#print axioms pointwise
end Trinomial.VanishingMoments
