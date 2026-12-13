import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped BigOperators RealInnerProductSpace

namespace Erdos104Valuation
variable {ι Λ α : Type*} [Fintype Λ] [Fintype α] [DecidableEq α]

noncomputable def feature (w : Λ → ℝ) (A B : Λ → ι → α) (i : ι) :
    EuclideanSpace ℝ (Λ × (α ⊕ α)) :=
  WithLp.toLp 2 (fun v => match v.2 with
    | .inl a => if a = A v.1 i then Real.sqrt (w v.1) else 0
    | .inr b => if b = B v.1 i then Real.sqrt (w v.1) else 0)

theorem inner_feature (w : Λ → ℝ) (hw : ∀ t, 0 ≤ w t) (A B : Λ → ι → α) (i j : ι) :
    ⟪feature w A B i,feature w A B j⟫ =
      ∑ t, w t*((if A t i = A t j then 1 else 0) + (if B t i = B t j then 1 else 0)) := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  have h (C : Λ → ι → α) : (∑ a,
      (if a = C t i then Real.sqrt (w t) else 0) *
      (if a = C t j then Real.sqrt (w t) else 0)) =
      w t * (if C t i = C t j then 1 else 0) := by
    rw [Finset.sum_eq_single (C t i)]
    · by_cases h : C t i = C t j
      · simp [h, ← sq, Real.sq_sqrt (hw t)]
      · simp [h]
    · intro a _ ha
      simp [ha]
    · simp
  change (∑ a, ⟪(if a = A t i then Real.sqrt (w t) else 0 : ℝ),
     (if a = A t j then Real.sqrt (w t) else 0 : ℝ)⟫) +
    (∑ a, ⟪(if a = B t i then Real.sqrt (w t) else 0 : ℝ),
     (if a = B t j then Real.sqrt (w t) else 0 : ℝ)⟫) = _
  have hm (x y : ℝ) : ⟪x,y⟫ = x*y := by change y*x = x*y; ring
  simp only [hm]
  -- The two coordinate axes each contribute exactly one matching label.
  rw [h A,h B]
  ring

theorem norm_feature (w : Λ → ℝ) (hw : ∀ t, 0 ≤ w t) (A B : Λ → ι → α) (i : ι) :
    ‖feature w A B i‖^2 = 2 * ∑ t, w t := by
  rw [← real_inner_self_eq_norm_sq, inner_feature w hw A B i i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp
  ring

#print axioms inner_feature
#print axioms norm_feature
end Erdos104Valuation

namespace Erdos104Valuation
open Finset
variable {ι Λ α : Type*} [Fintype Λ] [Fintype α] [DecidableEq α]

noncomputable def matchScore (A B : Λ → ι → α) (t : Λ) (i j : ι) : ℝ :=
  (if A t i = A t j then 1 else 0) + (if B t i = B t j then 1 else 0) - 1

noncomputable def height (wU wR : Λ → ℝ) (I : Λ → ι → ℝ) (i : ι) : ℝ :=
  (∑ t, wU t) + 2 * ∑ t, wR t * I t i

theorem actual_defect (wU wR : Λ → ℝ) (hw : ∀ t, 0 ≤ wU t)
    (A B : Λ → ι → α) (I : Λ → ι → ℝ) (i j : ι)
    (hzero : (∑ t, wU t * matchScore A B t i j) +
      (∑ t, wR t * matchScore A B t i j) = 0) :
    (height wU wR I i + height wU wR I j)/2 -
        ⟪feature wU A B i, feature wU A B j⟫ =
      ∑ t, wR t * (matchScore A B t i j + I t i + I t j) := by
  have hgram := inner_feature wU hw A B i j
  have h₁ : (∑ t, wU t * matchScore A B t i j) =
      ⟪feature wU A B i, feature wU A B j⟫ - ∑ t, wU t := by
    rw [hgram, ← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => by unfold matchScore; ring)
  rw [h₁] at hzero
  simp only [height, mul_add, sum_add_distrib]
  linarith only [hzero]

theorem height_nonnegative (wU wR : Λ → ℝ) (I : Λ → ι → ℝ) (i : ι)
    (hU : ∀ t, 0 ≤ wU t) (hR : ∀ t, 0 ≤ wR t) (hI : ∀ t, 0 ≤ I t i) :
    0 ≤ height wU wR I i := by
  exact add_nonneg (sum_nonneg (fun t _ => hU t))
    (mul_nonneg (by norm_num) (sum_nonneg (fun t _ => mul_nonneg (hR t) (hI t))))

#print axioms actual_defect
#print axioms height_nonnegative
end Erdos104Valuation
