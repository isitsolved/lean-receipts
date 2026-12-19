import N18.Triple.Positive
import N18.Coupled.Cells

/-! # From the continuous densities to any finite list of probes -/
namespace N18.Triple
open Radial Coupled MeasureTheory
open scoped Classical
noncomputable section

variable (d : Finset Direction)

def contents (k : Pattern d) (f : ℝ → ℝ → R3) : R3 :=
  fun i => weight d k (lift (fun L Z => f L Z i)) / 2

def firstDraw (j : (toProbes d).Label) : R3 :=
  if j.2 = answer d j.1 pole then contents d j.1 Q else 0

def secondDraw (c : ℝ) (j : (toProbes d).Label) : R3 :=
  if j.2 = answer d j.1 pole then contents d j.1 (N c) else contents d j.1 (S c)

theorem firstDraw_pos (j : (toProbes d).Label) (i : Idx) : 0 ≤ firstDraw d j i := by
  unfold firstDraw
  split
  · exact div_nonneg (weight_nonneg d _ (fun x => Q_pos x i)) (by norm_num)
  · exact le_rfl

theorem secondDraw_pos {c : ℝ} (hc : 0.18 ≤ c) (hu : c ≤ 0.2)
    (j : (toProbes d).Label) (i : Idx) : 0 ≤ secondDraw d c j i := by
  unfold secondDraw
  split
  · exact div_nonneg (weight_nonneg d _ (fun x => N_pos hc x i)) (by norm_num)
  · exact div_nonneg (weight_nonneg d _ (fun x => S_pos hu x i)) (by norm_num)

theorem firstDraw_sum : ∑ j, firstDraw d j = W := by
  funext i
  have he (j) : firstDraw d j i = top d (fun L Z => Q L Z i) j := by
    unfold firstDraw top
    split <;> rfl
  simp only [Finset.sum_apply,he]
  exact top_sum d (first_mean i)

theorem secondDraw_sum (c : ℝ) : ∑ j, secondDraw d c j = 1 := by
  funext i
  have he (j) : secondDraw d c j i =
      top d (fun L Z => N c L Z i) j + bot d (fun L Z => S c L Z i) j := by
    unfold secondDraw top bot
    split <;> simp only [add_zero,zero_add] <;> rfl
  simp only [Finset.sum_apply,he,Finset.sum_add_distrib,Pi.one_apply]
  rw [top_sum d (north_mean c i),bot_sum d (south_mean c i)]
  linarith only [second_mean i]

theorem contents_dot {f : ℝ → ℝ → R3} {m : R3}
    (h : ∀ i, Mean (fun L Z => f L Z i) (m i)) (k : Pattern d) (v : R3) :
    v ⬝ᵥ contents d k f = weight d k (lift (fun L Z => v ⬝ᵥ f L Z)) / 2 := by
  let F (i : Idx) := lift (fun L Z => f L Z i)
  have hi (i) : Integrable (fun x => v i * F i x) := (h i).int.const_mul _
  have e : lift (fun L Z => v ⬝ᵥ f L Z) = fun x =>
      v 0*F 0 x + (v 1*F 1 x + v 2*F 2 x) := by
    funext x
    simp [dotProduct,Fin.sum_univ_succ,lift,F]
  rw [e]
  erw [weight_add d k (hi 0) ((hi 1).add (hi 2)),weight_add d k (hi 1) (hi 2),
    weight_mul,weight_mul,weight_mul]
  simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,contents,F]
  change v 0 * (weight d k (F 0) / 2) +
      (v 1 * (weight d k (F 1) / 2) + v 2 * (weight d k (F 2) / 2)) = _
  ring

#print axioms contents_dot
end
end N18.Triple

