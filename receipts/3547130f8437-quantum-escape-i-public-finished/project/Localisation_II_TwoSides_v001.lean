import Localisation_II_OneCut_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit


/-! Restriction to each side of the origin on L² of the real line. -/

abbrev Line := Lp ℂ 2 (volume : Measure ℝ)

def insertR : Space →L[ℂ] Line := (put volume (measurableSet_Ici (a := (0:ℝ)))).toContinuousLinearMap
def pos : Line →L[ℂ] Space := ContinuousLinearMap.adjoint insertR
def mirror : Line →ₗᵢ[ℂ] Line := Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg _)
def neg : Line →L[ℂ] Space := pos.comp mirror.toContinuousLinearMap

theorem insertR_ae (v : Space) : ∀ᵐ x ∂volume, insertR v x = (Ici 0).indicator v x :=
  put_ae measurableSet_Ici v

theorem mirror_ae (z : Line) : ∀ᵐ x ∂volume, mirror z x = z (-x) :=
  Lp.coeFn_compMeasurePreserving z (Measure.measurePreserving_neg _)

theorem neg_ae_pull {p : ℝ → Prop} (h : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂volume, p (-x) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

theorem mirror_twice (z : Line) : mirror (mirror z) = z := by
  apply Lp.ext
  filter_upwards [mirror_ae (mirror z),neg_ae_pull (mirror_ae z)] with x h1 h2
  rw [h1,h2,neg_neg]

theorem mirror_self : ContinuousLinearMap.adjoint mirror.toContinuousLinearMap =
    mirror.toContinuousLinearMap := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (congrArg (fun w : Line => ⟪w,mirror y⟫_ℂ) (mirror_twice x).symm).trans
    (mirror.inner_map_map (mirror x) y)

theorem pos_ae (z : Line) : ∀ᵐ x ∂dx, pos z x = z x := by
  have hm := (Lp.memLp z).mono_measure (show dx ≤ volume from Measure.restrict_le_self)
  let f := hm.toLp _
  have he : ∀ᵐ x ∂dx, f x = z x := hm.coeFn_toLp
  suffices h : pos z = f by rwa [h]
  apply ext_inner_left ℂ
  intro v
  rw [pos,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [insertR_ae v,(ae_restrict_iff' measurableSet_Ici).mp he] with x h1 h2
  by_cases hx : x ∈ Ici (0:ℝ)
  · rw [h1,indicator_of_mem hx,indicator_of_mem hx,h2 hx]
  · rw [h1,indicator_of_notMem hx,indicator_of_notMem hx,inner_zero_left]

theorem neg_ae (z : Line) : ∀ᵐ x ∂dx, neg z x = z (-x) := by
  filter_upwards [pos_ae (mirror z),ae_restrict_of_ae (s := Ici 0) (mirror_ae z)] with x h1 h2
  exact h1.trans h2

theorem para : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  simp [ae_iff]

theorem split_line : Reconstruct pos neg := by
  intro z
  rw [neg,ContinuousLinearMap.adjoint_comp,mirror_self,pos,ContinuousLinearMap.adjoint_adjoint]
  change insertR (pos z) + mirror (insertR (neg z)) = z
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (insertR (pos z)) (mirror (insertR (neg z))),insertR_ae (pos z),
    mirror_ae (insertR (neg z)),neg_ae_pull (insertR_ae (neg z)),para,
    (ae_restrict_iff' measurableSet_Ici).mp (pos_ae z),
    neg_ae_pull ((ae_restrict_iff' measurableSet_Ici).mp (neg_ae z))] with x h1 h2 h3 h4 hx h5 h6
  rw [h1,Pi.add_apply,h2,h3,h4]
  rcases lt_or_gt_of_ne hx with h|h
  · have hs : -x ∈ Ici (0:ℝ) := neg_nonneg.mpr h.le
    rw [indicator_of_notMem (not_le.mpr h : x ∉ Ici (0:ℝ)),zero_add,
      indicator_of_mem hs,h6 hs,neg_neg]
  · rw [indicator_of_mem (mem_Ici.mpr h.le),h5 h.le,
      indicator_of_notMem (show -x ∉ Ici (0:ℝ) from not_le.mpr (neg_neg_of_pos h)),add_zero]

end LocalisationII.Separation
