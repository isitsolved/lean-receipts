import Localisation_II_Form_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z p y w q : Space} {a b c : ℂ}

theorem cutoff_bound (hR : 0 ≤ R) : Potential (fun x => min R x) R :=
  ⟨measurable_const.min measurable_id,hR,fun x hx => by
    rw [abs_of_nonneg (le_min hR hx)]
    exact min_le_left _ _⟩

def cutSlope (R x : ℝ) : ℝ := if x < R then 1 else 0

theorem slope_bound (R : ℝ) : Potential (cutSlope R) 1 :=
  ⟨measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const,
    zero_le_one,fun x _ => by unfold cutSlope; split <;> simp⟩

theorem cut_deriv (R : ℝ) :
    ∀ᵐ x ∂dx, HasDerivAt (fun y => (min R y : ℝ)) (cutSlope R x) x := by
  have he : ∀ᵐ x : ℝ ∂volume, x ≠ R :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton R)
  filter_upwards [ae_restrict_of_ae (s := Ici 0) he] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · rw [cutSlope,ite_eq_left h]
    apply (hasDerivAt_id x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact min_eq_right (le_of_lt hy)
  · rw [cutSlope,ite_eq_right h.not_gt]
    apply (hasDerivAt_const x R).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact min_eq_left (le_of_lt hy)

theorem cut_first (hR : 0 ≤ R) (hz : First z p a) :
    First (potential (cutoff_bound hR) z)
      (potential (slope_bound R) z + potential (cutoff_bound hR) p) 0 := by
  obtain ⟨f,hf,h0,hf',hd⟩ := hz
  refine ⟨fun x => (min R x : ℝ) * f x,?_,by simp [min_eq_right hR],?_,?_⟩
  · filter_upwards [hf,potential_ae (cutoff_bound hR) z] with x hx he
    rw [he,hx]
  · intro L hL
    have hc : AbsolutelyContinuousOnInterval (fun x => ((min R x:ℝ):ℂ)) 0 L :=
      Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
        (LipschitzWith.id.const_min R).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.smul (hf' L hL)
  filter_upwards [hd,cut_deriv R,hf,potential_ae (slope_bound R) z,
    potential_ae (cutoff_bound hR) p,
    Lp.coeFn_add (potential (slope_bound R) z) (potential (cutoff_bound hR) p)]
    with x hx he h1 h2 h3 h4
  rw [h4,Pi.add_apply,h2,h3,← h1]
  exact he.ofReal_comp.mul hx

theorem pot_comm {D : ℝ → ℝ} {L : ℝ} (h : Potential W M) (k : Potential D L) (z : Space) :
    potential h (potential k z) = potential k (potential h z) := by
  apply Lp.ext
  filter_upwards [potential_ae h (potential k z),potential_ae k (potential h z),
    potential_ae h z,potential_ae k z] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4,mul_left_comm]

end LocalisationII.Separation
