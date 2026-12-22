import Localisation_II_Flux_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z y : Line} {p q : Space}
  {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line}

def clipX (hR : 0 ≤ R) : Line →L[ℂ] Line :=
  mult (m := fun x => ((min R |x| : ℝ) : ℂ)) (C := R)
    (Complex.continuous_ofReal.measurable.comp (measurable_const.min continuous_abs.measurable))
    (Eventually.of_forall fun x => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_min hR (abs_nonneg x))]
      exact min_le_left _ _)

theorem clipX_ae (hR : 0 ≤ R) (z : Line) :
    ∀ᵐ x : ℝ, clipX hR z x = ((min R |x|:ℝ):ℂ) * z x :=
  mult_ae _ _ _

theorem pos_clip (hR : 0 ≤ R) (z : Line) :
    pos (clipX hR z) = potential (cutoff_bound hR) (pos z) := by
  apply Lp.ext
  filter_upwards [pos_ae (clipX hR z),pos_ae z,potential_ae (cutoff_bound hR) (pos z),
    ae_restrict_of_ae (s := Ici 0) (clipX_ae hR z),ae_restrict_mem measurableSet_Ici]
    with x h1 h2 h3 h4 hx
  rw [h1,h3,h2,h4,abs_of_nonneg (mem_Ici.mp hx)]

theorem neg_clip (hR : 0 ≤ R) (z : Line) :
    neg (clipX hR z) = potential (cutoff_bound hR) (neg z) := by
  apply Lp.ext
  filter_upwards [neg_ae (clipX hR z),neg_ae z,potential_ae (cutoff_bound hR) (neg z),
    ae_restrict_of_ae (s := Ici 0) (neg_ae_pull (clipX_ae hR z)),ae_restrict_mem measurableSet_Ici]
    with x h1 h2 h3 h4 hx
  rw [h1,h3,h2,h4,abs_neg,abs_of_nonneg (mem_Ici.mp hx)]

def cost (M : ℝ) (z y : Line) := (⟪z,y⟫_ℂ).re + M * ‖z‖^2

def form (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line) (p q : Space) :=
  sideEnergy (potentials hm hw).1 (pos z) p + sideEnergy (potentials hm hw).2 (neg z) q

theorem action (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (hA : Realization W A) (u : A.domain) :
    ∃ p q a b, WeakSide (potentials hm hw).1 (pos u) (pos (A u)) p a b ∧
      WeakSide (potentials hm hw).2 (neg u) (neg (A u)) q a (-b) ∧
      cost M u (A u) = form hm hw u p q := by
  obtain ⟨a,b,h1,h2⟩ := hA u
  obtain ⟨p,hp⟩ := weak_side (potentials hm hw).1 h1
  obtain ⟨q,hq⟩ := weak_side (potentials hm hw).2 h2
  refine ⟨p,q,a,b,hp,hq,?_⟩
  have H := weak_energy _ hq
  rw [neg_mul,Complex.neg_re] at H
  rw [cost,inner_split,Complex.add_re,norm_split,form]
  linarith [weak_energy _ hp,H]

theorem flux (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (hA : Realization W A) (u : A.domain)
    (hR : 0 ≤ R) :
    |(⟪clipX hR u,clipX hR (A u)⟫_ℂ).im| ≤ 2 * ‖clipX hR u‖ * √(cost M u (A u)) := by
  obtain ⟨p,q,a,b,hp,hq,he⟩ := action hm hw hA u
  have ht := add_le_add (side_flux _ hp hR) (side_flux _ hq hR)
  rw [← pos_clip hR,← pos_clip hR,← neg_clip hR,← neg_clip hR,mul_assoc,mul_assoc,← mul_add] at ht
  rw [inner_split,Complex.add_im,he,mul_assoc]
  refine (abs_add_le _ _).trans (ht.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine pair_bound.trans ?_
  rw [← norm_split,Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add (side_floor _ _ _) (side_floor _ _ _))) (norm_nonneg _)

end LocalisationII.Separation
