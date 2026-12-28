import QiRealBounds

/-! The unique inflection of the logarithm for arbitrary a > 0. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QiReal
set_option maxHeartbeats 3800000

variable {m : ℝ}

def H (m : ℝ) (x : ℝ) := (m+1-2*b x)*U m x + U m x^2 - 2*b x

def coeff (m : ℝ) (x : ℝ) :=
  (m+U m (max 1 x) - 2*b (max 1 x))/(max 1 x)

def E (m : ℝ) (x : ℝ) := exp (∫ t in (1:ℝ)..x, coeff m t)
def F (m : ℝ) (x : ℝ) := E m x * H m x

theorem Epos (m : ℝ) (x : ℝ) : 0 < E m x := exp_pos _

theorem continuous_A (hm : 0 < m) : Continuous (A m) :=
  continuous_iff_continuousAt.mpr fun x => (mder hm x).continuousAt

theorem continuous_U (hm : 0 < m) : Continuous (U m) :=
  ((continuous_const.add (continuous_id.pow 2)).mul (continuous_A hm)).sub continuous_const

theorem continuous_b : Continuous b :=
  Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem ccoeff (hm : 0 < m) : Continuous (coeff m) := by
  have hu := continuous_U hm
  have hb := continuous_b
  unfold coeff
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

theorem eder (hm : 0 < m) (x : ℝ) :
    HasDerivAt (E m) (E m x * coeff m x) x := by
  have hc := ccoeff hm
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp

theorem cF (hm : 0 < m) : Continuous (F m) := by
  have he : Continuous (E m) := continuous_iff_continuousAt.mpr fun x => (eder hm x).continuousAt
  have hu := continuous_U hm
  have hb := continuous_b
  unfold F H
  fun_prop

theorem bder {x : ℝ} (hx : 0 < x) :
    HasDerivAt b (2*b x*(1-b x)/x) x := by
  have h := (hasDerivAt_id' x).pow 2
  convert h.div (h.const_add 1) (show 1+x^2 ≠ 0 by positivity) using 1
  simp only [Pi.pow_apply]
  unfold b
  field_simp
  ring

theorem Fder (hm : 0 < m) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (F m) (E m x*(1+U m x)*(U m x^2+2*b x*(2*b x-1))/x) x := by
  have hx' : 0 < x := by linarith
  have hb := (bder hx').const_mul 2
  have hu := uder hm hx'
  have hh := (((hb.const_sub (m+1)).mul hu).add (hu.pow 2)).sub hb
  convert (eder hm x).mul hh using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  rw [coeff, max_eq_right hx.le]
  field_simp
  ring

theorem Fmono (hm : 0 < m) : StrictMonoOn (F m) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (cF hm).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' : 1 < x := hx
  have ht : 0 < x := by linarith
  have hb : 1/2 < b x := by
    unfold b
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hp : 0 < b x := by linarith
  have hq : 0 < 2*b x - 1 := by linarith
  have hu := upos hm ht
  have he := Epos m x
  rw [(Fder hm hx').deriv]
  positivity

theorem relation (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (L m)) x = (m)/(x^2*(1+U m x)^2*E m x) * F m x := by
  have he := Epos m x
  have hu := upos hm hx
  rw [lder2 hm hx, F, H]
  field_simp
  ring

theorem F_sign (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    (deriv (deriv (L m)) x < 0 ↔ F m x < 0) ∧
    (0 < deriv (deriv (L m)) x ↔ 0 < F m x) ∧
    (deriv (deriv (L m)) x = 0 ↔ F m x = 0) := by
  have he := Epos m x
  have hu := upos hm hx
  have hp : 0 < (m)/(x^2*(1+U m x)^2*E m x) := by positivity
  rw [relation hm hx]
  exact ⟨⟨fun h => neg_of_mul_neg_right h hp.le, fun h => mul_neg_of_pos_of_neg hp h⟩, mul_pos_iff_of_pos_left hp,
    by simp [hp.ne']⟩

theorem ldiff (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (L m)) x := by
  have hu := upos hm hx
  have h := uder hm hx
  have hd : DifferentiableAt ℝ
      (fun y => -(m)*U m y / (y*(1+U m y))) x :=
    ((h.const_mul (-(m))).div ((hasDerivAt_id' x).mul (h.const_add 1))
      (show x*(1+U m x) ≠ 0 by positivity)).differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (lder hm hy).deriv

theorem F_positive_somewhere (hm : 0 < m) : ∃ x : ℝ, 1 < x ∧ 0 < F m x := by
  have hu := upos hm zero_lt_one
  have hl : deriv (L m) 1 < 0 := by
    rw [(lder hm zero_lt_one).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hu) (by positivity)
  have hl' : 0 < -deriv (L m) 1 := neg_pos.mpr hl
  let y := 1 + (m)/(-deriv (L m) 1)
  have hy : 1 < y := lt_add_of_pos_right _ (by positivity)
  have hy' : 0 < y := by linarith
  have him : -(m)/y < deriv (L m) y := by
    have hv := upos hm hy'
    rw [(lder hm hy').deriv]
    field_simp
    linarith [show 0 < m by positivity]
  have hs : deriv (L m) 1 < -(m)/y := by
    rw [lt_div_iff₀ hy']
    have he : (-deriv (L m) 1) * (y-1) = (m) := by
      unfold y
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hl'.ne']
    linarith
  have hc : ContinuousOn (deriv (L m)) (Icc 1 y) :=
    fun _ hx => (ldiff hm (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (deriv (L m)) (Ioo 1 y) :=
    fun _ hx => (ldiff hm (zero_lt_one.trans hx.1)).differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (deriv (L m)) hy hc hd
  refine ⟨x,hx.1,(F_sign hm (zero_lt_one.trans hx.1)).2.1.mp ?_⟩
  rw [he]
  exact div_pos (sub_pos.mpr (hs.trans him)) (sub_pos.mpr hy)

/-- Existence, uniqueness and signs on both sides of the inflection point. -/
theorem inflection (hm : 0 < m) :
    ∃ ξ : ℝ, 1 < ξ ∧ deriv (deriv (L m)) ξ = 0 ∧
      (∀ x ∈ Ioo 0 ξ, deriv (deriv (L m)) x < 0) ∧
      (∀ x ∈ Ioi ξ, 0 < deriv (deriv (L m)) x) ∧
      (∀ x ∈ Ioi (0:ℝ), deriv (deriv (L m)) x = 0 → x = ξ) := by
  obtain ⟨x,hx,hfx⟩ := F_positive_somewhere hm
  have h₁ := (F_sign hm zero_lt_one).1.mp (curvature_neg hm zero_lt_one le_rfl)
  obtain ⟨ξ,hξ,he⟩ := intermediate_value_Icc hx.le (cF hm).continuousOn
    (show (0:ℝ) ∈ Icc (F m 1) (F m x) from ⟨h₁.le,hfx.le⟩)
  have hξ' : 1 < ξ := lt_of_le_of_ne hξ.1 (by intro h; rw [← h] at he; exact h₁.ne he)
  have hneg (z : ℝ) (hz : z ∈ Ioo 0 ξ) : deriv (deriv (L m)) z < 0 := by
    rcases le_or_gt z 1 with h|h
    · exact curvature_neg hm hz.1 h
    · exact (F_sign hm hz.1).1.mpr ((Fmono hm h.le hξ.1 hz.2).trans_eq he)
  have hpos (z : ℝ) (hz : z ∈ Ioi ξ) : 0 < deriv (deriv (L m)) z := by
    have hz' := lt_trans hξ' hz
    exact (F_sign hm (zero_lt_one.trans hz')).2.1.mpr
      (he.symm.trans_lt (Fmono hm hξ.1 hz'.le hz))
  refine ⟨ξ,hξ',(F_sign hm (zero_lt_one.trans hξ')).2.2.mpr he,hneg,hpos,?_⟩
  intro z hz h
  rcases lt_trichotomy z ξ with hlt|heq|hgt
  · exact False.elim ((hneg z ⟨hz,hlt⟩).ne h)
  · exact heq
  · exact False.elim ((hpos z hgt).ne' h)


def La (a x : ℝ) := log (a * ∫ t in (0:ℝ)..1, t^(a-1)/(1+x^2*t))

theorem original_inflection {a : ℝ} (ha : 0 < a) :
    ∃ ξ : ℝ, 1 < ξ ∧ deriv (deriv (La a)) ξ = 0 ∧
      (∀ x ∈ Ioo 0 ξ, deriv (deriv (La a)) x < 0) ∧
      (∀ x ∈ Ioi ξ, 0 < deriv (deriv (La a)) x) ∧
      (∀ x ∈ Ioi (0:ℝ), deriv (deriv (La a)) x = 0 → x = ξ) := by
  have he : La a = L (2*a) := by
    funext x
    rw [La, L, original ha]
  rw [he]
  exact inflection (by positivity)

end QiReal
#print axioms QiReal.inflection
#print axioms QiReal.original_inflection

