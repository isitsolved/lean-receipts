import Localisation_II_AssemblyCheck_v001
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate ContDiff
noncomputable section
namespace FinishII
open TargetII LocalisationII LocalisationII.Orbit
open LocalisationII.Separation hiding Line

/-- First order half-line data are equivalent to an oriented primitive.
Only the representative, never the L² class, is evaluated at zero. -/
theorem half (z p : Space) (a : ℂ) :
    First z p a ↔ ∀ᵐ x ∂dx, z x = a + ∫ t in (0:ℝ)..x, p t := by
  constructor
  · rintro ⟨u,he,h0,ha,hd⟩
    filter_upwards [he,ae_restrict_mem measurableSet_Ici] with x hx hx0
    have hi : IntegrableOn p (Icc 0 x) :=
      ((Lp.memLp p).mono_measure (local_le x)).integrable (by norm_num)
    have eq := fundamental hx0 (ha x hx0) hi (ae_mono (local_le x) hd)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx0] at eq
    rw [eq,← h0,← hx,add_sub_cancel]
  · intro he
    obtain ⟨ha,hd⟩ := ode_regular (Lp.memLp p) 0 a
    have e : ode 0 a p = fun x => a + ∫ t in (0:ℝ)..x, p t := by
      ext1 x
      simp [ode,expC]
    refine ⟨ode 0 a p,?_,ode_zero ..,ha,?_⟩
    · rw [e]
      exact EventuallyEq.symm he
    · simpa using hd

theorem orient {u : Space} {f : ℝ → ℂ} (hu : ∀ᵐ x ∂dx, u x = f x)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, u t) = ∫ t in (0:ℝ)..x, f t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hu] with t ht hm
  rw [uIoc_of_le hx] at hm
  exact ht hm.1.le

theorem reflected (p : Line) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, (-(neg p)) t) = ∫ t in (0:ℝ)..-x, p t := by
  have hn : ∀ᵐ t ∂dx, (-(neg p)) t = -(p (-t)) := by
    filter_upwards [Lp.coeFn_neg (neg p),neg_ae p] with t ht he
    rw [ht,Pi.neg_apply,he]
  rw [orient hn hx,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,
    neg_zero,intervalIntegral.integral_symm,neg_neg]

def Primitive (p : Line) (a : ℂ) (x : ℝ) : ℂ := a + ∫ t in (0:ℝ)..x, p t

theorem sides (z p : Line) (a : ℂ) :
    (∀ᵐ x : ℝ, z x = Primitive p a x) ↔
      First (pos z) (pos p) a ∧ First (neg z) (-(neg p)) a := by
  rw [half,half]
  constructor
  · intro h
    constructor
    · filter_upwards [pos_ae z,ae_restrict_of_ae (s := Ici 0) h,
        ae_restrict_mem measurableSet_Ici] with x hx he hx0
      rw [hx,he,Primitive,orient (pos_ae p) hx0]
    · filter_upwards [neg_ae z,ae_restrict_of_ae (s := Ici 0) (neg_ae_pull h),
        ae_restrict_mem measurableSet_Ici] with x hx he hx0
      rw [hx,he,Primitive,reflected p hx0]
  · rintro ⟨hr,hl⟩
    have hp : ∀ᵐ x : ℝ, x ∈ Ici 0 → z x = Primitive p a x := by
      apply (ae_restrict_iff' measurableSet_Ici).mp
      filter_upwards [hr,pos_ae z,ae_restrict_mem measurableSet_Ici] with x he hx hx0
      rw [← hx,he,Primitive,orient (pos_ae p) hx0]
    have hn : ∀ᵐ x : ℝ, x ∈ Ici 0 → z (-x) = Primitive p a (-x) := by
      apply (ae_restrict_iff' measurableSet_Ici).mp
      filter_upwards [hl,neg_ae z,ae_restrict_mem measurableSet_Ici] with x he hx hx0
      rw [← hx,he,Primitive,reflected p hx0]
    filter_upwards [hp,neg_ae_pull hn] with x hx hy
    rcases le_total 0 x with h|h
    · exact hx h
    · simpa only [neg_neg] using hy (neg_nonneg.mpr h)

theorem bounds {E : Type} [Zero E] {f : ℝ → E} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Ioo (-R) R := by
  obtain ⟨c,hc⟩ := hf.isCompact.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨|c|+1,by positivity,fun x hx => abs_lt.mp ?_⟩
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt (hc x hx) (lt_add_of_le_of_pos (le_abs_self c) one_pos)

theorem line_local (p : Line) : LocallyIntegrable p volume :=
  (Lp.memLp p).locallyIntegrable (by norm_num)

theorem intervals (p : Line) (b c : ℝ) : IntervalIntegrable p volume b c :=
  intervalIntegrable_iff.mpr (((line_local p).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem primitive_cont (p : Line) (a : ℂ) : Continuous (Primitive p a) :=
  continuous_const.add (intervalIntegral.continuous_primitive (intervals p) 0)

/- The same coordinate argument as Orbit.fundamental on an arbitrary
closed interval. The cut is in the interior of the interval below. -/
theorem interval_fundamental {u w : ℝ → ℂ} {b x : ℝ} (hx : b ≤ x)
    (hu : AbsolutelyContinuousOnInterval u b x)
    (hw : IntegrableOn w (Icc b x))
    (hd : ∀ᵐ y ∂volume.restrict (Icc b x), HasDerivAt u (w y) y) :
    (∫ y in Icc b x, w y) = u x - u b := by
  have h (L : ℂ →L[ℝ] ℝ) : L (∫ y in Icc b x, w y) = L (u x - u b) := by
    have hac := L.lipschitzWith.comp_absolutelyContinuousOnInterval hu
    rw [← L.integral_comp_comm hw.integrable,map_sub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
    apply Eq.trans _ hac.integral_deriv_eq_sub
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with t ht th
    have hm : t ∈ Icc (b:ℝ) x := by
      rw [uIoc_of_le hx] at th
      exact Ioc_subset_Icc_self th
    exact (L.hasFDerivAt.comp_hasDerivAt t (ht hm)).deriv.symm
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem primitive_ac (p : Line) (a : ℂ) {R : ℝ} (hR : 0 < R) :
    AbsolutelyContinuousOnInterval (Primitive p a) (-R) R := by
  have h := intervals p (-R) R
  have hz : (0 : ℝ) ∈ uIcc (-R) R := by
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    exact ⟨by linarith,hR.le⟩
  have con (c : ℂ) : AbsolutelyContinuousOnInterval (fun _ => c) (-R) R :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hr (L : ℂ →L[ℝ] ℝ) :
      AbsolutelyContinuousOnInterval (fun x => ((L (∫ t in (0:ℝ)..x, p t)):ℂ)) (-R) R := by
    have hi : IntervalIntegrable (fun t => L (p t)) volume (-R) R :=
      intervalIntegrable_iff.mpr (L.integrable_comp h.def')
    apply Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    apply (hi.absolutelyContinuousOnInterval_intervalIntegral hz).congr
    intro x hx
    exact L.intervalIntegral_comp_comm (h.mono_set (uIcc_subset_uIcc hz hx))
  apply (con a).add
  apply ((hr Complex.reCLM).add ((hr Complex.imCLM).smul (con Complex.I))).congr
  intro x _
  exact Complex.re_add_im _

theorem test_integrable {f g : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun t => f t * conj (g t)) volume :=
  hf.integrable_smul_right_of_hasCompactSupport (Complex.conjCLE.continuous.comp hg)
    (hs.comp_left (map_zero Complex.conjCLE))

theorem truncate {f g : ℝ → ℂ} {R : ℝ} (hg : tsupport g ⊆ Ioo (-R) R) :
    (∫ x in Icc (-R) R, f x * conj (g x)) = ∫ x, f x * conj (g x) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have he : g x = 0 := Function.notMem_support.mp fun h =>
    hx (Ioo_subset_Icc_self (hg (subset_tsupport g h)))
  rw [he,map_zero,mul_zero]

/-- Integration by parts on a single interval containing the entire support. -/
theorem primitive_weak (p : Line) (a : ℂ) (φ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x : ℝ, p x * conj (φ x)) = -(∫ x : ℝ, Primitive p a x * conj (deriv φ x)) := by
  obtain ⟨R,hR,hb⟩ := bounds hs
  have hl : φ (-R) = 0 := Function.notMem_support.mp fun h =>
    (lt_irrefl _) (hb (subset_tsupport φ h)).1
  have hr : φ R = 0 := Function.notMem_support.mp fun h =>
    (lt_irrefl _) (hb (subset_tsupport φ h)).2
  have hle : -R ≤ R := by linarith
  have hf := test_integrable (line_local p) hφ.continuous hs
  have hg := test_integrable (primitive_cont p a).locallyIntegrable
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hs.deriv
  rw [← truncate hb,← truncate (tsupport_deriv_subset.trans hb),eq_neg_iff_add_eq_zero,
    ← integral_add hf.integrableOn hg.integrableOn]
  let C := Complex.conjCLE.toContinuousLinearMap
  have acφ : AbsolutelyContinuousOnInterval φ (-R) R :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval (fun x => Primitive p a x * conj (φ x)) (-R) R :=
    (primitive_ac p a hR).smul (C.lipschitzWith.comp_absolutelyContinuousOnInterval acφ)
  refine (interval_fundamental hle ac (hf.add hg).integrableOn ?_).trans ?_
  · apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [(intervals p (-R) R).ae_hasDerivAt_integral] with x hx hxI
    rw [uIcc_of_le hle] at hx
    have hp := (hx hxI 0 ⟨by linarith,hR.le⟩).const_add a
    have hq := (contDiff_infty_iff_deriv.mp hφ).1 x
    exact hp.mul (C.hasFDerivAt.comp_hasDerivAt x hq.hasDerivAt)
  · simp [hr,hl]

/-- Every real test of integral zero is the derivative of a compactly
supported smooth test. Both tails have to vanish. -/
theorem antitest (g : ℝ → ℝ) (hd : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hz : (∫ x, g x) = 0) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, deriv φ x = (g x : ℂ) := by
  obtain ⟨R,_,hb⟩ := bounds hs
  let G := fun x => ∫ t in (-R)..x, g t
  have d (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hd.continuous.intervalIntegrable _ _)
      (hd.continuous.stronglyMeasurableAtFilter _ _) hd.continuous.continuousAt
  have smooth : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    rwa [show deriv G = g from funext fun x => (d x).deriv]
  have hc : HasCompactSupport G := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    intro x hx
    dsimp [G]
    rcases lt_or_ge x (-R) with h|h
    · rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h.le]
      have e : (∫ t in Ioc x (-R), g t) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        exact Function.notMem_support.mp fun hm =>
          (not_lt_of_ge ht.2) (hb (subset_tsupport g hm)).1
      rw [e,neg_zero]
    · have h' : R < x := lt_of_not_ge fun he => hx ⟨h,he⟩
      rw [intervalIntegral.integral_of_le h]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hz
      intro t ht
      exact Function.notMem_support.mp fun hm =>
        let b := hb (subset_tsupport g hm)
        ht ⟨b.1,(b.2.trans h').le⟩
  exact ⟨Complex.ofRealCLM ∘ G,Complex.ofRealCLM.contDiff.comp smooth,
    hc.comp_left (map_zero Complex.ofRealCLM),
    fun x => (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (d x)).deriv⟩

/-- The annihilator of the zero-integral tests consists of constants.
Testing against real scalars determines the entire complex function. -/
theorem constant_ae {r : ℝ → ℂ} (hr : LocallyIntegrable r volume)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∫ x, g x) = 0 →
      (∫ x, g x • r x) = 0) : ∃ a : ℂ, ∀ᵐ x, r x = a := by
  by_cases ex : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∫ x, g x) ≠ 0
  · obtain ⟨g,hg,hs,hne⟩ := ex
    let v := fun t => (∫ x, g x)⁻¹ * g t
    have hv : ContDiff ℝ ∞ v := contDiff_const.mul hg
    have hv' : HasCompactSupport v := hs.comp_left (g := fun x => (∫ x, g x)⁻¹ * x) (mul_zero _)
    have hv1 : (∫ x, v x) = 1 := by
      unfold v
      rw [integral_const_mul,inv_mul_cancel₀ hne]
    refine ⟨∫ x, v x • r x,ae_eq_of_integral_contDiff_smul_eq hr (locallyIntegrable_const _) ?_⟩
    intro f hf hf'
    let c := ∫ x, f x
    have hcv : HasCompactSupport (fun x => c * v x) :=
      hv'.comp_left (g := fun x => c * x) (mul_zero _)
    have hc : ContDiff ℝ ∞ (fun x => c * v x) := contDiff_const.mul hv
    have hi : (∫ x, f x - c * v x) = 0 := by
      rw [integral_sub (hf.continuous.integrable_of_hasCompactSupport hf')
        (hc.continuous.integrable_of_hasCompactSupport hcv),integral_const_mul,hv1,mul_one]
      exact sub_self _
    have hh := h _ (hf.sub hc) (hf'.sub hcv) hi
    simp only [sub_smul] at hh
    rw [integral_sub (hr.integrable_smul_left_of_hasCompactSupport hf.continuous hf')
        (hr.integrable_smul_left_of_hasCompactSupport hc.continuous hcv),sub_eq_zero] at hh
    rw [integral_smul_const,← integral_smul]
    simpa only [mul_smul] using hh
  · refine ⟨0,ae_eq_zero_of_integral_contDiff_smul_eq_zero hr ?_⟩
    intro g hg hs
    exact h g hg hs (by by_contra hn; exact ex ⟨g,hg,hs,hn⟩)

theorem weak_primitive (z p : Line) :
    WeakD z p ↔ ∃ a : ℂ, ∀ᵐ x : ℝ, z x = Primitive p a x := by
  constructor
  · intro hz
    let r := fun x => z x - Primitive p 0 x
    have hr : LocallyIntegrable r volume :=
      (line_local z).sub (primitive_cont p 0).locallyIntegrable
    have ht (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
        (hi : (∫ x, g x) = 0) : (∫ x, g x • r x) = 0 := by
      obtain ⟨φ,hφ,hc,hd⟩ := antitest g hg hs hi
      have eq := neg_injective ((hz φ hφ hc).symm.trans (primitive_weak p 0 φ hφ hc))
      have co := (contDiff_infty_iff_deriv.mp hφ).2.continuous
      rw [← sub_eq_zero,← integral_sub (test_integrable (line_local z) co hc.deriv)
        (test_integrable (primitive_cont p 0).locallyIntegrable co hc.deriv)] at eq
      refine (integral_congr_ae ?_).trans eq
      filter_upwards with x
      rw [← sub_mul,hd,Complex.conj_ofReal,mul_comm,Complex.real_smul]
    obtain ⟨a,ha⟩ := constant_ae hr ht
    refine ⟨a,?_⟩
    filter_upwards [ha] with x hx
    simpa only [r,Primitive,zero_add,sub_eq_iff_eq_add] using hx
  · rintro ⟨a,ha⟩ φ hφ hc
    refine (primitive_weak p a φ hφ hc).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [ha] with x hx
    rw [hx]

/-- D, with the exact statement imported from the assembly module. -/
theorem derivative : AssemblyII.DerivativeIdentification := by
  intro z p
  rw [weak_primitive]
  exact exists_congr (sides z p)

end FinishII
#print axioms FinishII.derivative
