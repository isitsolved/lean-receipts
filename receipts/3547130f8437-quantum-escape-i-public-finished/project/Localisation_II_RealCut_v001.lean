import Localisation_II_Splice_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {A : Line →ₗ.[ℂ] Line} {B C : Space →ₗ.[ℂ] Space}

/-! Energy lower bound by cancellation of the two endpoint terms.
Both the real shift in the manuscript and the nonreal resolvent are covered. -/

theorem potential_bound (h : Potential W M) (z : Space) :
    ‖potential h z‖ ≤ M * ‖z‖ := by
  refine le_trans (b := ‖(M:ℂ) • z‖) ?_ (by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg])
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [potential_ae h z,Lp.coeFn_smul (M:ℂ) z,ae_restrict_mem measurableSet_Ici]
    with x h1 h2 hx
  rw [h1,h2,Pi.smul_apply,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.nonneg]
  exact mul_le_mul_of_nonneg_right (h.bounded x hx) (norm_nonneg _)

theorem form_lower (h : Potential W M) {z y : Space} {a b : ℂ} (hz : Profile W z y a b) :
    -M * ‖z‖^2 + (b * conj a).re ≤ (⟪z,y⟫_ℂ).re := by
  obtain ⟨u,v,hu,ha,hb,hv,hu',hv',hd,he⟩ := hz
  have hf := profile_curv h hu y
  have hi := by_parts hv ((Lp.memLp z).ae_eq hu.symm) ((Lp.memLp _).ae_eq hf.symm)
    hv hv' hu' he hd
  have hh : v =ᵐ[dx] (hv.toLp v : Space) := hv.coeFn_toLp.symm
  rw [as_inner hf hu,inner_sub_right,as_inner hh hh,hb,ha] at hi
  have ht := congrArg Complex.re hi
  rw [Complex.add_re,Complex.sub_re,inner_self_eq_norm_sq_to_K,Complex.neg_re] at ht
  have hp := (Complex.abs_re_le_norm ⟪z,potential h z⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (potential_bound h z) (norm_nonneg z)))
  have heq : ((↑‖hv.toLp v‖:ℂ)^2).re = ‖hv.toLp v‖^2 := by
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  erw [heq] at ht
  nlinarith [(abs_le.mp hp).1,sq_nonneg ‖hv.toLp v‖]

theorem inner_split (z y : Line) :
    ⟪z,y⟫_ℂ = ⟪pos z,pos y⟫_ℂ + ⟪neg z,neg y⟫_ℂ := by
  conv => lhs; rw [← split_line z]
  rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

theorem norm_split (z : Line) : ‖z‖^2 = ‖pos z‖^2 + ‖neg z‖^2 := by
  have h := inner_split z z
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem potentials (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    Potential W M ∧ Potential (fun x => W (-x)) M := by
  have hm' := (abs_nonneg _).trans (hw 0)
  exact ⟨⟨hm,hm',fun x _ => hw x⟩,⟨hm.comp measurable_neg,hm',fun x _ => hw (-x)⟩⟩

theorem coupled_lower (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (hA : Realization W A)
    (u : A.domain) : -M * ‖(u:Line)‖^2 ≤ (⟪(u:Line),A u⟫_ℂ).re := by
  obtain ⟨h1,h2⟩ := potentials hm hw
  obtain ⟨a,b,hp,hq⟩ := hA u
  have hr := form_lower h1 hp
  have hl := form_lower h2 hq
  rw [neg_mul b,Complex.neg_re] at hl
  rw [inner_split,Complex.add_re,norm_split]
  linarith

theorem side_lower (hW : Potential W M) (hB : Side W B) (u : B.domain) :
    -M * ‖(u:Space)‖^2 ≤ (⟪(u:Space),B u⟫_ℂ).re := by
  obtain ⟨d,hd⟩ := dir_profile (hB u)
  simpa using form_lower hW hd

theorem lower_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : H →ₗ.[ℂ] H} {c : ℝ} (hs : M+1 ≤ c)
    (hf : ∀ u : D.domain, -M * ‖(u:H)‖^2 ≤ (⟪(u:H),D u⟫_ℂ).re) : Lower D c := by
  intro u
  have hh := (Complex.re_le_norm ⟪(u:H),shift D (c:ℂ) u⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [shift_eq,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at hh
  change (⟪(u:H),D u⟫_ℂ + (c:ℂ) * ((‖(u:H)‖:ℂ)^2)).re ≤ _ at hh
  rw [Complex.add_re,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at hh
  rw [shift_eq]
  nlinarith [hf u,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖(u:H)‖),
    norm_nonneg (D u + (c:ℂ) • (u:H))]

/-- The actual continuum cut. Either a sufficiently large real shift,
or the nonreal shift with imaginary part of absolute value one. -/
theorem resolvent_cut (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    {s : ℂ} (hs : (∃ c : ℝ, M + 1 ≤ c ∧ s = c) ∨ |s.im| = 1) :
    ∃ R D : Line →L[ℂ] Line, InverseAt A s R ∧ DirectInverse B C s D ∧
      Module.rank ℂ (R-D).toLinearMap.range ≤ 1 := by
  obtain ⟨h1,h2⟩ := potentials hm hw
  have pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {L : H →ₗ.[ℂ] H} (hl : IsSelfAdjoint L)
      (he : ∀ u : L.domain, -M * ‖(u:H)‖^2 ≤ (⟪(u:H),L u⟫_ℂ).re) :
      Lower L s ∧ Lower L (conj s) := by
    rcases hs with ⟨r,hr,rfl⟩|hi
    · rw [Complex.conj_ofReal]
      exact ⟨lower_shift hr he,lower_shift hr he⟩
    · exact ⟨lower_nonreal hl hi,lower_nonreal hl (by rwa [Complex.conj_im,abs_neg])⟩
  obtain ⟨a1,a2⟩ := pair ha (coupled_lower hm hw hA)
  obtain ⟨b1,b2⟩ := pair hb (side_lower h1 hB)
  obtain ⟨c1,c2⟩ := pair hc (side_lower h2 hC)
  obtain ⟨R,S,T,hr,hS,hT,hD⟩ := one_cut h1 h2 split_line ha hA.coupled
    hb hB hc hC a1 a2 b1 b2 c1 c2
  exact ⟨R,spliced pos neg S T,hr,direct_inverse hS hT,hD⟩

end LocalisationII.Separation
