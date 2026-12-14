import RieszOrder8Linear

/-! §7. Explicit dissociated-set bound and compressed presentation.
The construction requires no choice of Haar measure, truncation or
interpolation: the finite mask has the two bounds needed by Cauchy. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {g : I → G} {x : I → ℂ} {w : ℝ} {S : Finset I}

omit [Fintype I] [DecidableEq I] in
lemma norm_phase (hx : ∀ i, 1 ≤ ‖x i‖) (i : I) : ‖phase x i‖ = 1 := by
  have hp : 0 < ‖x i‖ := lt_of_lt_of_le zero_lt_one (hx i)
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']

omit [DecidableEq I] in
lemma weight_one [Nonempty I] (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, 1 ≤ ‖x i‖) : 1 ≤ w := by
  obtain ⟨h1,h2⟩ := support_bounds hg hf hx
  have h0 : 1 ≤ Fintype.card I := Fintype.card_pos
  exact le_trans (by exact_mod_cast h0) (h1.trans h2)

variable [Nonempty I]

/-- With the phases aligned, the first derivative recovers half the
full mass on S. This strengthens the cardinality estimate. -/
theorem dissociated_mass (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, 1 ≤ ‖x i‖)
    (hd : dissociated (generator g) S) :
    (∑ i ∈ S, ‖x i‖) ≤ 2 * Real.sqrt w * Real.exp 1 * (3 * Real.log w + 1) := by
  let c := ((2:ℂ)^S.card)⁻¹
  let F := fun z => c * mask (generator g) x (phase x) S S z
  have hu := norm_phase hx
  have hw := weight_one hg hf hx
  have hflat := flat_lift hf
  have hF : Differentiable ℂ F :=
    (differentiable_const _).mul (differentiable_mask _ _ _ _)
  have hn (z : ℂ) (b : ℝ)
      (h : ‖mask (generator g) x (phase x) S S z‖ ≤ b * 2^S.card) : ‖F z‖ ≤ b := by
    unfold F c
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,inv_mul_le_iff₀ (by positivity),mul_comm]
    exact h
  have h := central_derivative hF hw (fun z hz => hn z w
    (mask_disk (generator_inj hg) hflat hx hd _ hu z hz)) (fun t ht => hn t _
    (mask_real hflat hd hw S t ht _ hu))
  have he : deriv F 0 = ((∑ i ∈ S, ‖x i‖ : ℝ):ℂ) / 2 := by
    rw [show deriv F 0 = _ from ((mask_deriv hg x _ hu S).const_mul c).deriv,
      aligned_linear_part hg]
    unfold c
    field_simp
  rw [he,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at h
  linarith

theorem dissociated_size (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, 1 ≤ ‖x i‖)
    (hd : dissociated (generator g) S) :
    (S.card:ℝ) ≤ 6 * Real.exp 1 * Real.sqrt w * Real.log (2*w) := by
  have h := dissociated_mass hg hf hx hd
  have hl : (S.card:ℝ) ≤ ∑ i ∈ S, ‖x i‖ := by
    simpa using sum_le_sum (s:=S) (fun i _ => hx i)
  have hw := weight_one hg hf hx
  have h2 : 1 ≤ 3 * Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  refine (hl.trans h).trans ?_
  rw [Real.log_mul (by norm_num) (by linarith)]
  calc
    _ ≤ 2 * Real.sqrt w * Real.exp 1 * (3 * Real.log w + 3 * Real.log 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    _ = _ := by ring

theorem bounded_presentation (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, 1 ≤ ‖x i‖) :
    ∃ (S : Finset I) (v : I → S → ℤ), dissociated (generator g) S ∧
      (S.card:ℝ) ≤ 6 * Real.exp 1 * Real.sqrt w * Real.log (2*w) ∧
      Coordinates (generator g) S v ∧
      (∀ a b c d, (∑ j : S, ((v a - v b - (v c - v d)) j)^2) ≤ 16*(S.card:ℤ)) ∧
      ∃ F : Universal g ≃ₗ[ℤ] Presented g v, ∀ i, F (generator g i) = (rows g v).mkQ (v i) := by
  obtain ⟨S,v,hd,_,hv,hb,hF⟩ := compressed_presentation g
  exact ⟨S,v,hd,dissociated_size hg hf hx hd,hv,hb,hF⟩

#print axioms dissociated_mass
#print axioms dissociated_size
#print axioms bounded_presentation
end Trinomial.LabelSupport
