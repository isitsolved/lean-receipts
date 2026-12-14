import RationalTail8Envelope

/-!
Negligibility at h = H⁴, in the equivalent form b^h |e| ≤ 1 eventually
for every fixed b ≥ 1. The filter may be any parameter family along
which H tends to infinity.
-/
noncomputable section
open Filter Trinomial.ResidueRecovery Trinomial.CommutatorError
namespace Trinomial.RationalTail

def negligible {ι : Type*} (L : Filter ι) (H : ι → ℕ) (e : ι → ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ᶠ x in L, b^((H x)^4)*|e x| ≤ 1

lemma scaleLoss_nonneg (H : ℕ) {U c t E δ : ℝ} (hU : 0 ≤ U) (hc : 0 < c)
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hδ : 0 ≤ δ) : 0 ≤ scaleLoss H U c t E δ := by
  have hs := squareMass_nonneg
  unfold scaleLoss loss cost nodeError lemma3Error tailScale outerCost
  positivity

theorem envelope_small {H : ℕ} (hH : 90 ≤ H) {b B U c t E δ : ℝ}
    (hb : 1 ≤ b) (hB : 0 ≤ B) (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t)
    (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hlocal : (2*b*residueBase)^(H^4)*(E+δ) ≤ 1)
    (houter : outerWeight U c t ≤ B^(H^4)) (hscale : 2*b*B*residueBase ≤ (H:ℝ)^2) :
    b^(H^4)*|scaleLoss H U c t E δ| ≤ 1 := by
  have hk := residueBase_pos
  have h0 : 0 < (H:ℝ) := by positivity
  have hb0 : 0 < b := by linarith
  let h := H^4
  have hh : h ≠ 0 := by unfold h; positivity
  have h1 : (2*b)^h*(residueBase^h*(E+δ)) ≤ 1 := by
    rw [← mul_assoc,← mul_pow]
    exact hlocal
  have h2 : (2*b)^h*(outerWeight U c t*(residueBase/(H:ℝ)^2)^h) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right houter (by positivity)) (by positivity))
    change (2*b)^h*(B^h*(residueBase/(H:ℝ)^2)^h) ≤ 1
    rw [← mul_pow,← mul_pow,← mul_assoc,← mul_div_assoc]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hscale)
  have he : (2*b)^h*envelope H U c t E δ ≤ 2 := by
    unfold envelope
    rw [mul_add]
    exact (add_le_add h1 h2).trans (by norm_num)
  have hl := mul_le_mul_of_nonneg_left (scaleLoss_le hH hU hc ht hE hδ)
    (by positivity : (0:ℝ) ≤ (2*b)^h)
  have hx := hl.trans he
  rw [mul_pow,mul_assoc] at hx
  rw [abs_of_nonneg (scaleLoss_nonneg H hU hc ht hE hδ)]
  exact (le_of_mul_le_mul_left (hx.trans (by
    rw [mul_one]; exact le_self_pow₀ (by norm_num) hh)) (by positivity : (0:ℝ) < 2^h))

variable {ι : Type*} {L : Filter ι} {H : ι → ℕ} {U c t E δ : ι → ℝ}

theorem scaleLoss_negligible (hH : Tendsto H L atTop)
    (h0 : ∀ᶠ x in L, 0 ≤ U x ∧ 0 < c x ∧ 0 ≤ t x ∧ 0 ≤ E x ∧ 0 ≤ δ x)
    (hl : negligible L H (fun x => E x + δ x))
    (ho : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in L, outerWeight (U x) (c x) (t x) ≤ B^((H x)^4)) :
    negligible L H (fun x => scaleLoss (H x) (U x) (c x) (t x) (E x) (δ x)) := by
  obtain ⟨B,hB,houter⟩ := ho
  intro b hb
  have hk := residueBase_pos
  have hb0 : 0 < b := by linarith
  have hx : Tendsto (fun x => (H x:ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hH
  filter_upwards [hH.eventually (eventually_ge_atTop 90),h0,houter,
    hl (max 1 (2*b*residueBase)) (le_max_left _ _),
    hx.eventually (eventually_ge_atTop (2*b*B*residueBase))] with x hh h hw he hs
  obtain ⟨hU,hc,ht,hE,hδ⟩ := h
  refine envelope_small hh hb hB hU hc ht hE hδ ?_ hw ?_
  · rw [abs_of_nonneg (add_nonneg hE hδ)] at he
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
      (add_nonneg hE hδ)).trans he
  · have hp : (1:ℝ) ≤ H x := by exact_mod_cast (show 1 ≤ H x by omega)
    exact hs.trans (le_self_pow₀ hp (by decide))

/-- A negligible loss passes the strict test for residue recovery
as soon as 1/c is at most exponential in h. -/
theorem eventually_small {e : ι → ℝ} (hH : Tendsto H L atTop)
    (he : negligible L H e)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in L, 1 ≤ C^((H x)^4)*c x) :
    ∀ᶠ x in L, 3*e x < c x := by
  obtain ⟨C,hC,hc⟩ := hc
  have hc0 : 0 < C := by linarith
  filter_upwards [hH.eventually (eventually_ge_atTop 1),he (4*C) (by linarith),hc]
    with x hh hx hcx
  rw [mul_pow,mul_assoc] at hx
  have h4 : (4:ℝ) ≤ 4^((H x)^4) := le_self_pow₀ (by norm_num) (by positivity)
  have hle := (mul_le_mul_of_nonneg_right h4
    (by positivity : 0 ≤ C^((H x)^4)*|e x|)).trans hx
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ C^((H x)^4))
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (e x)) (by positivity : 0 ≤ C^((H x)^4))
  linarith

#print axioms scaleLoss_negligible
#print axioms eventually_small
end Trinomial.RationalTail
