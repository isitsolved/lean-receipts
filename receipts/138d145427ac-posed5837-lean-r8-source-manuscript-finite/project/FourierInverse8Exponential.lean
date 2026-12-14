import FourierInverse8Family

/-! §§9–10. A common exponential envelope works for both U and 1/c.
Its rate is arbitrary and is absorbed by the high Fourier tail. -/
noncomputable section
open Real Filter
namespace Trinomial.RationalTail

lemma traceBarrier_exp {H : ℕ} {K U L ℓ B ε c : ℝ}
    (hH : 20 ≤ H) (hK : 0 ≤ K) (ht : 8*exp (4*(2*K+2+34)) ≤ H)
    (hU : 0 ≤ U) (hu : U ≤ exp (K*H)) (hc : exp (-K*H) ≤ c)
    (he : 0 ≤ ε) (hl : 0 < ℓ) (hδ : ℓ/2*ε ≤ exp (-(K+36)*H))
    (hE : traceTolerance H L ℓ B U ε ≤ exp (-(K+36)*H)) :
    traceBarrier H L ℓ B U ε c < 1 := by
  have h0 := (exp_pos _).trans_le hc
  refine traceBarrier_test (A:=2*K+2) hH hU h0 he hl (by positivity) ht ?_
  apply lt_of_lt_of_le _ hc
  apply lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (max_le hδ hE) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hu (exp_pos _).le))
  rw [←exp_add,←exp_add,show 34*(H:ℝ)+ -(K+36)*H = -(K+2)*H by ring,
      show K*H + -(2*K+2)*H = -(K+2)*H by ring,←two_mul]
  have h20 : (20:ℝ) ≤ H := by exact_mod_cast hH
  have h2 : 2 < exp (2*(H:ℝ)) := by linarith [Real.add_one_le_exp (2*(H:ℝ))]
  apply (mul_lt_mul_of_pos_right h2 (exp_pos _)).trans_eq
  rw [←exp_add];congr 1;ring

variable {ι : Type*} {F : Filter ι} {H : ι → ℕ} {e : ι → ℝ}

lemma negligible.exponential (he : negligible F H e)
    (hn : Tendsto H F atTop) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ x in F, e x ≤ exp (-K*(H x)) := by
  filter_upwards [he (exp K) (one_le_exp_iff.mpr hk),
    hn.eventually (eventually_ge_atTop 1)] with x hx h1
  have hq : ((H x):ℝ) ≤ (((H x)^4:ℕ):ℝ) :=
    by exact_mod_cast le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)
  rw [show -K*(H x:ℝ) = -((H x:ℝ)*K) by ring,exp_neg,←one_div]
  apply (le_abs_self _).trans
  rw [le_div_iff₀ (exp_pos _),mul_comm]
  rw [←Real.exp_nat_mul] at hx
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq hk))
    (abs_nonneg _)).trans hx

lemma traceBarrier_exponential_family {L B ℓ U c : ι → ℝ}
    (hn : Tendsto H F atTop)
    (h0 : ∀ᶠ x in F, 0 ≤ U x ∧ 0 < c x ∧ 0 ≤ e x ∧ 0 < ℓ x)
    (hu : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ x in F, |U x| ≤ D^(H x))
    (hc : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ x in F, |(c x)⁻¹| ≤ D^(H x))
    (hδ : negligible F H (fun x => ℓ x/2*e x))
    (hE : negligible F H (fun x => traceTolerance (H x) (L x) (ℓ x) (B x) (U x) (e x))) :
    ∀ᶠ x in F, traceBarrier (H x) (L x) (ℓ x) (B x) (U x) (e x) (c x) < 1 := by
  obtain ⟨D,hD,hu'⟩ := hu
  obtain ⟨C,hC,hc'⟩ := hc
  let K := max (log D) (log C)
  have hk : 0 ≤ K := le_max_of_le_left (log_nonneg hD)
  have hh : 0 ≤ K+36 := by positivity
  filter_upwards [hn.eventually (eventually_ge_atTop 20),
    (tendsto_natCast_atTop_atTop.comp hn).eventually
      (eventually_ge_atTop (8*exp (4*(2*K+2+34)))),h0,hu',hc',
    hδ.exponential hn hh,hE.exponential hn hh] with x hx ht hp hu₀ hc₀ hδ' hE'
  have hbound {b : ℝ} (hb : 1 ≤ b) (hb' : log b ≤ K) : b^(H x) ≤ exp (K*H x) := by
    rw [← exp_log (show 0 < b by linarith),←exp_nat_mul,mul_comm K]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _))
  have hcx : exp (-K*(H x)) ≤ c x := by
    rw [neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) hp.2.1]
    exact ((le_abs_self _).trans hc₀).trans (hbound hC (le_max_right _ _))
  exact traceBarrier_exp hx hk ht hp.1 (((le_abs_self _).trans hu₀).trans
    (hbound hD (le_max_left _ _))) hcx hp.2.2.1 hp.2.2.2 hδ' hE'

#print axioms traceBarrier_exponential_family
end Trinomial.RationalTail
