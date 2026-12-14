import FourierInverse8Barrier
import RationalTail8Small

/-! §10. The determinant condition follows from the same error decay
used for the rational tail. -/
noncomputable section
open Real Trinomial.PeriodTwelve.RankEight Trinomial.RankWindow
open Trinomial.LogMultiplier (coeffCost low_cost uniform_tail weight_total square_le_two_pow)
open Trinomial.VanishingMoments
namespace Trinomial.RationalTail

variable {H : ℕ} {L ℓ B U ε c A X W : ℝ}

open Filter

theorem traceBarrier_simple (hH : 20 ≤ H) (ht : 8*exp 152 ≤ H)
    (hU : 0 ≤ U) (hu : U ≤ exp H) (hc : exp (-(H:ℝ)) ≤ c)
    (he : 0 ≤ ε) (hl : 0 < ℓ) (hδ : ℓ/2*ε ≤ exp (-37*H))
    (hE : traceTolerance H L ℓ B U ε ≤ exp (-37*H)) :
    traceBarrier H L ℓ B U ε c < 1 := by
  have h0 := (exp_pos _).trans_le hc
  refine traceBarrier_test (A:=4) hH hU h0 he hl (by norm_num) (by norm_num;exact ht) ?_
  apply lt_of_lt_of_le _ hc
  apply lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (max_le hδ hE) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hu (exp_pos _).le))
  rw [←exp_add,←exp_add,show 34*(H:ℝ)+ -37*H = -3*H by ring,
    show (H:ℝ)+ -4*H = -3*H by ring,←two_mul]
  have h20 : (20:ℝ) ≤ H := by exact_mod_cast hH
  have h2 : 2 < exp (2*(H:ℝ)) := by linarith [Real.add_one_le_exp (2*(H:ℝ))]
  apply (mul_lt_mul_of_pos_right h2 (exp_pos _)).trans_eq
  rw [←exp_add];congr 1;ring

lemma height_scales {M : ℝ} (hm : 0 < M) (hl : 42 ≤ log M)
    (hH : (log M)^2 ≤ H) (hu : U ≤ M^8) (hc : 1 ≤ c*M^42) :
    U ≤ exp H ∧ exp (-(H:ℝ)) ≤ c := by
  have hp (i : ℕ) (hi : (i:ℝ) ≤ 42) : M^i ≤ exp H := by
    rw [← exp_log hm,←exp_nat_mul,exp_le_exp]
    nlinarith
  refine ⟨hu.trans (hp 8 (by norm_num)),?_⟩
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  have hc' : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*M^42) (by positivity)
  exact hc.trans (mul_le_mul_of_nonneg_left (hp 42 (by norm_num)) hc'.le)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {e : ι → ℝ}

lemma negligible.linear (hn : Tendsto n l atTop) (he : negligible l n e) :
    ∀ᶠ x in l, e x ≤ exp (-37*(n x)) := by
  filter_upwards [he (exp 37) (one_le_exp_iff.mpr (by norm_num)),
    hn.eventually (eventually_ge_atTop 1)] with x hx h1
  have hq : ((n x):ℝ) ≤ (((n x)^4:ℕ):ℝ) :=
    by exact_mod_cast le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)
  rw [show -37*(n x:ℝ) = -((n x:ℝ)*37) by ring,exp_neg,←one_div]
  apply (le_abs_self _).trans
  rw [le_div_iff₀ (exp_pos _),mul_comm]
  rw [←Real.exp_nat_mul] at hx
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith :
    (n x:ℝ)*37 ≤ (((n x)^4:ℕ):ℝ)*37)) (abs_nonneg _)).trans hx

theorem traceBarrier_eventually {v b u a d : ι → ℝ}
    (hn : Tendsto n l atTop)
    (h0 : ∀ᶠ x in l, 0 ≤ u x ∧ u x ≤ exp (n x) ∧ exp (-(n x:ℝ)) ≤ a x ∧
      0 ≤ e x ∧ 0 < d x)
    (hδ : negligible l n (fun x => d x/2*e x))
    (hE : negligible l n (fun x => traceTolerance (n x) (v x) (d x) (b x) (u x) (e x))) :
    ∀ᶠ x in l, traceBarrier (n x) (v x) (d x) (b x) (u x) (e x) (a x) < 1 := by
  filter_upwards [hn.eventually (eventually_ge_atTop 20),
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop (8*exp 152)),
    h0,negligible.linear hn hδ,negligible.linear hn hE] with x hx ht hp hδ' hE'
  exact traceBarrier_simple hx ht hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hδ' hE'

#print axioms traceBarrier_simple
#print axioms height_scales
#print axioms traceBarrier_eventually
end Trinomial.RationalTail
