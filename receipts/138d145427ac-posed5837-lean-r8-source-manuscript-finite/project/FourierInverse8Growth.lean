import FourierInverse8Tail
import FourierInverse8Scale

/-! §§9–10. Exponential envelopes for the determinant test. -/
noncomputable section
open Real Trinomial.PeriodTwelve.RankEight Trinomial.RankWindow
open Trinomial.LogMultiplier (coeffCost low_cost uniform_tail weight_total square_le_two_pow)
open Trinomial.VanishingMoments
namespace Trinomial.RationalTail

variable {H : ℕ} {L ℓ B U ε c A X W : ℝ}

lemma two_pow_window (hH : 20 ≤ H) :
    192 ≤ (2:ℝ)^H ∧ (H:ℝ) ≤ 2^H ∧ ((H^6:ℕ):ℝ) ≤ ((2:ℝ)^H)^3 := by
  have h := square_le_two_pow (by omega : 4 ≤ H)
  have ha : (20:ℝ) ≤ H := by exact_mod_cast hH
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [Nat.cast_pow,show 6=2*3 from rfl,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h 3

lemma local_window (hH : 20 ≤ H) (hU : 0 ≤ U) :
    U*(1+((H^6:ℕ):ℝ))^2 ≤ ((2:ℝ)^H)^7*U := by
  obtain ⟨hw,_,hj⟩ := two_pow_window hH
  let W := (2:ℝ)^H
  change 192 ≤ W at hw
  have hw' : 1 ≤ W^3 := one_le_pow₀ (by linarith)
  have h1 : 1+((H^6:ℕ):ℝ) ≤ 2*W^3 := by change _ ≤ W^3 at hj;linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_comm U]
  refine mul_le_mul_of_nonneg_right (h2.trans ?_) hU
  change (2*W^3)^2 ≤ W^7
  nlinarith only [mul_le_mul_of_nonneg_right (show 4 ≤ W by linarith) (by positivity : 0 ≤ W^6)]

lemma window_growth (hH : 20 ≤ H) (hU : 0 ≤ U) (hx : 0 ≤ X) :
    windowCost (H/2-4) U (7*(U*(1+((H^6:ℕ):ℝ))^2 + X)) ≤
      ((2:ℝ)^H)^10*(U+X) := by
  obtain ⟨hw,hh,_⟩ := two_pow_window hH
  let W := (2:ℝ)^H
  change 192 ≤ W at hw
  change (H:ℝ) ≤ W at hh
  have hw0 : 0 ≤ W := by linarith
  have h1 : 1 ≤ W := by linarith
  have h7 : 1 ≤ W^7 := one_le_pow₀ h1
  have h8 : 1 ≤ W^8 := one_le_pow₀ h1
  have hq := (show ((H/2-4:ℕ):ℝ) ≤ H by exact_mod_cast (show H/2-4 ≤ H by omega)).trans hh
  have hv : U*(1+((H^6:ℕ):ℝ))^2 + X ≤ W^7*(U+X) := by
    rw [mul_add]
    exact add_le_add (local_window hH hU) (le_mul_of_one_le_left hx h7)
  have hz : U ≤ W^8*(U+X) := (le_add_of_nonneg_right hx).trans
    (le_mul_of_one_le_left (by positivity) h8)
  unfold windowCost
  calc
    _ ≤ 9*(W^8*(U+X)) + (2*W)*(7*(W^7*(U+X))) := by
      gcongr;linarith
    _ = 23 * (W^8*(U+X)) := by ring
    _ ≤ W^2 * (W^8*(U+X)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by change _ = W^10*(U+X);ring

lemma cost1_growth (hH : 20 ≤ H) (hU : 0 ≤ U) (hx : 0 ≤ X)
    (hA : 0 ≤ A) (ht : 8*exp (4*A) ≤ H) :
    cost1 H U (coeffCost H 2) (coeffCost H (H/2))
      (7*(U*(1+((H^6:ℕ):ℝ))^2+X)) X ≤
    ((2:ℝ)^H)^18*(X+U*exp (-A*H)) := by
  let W := (2:ℝ)^H
  let r := exp (-A*H)
  let Y := X+U*r
  have hw : 192 ≤ W := (two_pow_window hH).1
  have hw0 : 0 ≤ W := by linarith
  have hr : 0 ≤ r := (exp_pos _).le
  have hr1 : r ≤ 1 := exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) H])
  have hy : 0 ≤ Y := by unfold Y;positivity
  have ht' : X*coeffCost H 2 ≤ W^16*Y := by
    rw [mul_comm X]
    exact mul_le_mul ((low_cost (by omega : 8 ≤ H)).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ W) (by decide : 3 ≤ 16)))
      (le_add_of_nonneg_right (mul_nonneg hU hr)) hx (by positivity)
  have he : (U+X)*r ≤ Y := by
    unfold Y;rw [add_mul,add_comm (U*r)]
    exact add_le_add_left (mul_le_of_le_one_right hx hr1) _
  have htail : windowCost (H/2-4) U (7*(U*(1+((H^6:ℕ):ℝ))^2+X))*
        (2/((H^2:ℕ):ℝ))^(H/2-4)*coeffCost H (H/2) ≤ W^16*Y := by
    rw [mul_assoc]
    apply (mul_le_mul (window_growth hH hU hx) (uniform_tail hH hA ht)
      (by unfold coeffCost LogMultiplier.layerCost;positivity) (by positivity)).trans
    change W^10*(U+X)*(W^6*r) ≤ _
    rw [show W^10*(U+X)*(W^6*r) = W^16*((U+X)*r) by ring]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hw' : 0 ≤ ∑' j, weight j := tsum_nonneg (fun _ => by unfold weight;positivity)
  unfold cost1
  apply (mul_le_mul (add_le_add ht' htail) weight_total hw' (by positivity)).trans
  change _ ≤ W^18*Y
  nlinarith only [mul_le_mul_of_nonneg_right (show 6 ≤ W^2 by nlinarith)
    (by positivity : 0 ≤ W^16*Y)]

#print axioms cost1_growth
end Trinomial.RationalTail
