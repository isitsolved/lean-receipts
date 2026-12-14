import FourierInverse8Growth

/-! §10. Remove the auxiliary determinant barrier with an exponential test. -/
noncomputable section
open Real Trinomial.PeriodTwelve.RankEight Trinomial.RankWindow
open Trinomial.LogMultiplier (coeffCost low_cost uniform_tail weight_total square_le_two_pow)
open Trinomial.VanishingMoments
namespace Trinomial.RationalTail

variable {H : ℕ} {L ℓ B U ε c A X W : ℝ}

lemma coeff22_growth (hH : 20 ≤ H) :
    8*((H^6:ℕ):ℝ)+4*(H+1:ℝ)+16 ≤ ((2:ℝ)^H)^4 ∧
    16*(2:ℝ)^(H+1)*((H^6:ℕ):ℝ) ≤ ((2:ℝ)^H)^5 := by
  obtain ⟨hw,hh,hj⟩ := two_pow_window hH
  let W := (2:ℝ)^H
  change 192 ≤ W at hw
  change (H:ℝ) ≤ W at hh
  change ((H^6:ℕ):ℝ) ≤ W^3 at hj
  have hw0 : 0 ≤ W := by linarith
  have h1 : 1 ≤ W := by linarith
  have h3 : W ≤ W^3 := le_self_pow₀ h1 (by decide)
  constructor
  · change _ ≤ W^4
    nlinarith only [hh,hj,h3,h1,
      mul_le_mul_of_nonneg_right (show 32 ≤ W by linarith) (by positivity : 0 ≤ W^3)]
  rw [pow_succ (2:ℝ) H]
  change 16*(W*2)*_ ≤ W^5
  apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 16*(W*2))).trans
  nlinarith only [mul_le_mul_of_nonneg_right (show 32 ≤ W by linarith)
    (by positivity : 0 ≤ W^4)]

lemma multiplier_growth (hH : 20 ≤ H) : 192*(K (2^(2*H+1)):ℝ)^3 ≤ ((2:ℝ)^H)^10 := by
  let W := (2:ℝ)^H
  have hw : 192 ≤ W := (two_pow_window hH).1
  have hw0 : 0 ≤ W := by linarith
  have h1 : 1 ≤ W^2 := one_le_pow₀ (by linarith)
  have hk : (K (2^(2*H+1)):ℝ) ≤ W^3 := by
    unfold K
    push_cast
    rw [pow_succ (2:ℝ) (2*H),Nat.mul_comm 2 H,pow_mul]
    change 4*(W^2*2)+1 ≤ W^3
    nlinarith only [h1,mul_le_mul_of_nonneg_right (show 9 ≤ W by linarith)
      (by positivity : 0 ≤ W^2)]
  exact (mul_le_mul hw (pow_le_pow_left₀ (by positivity) hk 3)
    (by positivity) hw0).trans_eq (by change W*(W^3)^3 = W^10;ring)

lemma cost22_growth {Y E F : ℝ} (hH : 20 ≤ H) (hy : 0 ≤ Y) (hc : 0 < c)
    (hE : E ≤ ((2:ℝ)^H)^18*Y) (hF : F ≤ Y) :
    cost22 H (H^6) E F c ≤ ((2:ℝ)^H)^23*Y / c := by
  let W := (2:ℝ)^H
  have hw : 192 ≤ W := (two_pow_window hH).1
  have hw0 : 0 ≤ W := by linarith
  obtain ⟨ha,hb⟩ := coeff22_growth hH
  unfold cost22
  apply div_le_div_of_nonneg_right _ hc.le
  rw [←mul_assoc (16*(2:ℝ)^(H+1))]
  have h1 := (mul_le_mul_of_nonneg_left hE (show 0 ≤ 8*((H^6:ℕ):ℝ)+4*(H+1:ℝ)+16 by
    positivity)).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  have h2 := (mul_le_mul_of_nonneg_left hF (show 0 ≤ 16*(2:ℝ)^(H+1)*((H^6:ℕ):ℝ) by
    positivity)).trans (mul_le_mul_of_nonneg_right hb hy)
  apply (add_le_add h1 h2).trans
  change W^4*(W^18*Y) + W^5*Y ≤ W^23*Y
  have h5 := pow_le_pow_right₀ (show 1 ≤ W by linarith) (by decide : 5 ≤ 22)
  nlinarith only [mul_le_mul_of_nonneg_right h5 hy,
    mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith) (by positivity : 0 ≤ W^22*Y)]

lemma traceBarrier_growth (hH : 20 ≤ H) (hU : 0 ≤ U) (hc : 0 < c)
    (he : 0 ≤ ε) (hl : 0 < ℓ) (hA : 0 ≤ A) (ht : 8*exp (4*A) ≤ H) :
    traceBarrier H L ℓ B U ε c ≤ ((2:ℝ)^H)^33 *
      (max (ℓ/2*ε) (traceTolerance H L ℓ B U ε)+U*exp (-A*H)) / c := by
  let X := max (ℓ/2*ε) (traceTolerance H L ℓ B U ε)
  let Y := X+U*exp (-A*H)
  have hx : 0 ≤ X := le_max_of_le_left (by positivity)
  have hy : 0 ≤ Y := by unfold Y;positivity
  have hF : traceTolerance H L ℓ B U ε ≤ Y :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have he' := cost1_growth hH hU hx hA ht
  have hb := cost22_growth hH hy hc he' hF
  unfold traceBarrier
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ 192*(K (2^(2*H+1)):ℝ)^3)).trans
  apply (mul_le_mul_of_nonneg_right (multiplier_growth hH)
    (by positivity : 0 ≤ ((2:ℝ)^H)^23*Y / c)).trans
  change _ ≤ ((2:ℝ)^H)^33*Y / c
  exact le_of_eq (by ring)

lemma pow_exp (H m : ℕ) : ((2:ℝ)^H)^m ≤ exp (m*H) := by
  rw [Real.exp_nat_mul,← mul_one (H:ℝ),Real.exp_nat_mul]
  have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  gcongr

theorem traceBarrier_test (hH : 20 ≤ H) (hU : 0 ≤ U) (hc : 0 < c)
    (he : 0 ≤ ε) (hl : 0 < ℓ) (hA : 0 ≤ A) (ht : 8*exp (4*(A+34)) ≤ H)
    (hsmall : exp (34*H)*max (ℓ/2*ε) (traceTolerance H L ℓ B U ε) +
        U*exp (-A*H) < c) : traceBarrier H L ℓ B U ε c < 1 := by
  let X := max (ℓ/2*ε) (traceTolerance H L ℓ B U ε)
  have hx : 0 ≤ X := le_max_of_le_left (by positivity)
  have hw : ((2:ℝ)^H)^33 ≤ exp (34*H) :=
    (pow_exp H 33).trans (Real.exp_le_exp.mpr (by
      norm_num;nlinarith [Nat.cast_nonneg (α:=ℝ) H]))
  apply (traceBarrier_growth hH hU hc he hl (by positivity) ht).trans_lt
  rw [div_lt_one hc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ X + U*exp (-(A+34)*H))) _
  rw [mul_add,mul_left_comm (exp _) U,←Real.exp_add,show 34*(H:ℝ)+ -(A+34)*H = -A*H by ring]
  exact hsmall

#print axioms traceBarrier_growth
#print axioms traceBarrier_test
end Trinomial.RationalTail
