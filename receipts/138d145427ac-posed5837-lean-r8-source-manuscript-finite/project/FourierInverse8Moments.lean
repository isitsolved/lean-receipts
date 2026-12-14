import FourierInverse8Slope
import VanishingMomentsWindow

/-! §9. The multiplier vanishes to order H, so its low moments vanish. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

open VanishingMoments

lemma moments_of_summable (l : ℝ) {H m : ℕ} (hm : m < H) (hs : Summable (coeff l H))
    (hw : Summable (fun j => ‖coeff l H j‖ * |(j:ℝ)|^m)) :
    HasSum (fun j => coeff l H j * (j:ℂ)^m) 0 := by
  let F := fun j (x : Tor) => coeff l H j * (slopePhase j x)^m
  let S := fun x => ∑' j, F j x
  have hb (j : ℤ) (x : Tor) : ‖F j x‖ ≤ ‖coeff l H j‖ * |(j:ℝ)|^m := by
    rw [show F j x = coeff l H j * (slopePhase j x)^m by rfl,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (slopePhase_bound _ _) _)
      (norm_nonneg _)
  have hc : Continuous S := continuous_tsum (f:=F)
    (fun j => continuous_const.mul ((slopePhase_cont j).pow m)) hw hb
  obtain ⟨f,hf,hf'⟩ := character_diff l H hs m 0
  have he (x : Tor) (hx : phase x ≠ 1) : S x = (phase x-1)^(H-m)*f x := by
    apply mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hx))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hm.le]
    unfold S
    rw [←tsum_mul_left,←(hf' x).tsum_eq]
    exact tsum_congr fun j => by
      unfold F
      rw [mul_left_comm,←mul_pow,slopePhase_eq,pow_zero,mul_one]
  have he0 : S 0 = 0 := by
    have hs0 : Tendsto (fun t : ℝ => (t:Tor)) (𝓝[>] 0) (𝓝 0) := by
      have hc' : Continuous (fun t : ℝ => (t:Tor)) := AddCircle.continuous_mk' _
      simpa using hc'.continuousAt.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0) |>.tendsto
    have hy : Continuous (fun x => (phase x-1)^(H-m)*f x) := by unfold phase;fun_prop
    have hh := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hs0)
      ((hy.continuousAt.tendsto.comp hs0).congr'
        (phase_near_zero.mono fun t ht => (he t ht).symm))
    simpa [phase,fourier_eval_zero,zero_pow (Nat.sub_pos_of_lt hm).ne'] using hh
  rw [←he0]
  exact (Summable.of_norm_bounded hw (f:=fun j => F j 0) (fun j => hb j 0)).hasSum.congr_fun
    (fun j => by simp [F,slopePhase_zero])

lemma summable_weighted {l D : ℝ} {H m b : ℕ} (hm : m+2 ≤ b) (hD : 0 ≤ D)
    (hd : ∀ j : ℤ, ‖coeff l H j‖ ≤ D/(1+|(j:ℝ)|)^b) :
    Summable (fun j => ‖coeff l H j‖ * |(j:ℝ)|^m) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (weight_summable.mul_left D)
  intro j
  let y := |(j:ℝ)|
  have hy : 0 ≤ y := abs_nonneg _
  have hp : 0 < 1+y := by positivity
  have he : (1+y)^(m+2) ≤ (1+y)^b :=
    pow_le_pow_right₀ (show 1 ≤ 1+y by linarith) hm
  calc
    _ ≤ D/(1+y)^(m+2)*(1+y)^m := mul_le_mul ((hd j).trans
      (div_le_div_of_nonneg_left hD (by positivity) he))
        (pow_le_pow_left₀ hy (by linarith) _) (by positivity) (by positivity)
    _ = D*weight j := by
      change D/(1+y)^(m+2)*(1+y)^m = D*(1/(1+y)^2)
      rw [pow_add]
      field_simp

lemma summable_of_decay {l D : ℝ} {H b : ℕ} (hb : 2 ≤ b) (hD : 0 ≤ D)
    (hd : ∀ j : ℤ, ‖coeff l H j‖ ≤ D/(1+|(j:ℝ)|)^b) :
    Summable (coeff l H) := by
  apply Summable.of_norm
  simpa using summable_weighted (m:=0) hb hD hd

theorem moments_of_decay {l D : ℝ} {H m b : ℕ} (hm : m < H) (hb : m+2 ≤ b)
    (hD : 0 ≤ D) (hd : ∀ j : ℤ, ‖coeff l H j‖ ≤ D/(1+|(j:ℝ)|)^b) :
    moments (h l H) m := by
  intro i hi
  have hs := summable_of_decay (by omega) hD hd
  have hw := summable_weighted (m:=i) (by omega) hD hd
  have he := Complex.hasSum_re (moments_of_summable l (hi.trans_lt hm) hs hw)
  have hr (j : ℤ) : (coeff l H j * (j:ℂ)^i).re = h l H j * (j:ℝ)^i := by
    rw [show (j:ℂ)^i = (( (j:ℝ)^i : ℝ):ℂ) by push_cast;try rfl]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,h]
  simpa only [hr,Complex.zero_re] using he

#print axioms moments_of_decay
end Trinomial.LogMultiplier
