import FourierInverse8Uniform
import VanishingMomentsScale

/-! §9. Numerical versions of both coefficient bounds, including
the bilateral weight and the accelerated tail at H². -/
noncomputable section
open Real Trinomial.VanishingMoments
namespace Trinomial.LogMultiplier

lemma weight_total : (∑' j, weight j) ≤ 3 := by
  let f := fun n : ℕ => 1/(1+(n:ℝ))^2
  have hf : Summable f := by
    simpa [weight,f] using (summable_int_iff_summable_nat_and_neg.mp weight_summable).1
  let a := ∑' n, f n
  have ha : a ≤ 2 := by
    apply Real.tsum_le_of_sum_range_le (fun n => by unfold f;positivity)
    intro n
    let g := fun i : ℕ => 2/(1+(i:ℝ))
    have he (i : ℕ) (_ : i ∈ Finset.range n) : f i ≤ g i - g (i+1) := by
      unfold f g;push_cast;field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    apply (Finset.sum_le_sum he).trans
    rw [Finset.sum_range_sub']
    have h0 : g 0 = 2 := by norm_num [g]
    rw [h0]
    exact sub_le_self _ (by unfold g;positivity)
  have hs : HasSum (fun n => f (n+1)) (a-1) := by
    rw [hasSum_nat_add_iff 1,Finset.sum_range_one,show f 0 = 1 by norm_num [f],
        sub_add_cancel]
    exact hf.hasSum
  have hu : HasSum weight (a+(a-1)) := by
    apply (hf.hasSum.int_rec hs).congr_fun
    intro j
    cases j with
    | ofNat n => change weight n = f n;simp [weight,f]
    | negSucc n => change weight (-((n+1:ℕ):ℤ)) = f (n+1);rw [weight,Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hu.tsum_eq];linarith

lemma square_le_two_pow {H : ℕ} (hH : 4 ≤ H) : (H:ℝ)^2 ≤ 2^H := by
  induction H, hH using Nat.le_induction with
  | base => norm_num
  | succ H hH ih =>
    have hh : (4:ℝ) ≤ H := by exact_mod_cast hH
    rw [pow_succ (2:ℝ) H,Nat.cast_succ];nlinarith

lemma low_cost {H : ℕ} (hH : 8 ≤ H) : coeffCost H 2 ≤ ((2:ℝ)^H)^3 := by
  have h : 64*((H:ℝ)+2)^2 ≤ 4^H := by
    induction H, hH using Nat.le_induction with
    | base => norm_num
    | succ H hH ih =>
      have hh : (8:ℝ) ≤ H := by exact_mod_cast hH
      rw [pow_succ (4:ℝ) H,Nat.cast_succ];nlinarith
  unfold coeffCost layerCost
  rw [show (4:ℝ)^H = ((2:ℝ)^H)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num] at h
  nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^H by positivity)]

lemma high_cost {H : ℕ} (hH : 4 ≤ H) (m : ℕ) :
    coeffCost H m ≤ 4^H*(4*(H:ℝ))^m := by
  have hh : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hx : (16:ℝ) ≤ 2^H := by
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) hH)
  rw [show (4:ℝ)^H = (2:ℝ)^H * 2^H by rw [← mul_pow];norm_num]
  unfold coeffCost layerCost
  rw [←mul_assoc (4:ℝ)]
  exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ 2^H)])
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)

lemma uniform_tail {H : ℕ} {A : ℝ} (hH : 20 ≤ H) (hA : 0 ≤ A)
    (ht : 8 * exp (4*A) ≤ H) :
    (2/((H^2:ℕ):ℝ))^(H/2-4)*coeffCost H (H/2) ≤ ((2:ℝ)^H)^6 * exp (-A*H) := by
  have h := tail_scale (C:=4) (L:=A) (by norm_num) hA hH le_rfl (by linarith)
  apply (mul_le_mul_of_nonneg_left (high_cost (by omega : 4 ≤ H) (H/2))
    (by positivity : 0 ≤ (2/((H^2:ℕ):ℝ))^(H/2-4))).trans
  apply h.trans
  have hh : (4:ℝ) ≤ H := by exact_mod_cast (show 4 ≤ H by omega)
  have hw := (show 4*(H:ℝ) ≤ (H:ℝ)^2 by nlinarith).trans (square_le_two_pow (by omega))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (4:ℝ)^H = ((2:ℝ)^H)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 4)
    (by positivity)).trans_eq (by ring)

#print axioms weight_total
#print axioms low_cost
#print axioms uniform_tail
end Trinomial.LogMultiplier
