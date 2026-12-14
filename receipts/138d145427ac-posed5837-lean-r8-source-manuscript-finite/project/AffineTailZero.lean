import AffineTailModel

/-! §13. Apply (16) to an integer sequence and use (27) twice.
The hypotheses on the errors are explicit finite inequalities. -/
noncomputable section
open Trinomial.Residues
namespace Trinomial.AffineTail

lemma affine_diff (u v η : ℝ) (g : ℕ → ℝ) (r n : ℕ) (hr : 0 < r) :
    diff 12 (r+1) (fun m => u*m+v-η*g m) n = -η * diff 12 (r+1) g n := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases eq : r = 0
    · subst r
      simp only [diff,Nat.cast_add,Nat.cast_ofNat]
      ring
    · rw [diff,ih _ (by omega),ih _ (by omega),show diff 12 (r+1+1) g n = diff 12 (r+1) g (n+12) - diff 12 (r+1) g n from rfl]
      ring

theorem formula16_diff (Y : ℕ → ℤ) (u v η e : ℝ) (g : ℕ → ℝ) (r n : ℕ)
    (hr : 0 < r)
    (h16 : ∀ m : ℕ, n ≤ m → m ≤ n+12*(r+1) →
      |(Y m:ℝ) - (u*m+v-η*g m)| ≤ e) :
    |diff 12 (r+1) (fun m => (Y m:ℝ)) n + η * diff 12 (r+1) g n| ≤ 2^(r+1)*e := by
  have h := diff_error 12 (r+1) n (fun m => (Y m:ℝ)) (fun m => u*m+v-η*g m) e h16
  rwa [affine_diff u v η g r n hr,neg_mul,sub_neg_eq_add] at h

theorem force_zero (r : ℕ) (v η e F W : ℝ) (z : ℤ)
    (hη : 0 < η) (h16 : |(z:ℝ) + η*W| ≤ e)
    (h27 : |W - 2*v*coeff r| ≤ F)
    (hsize : e + η*(F + 2*|v| *(12*high r)) < 1) :
    z = 0 ∧ 2*|v| *(12*low r) ≤ e/η + F := by
  have hmain : |2*v*coeff r| = 2*|v| *|coeff r| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hW : |W| ≤ F + 2*|v| *(12*high r) := by
    have he := abs_add_le (W-2*v*coeff r) (2*v*coeff r)
    rw [sub_add_cancel,hmain] at he
    exact he.trans (add_le_add h27 (mul_le_mul_of_nonneg_left (coeff_bounds r).2 (by positivity)))
  have hz : z = 0 := by
    apply FiniteRank.int_small
    have he := abs_sub ((z:ℝ)+η*W) (η*W)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos hη] at he
    exact (he.trans (add_le_add h16 (mul_le_mul_of_nonneg_left hW hη.le))).trans_lt hsize
  rw [hz,Int.cast_zero,zero_add,abs_mul,abs_of_pos hη] at h16
  have hW' : |W| ≤ e/η := (le_div_iff₀ hη).2 (by rwa [mul_comm])
  have he := abs_sub W (W-2*v*coeff r)
  rw [sub_sub_cancel,hmain] at he
  exact ⟨hz,(mul_le_mul_of_nonneg_left (coeff_bounds r).1 (by positivity)).trans
    (he.trans (add_le_add hW' h27))⟩

lemma intercept (ν : ℤ) (c t B : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 2/3)
    (hv : |c*((ν:ℝ)-t)| ≤ B) (hb : 3*B < c) :
    ν = 0 ∧ c*t ≤ B := by
  rw [abs_mul,abs_of_pos hc] at hv
  have he : |(ν:ℝ)-t| < 1/3 := by
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith
  have ha := abs_lt.mp he
  have hν := FiniteRank.int_small (z := ν) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [hν,Int.cast_zero,zero_sub,abs_neg,abs_of_nonneg ht] at hv
  exact ⟨hν,hv⟩

def tailBound (r : ℕ) (e η F : ℝ) := (e/η + F)/(2*(12*low r))

/-- Complete finite affine step. Y is integer-valued. g is the weighted
convolution in (27), and η corresponds to 2/ℓ. -/
theorem affine_conclusion (Y : ℕ → ℤ) (g : ℕ → ℝ) (u v η e F c t : ℝ) (ν : ℤ)
    (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : 0 < n)
    (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 2/3) (hη : 0 < η)
    (h16 : ∀ m : ℕ, n ≤ m → m ≤ n+12*(r+1) →
      |(Y m:ℝ) - (u*m+v-η*g m)| ≤ e)
    (h27 : |diff 12 (r+1) g n - 2*(c*((ν:ℝ)-t))*coeff r| ≤ F)
    (hsize : 2^(r+1)*e + η*(F + 2*|c*((ν:ℝ)-t)| *(12*high r)) < 1)
    (hb : 3*tailBound r (2^(r+1)*e) η F < c) :
    diff 12 (r+1) (fun m => (Y m:ℝ)) n = 0 ∧
      ν = 0 ∧ c*t ≤ tailBound r (2^(r+1)*e) η F := by
  have he := formula16_diff Y u v η e g r n hr h16
  obtain ⟨z,hz⟩ := diff_integer 12 r 0 (fun m => (Y m:ℝ))
    (fun m _ => ⟨Y m,by simp⟩) n hn
  rw [hz] at he ⊢
  obtain ⟨hz0,hb'⟩ := force_zero r _ _ _ _ _ z hη he h27 hsize
  refine ⟨by rw [hz0,Int.cast_zero],intercept ν c t _ hc ht ht' ?_ hb⟩
  unfold tailBound
  rw [le_div_iff₀ (by unfold low; positivity)]
  linarith
#print axioms force_zero
#print axioms affine_conclusion
end Trinomial.AffineTail
