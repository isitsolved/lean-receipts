import Gao.BaseCase

/-! The introductory family of counterexamples and an explicit violation at q = 2. -/
open Real
noncomputable section
namespace Gao

theorem F_shift_nat {q : ℝ} (hq : 0 < q) (s : ℝ) (N : ℕ) :
    F (q+N) s = F q s - ∑ j ∈ Finset.range N, (q+j) ^ (-s) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, F_shift (by positivity : 0 < q+n), ih,
      Finset.sum_range_succ]
    ring

theorem square_shift_counterexamples (n : ℕ) :
    F (1+(n:ℝ)^2) (1/2) ≤ F 1 (1/2) - n := by
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  have hp : 0 < (n:ℝ) := by positivity
  have h : (n:ℝ) ≤ ∑ j ∈ Finset.range (n^2), (1+(j:ℝ)) ^ (-(1/2:ℝ)) := by
    calc
      (n:ℝ) = ∑ _j ∈ Finset.range (n^2), (n:ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
        field_simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have ha : (1:ℝ) + j ≤ (n:ℝ)^2 := by
          rw [add_comm]
          exact_mod_cast (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
        exact (inv_le_inv₀ hp (Real.sqrt_pos.mpr (by positivity))).mpr
          (Real.sqrt_le_iff.mpr ⟨hp.le, ha⟩)
  have hh := F_shift_nat zero_lt_one (1/2) (n^2)
  rw [Nat.cast_pow] at hh
  rw [hh]
  exact sub_le_sub_left h _

theorem F_two_half_neg : F 2 (1/2) < 0 := by
  have h := F_shift (q := 1) zero_lt_one (1/2)
  rw [show (1:ℝ)+1=2 by norm_num, F_one_eq (by norm_num),
    show (1:ℝ)-1/2=1/2 by norm_num, psi_half, Real.one_rpow] at h
  push_cast at h
  linarith only [h, riemann_half_bounds.2, euler_gamma_bounds.2, Real.log_two_lt_d9]

end Gao
