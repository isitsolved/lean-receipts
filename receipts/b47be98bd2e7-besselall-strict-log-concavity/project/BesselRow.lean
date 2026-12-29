import BesselProduct
import Proofs.GuMain

/-!
General real parameter extension of the product argument in GuBessel.lean,
wray-lee/oeis-conjectures-lean, f3402ea3d1a6674f14602935add79be9bfc7abaf.
Copyright (c) 2026 wray-lee. MIT license included in Proofs/LICENSE.
Adaptation by ZMD Math Lab, 2026. The basic array is defined in Bessel.lean.
-/
namespace BesselGeneral
open Finset Nat GammaULC
noncomputable section
set_option maxHeartbeats 4000000
variable (p : Param)

def row (N : ℕ) : Polynomial ℝ :=
  ∑ M ∈ range (N + 1), Polynomial.C (ei p (N - M)) * ((1 + Polynomial.X) ^ (2 * (N - M))
    * ∑ i ∈ range (M + 1), Polynomial.C (kap p 0 i * kap p 0 (M - i)) * Polynomial.X ^ (2 * i))

/-- The gamma coefficients of `row p N`. -/
def gg (N k : ℕ) : ℝ := if k ≤ N then bb p k * fr (dd p) (N - k) k else 0

theorem poly_product (M : ℕ) :
    ∑ i ∈ range (M + 1), Polynomial.C (kap p 0 i * kap p 0 (M - i)) * Polynomial.X ^ (2 * i)
      = ∑ k ∈ range (M + 1), Polynomial.C (bb p k * kap p k (M - k))
        * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * M - 2 * k)) := by
  ext a
  have h := product_formula p a M
  unfold DD FF tt at h
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  exact h

theorem row_eq (N : ℕ) : row p N = gammaPoly (2 * N) (gg p N) := by
  unfold row gammaPoly
  rw [show 2 * N / 2 = N by omega]
  have h1 : ∀ M ∈ range (N + 1), Polynomial.C (ei p (N - M)) * ((1 + Polynomial.X) ^ (2 * (N - M))
      * ∑ i ∈ range (M + 1), Polynomial.C (kap p 0 i * kap p 0 (M - i)) * Polynomial.X ^ (2 * i))
      = ∑ k ∈ range (N + 1), if k ≤ M then Polynomial.C (bb p k * (kap p k (M - k) * ei p (N - M)))
        * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * N - 2 * k)) else 0 := by
    intro M hM
    have hM' := mem_range.1 hM
    rw [poly_product p, mul_sum, mul_sum]
    rw [← sum_subset (range_subset_range.2 (show M + 1 ≤ N + 1 by omega))
      (fun k _ hk => by rw [if_neg (by simpa using hk)])]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [if_pos (by omega), show 2 * N - 2 * k = 2 * (N - M) + (2 * M - 2 * k) by omega, pow_add]
    simp only [Polynomial.C_mul]
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := by have := mem_range.1 hk; omega
  unfold gg
  rw [if_pos hk', fr_eq_sum p]
  have hsplit : range (N + 1) = range (k + (N - k + 1)) := by congr 1; omega
  rw [hsplit, sum_range_add]
  have h0 : ∑ M ∈ range k, (if k ≤ M then Polynomial.C (bb p k * (kap p k (M - k) * ei p (N - M)))
        * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * N - 2 * k)) else 0) = 0 :=
    sum_eq_zero fun M hM => by rw [if_neg (by have := mem_range.1 hM; omega)]
  rw [h0, zero_add, mul_sum, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [if_pos (by omega), show k + i - k = i by omega, show N - (k + i) = N - k - i by omega]

theorem gg_ne {N k : ℕ} : gg p N k ≠ 0 ↔ k ≤ N ∧ (1 ≤ k ∨ N = 0) := by
  unfold gg
  constructor
  · intro h
    have hk : k ≤ N := by by_contra hc; exact h (if_neg hc)
    refine ⟨hk, ?_⟩
    by_contra hc
    push_neg at hc
    obtain rfl : k = 0 := by omega
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.2
    apply h
    rw [if_pos hk, Nat.sub_zero, fr_zero, mul_zero]
  · rintro ⟨hk, h⟩
    rw [if_pos hk]
    refine mul_ne_zero (bb_pos p k).ne' ?_
    rcases h with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact (fr_pos (dd_pos p) _ _).ne'
    · subst h
      obtain rfl : k = 0 := by omega
      simp [fr]

theorem gg_nonneg (N k : ℕ) : 0 ≤ gg p N k := by
  unfold gg
  split_ifs
  · exact mul_nonneg (bb_pos p k).le (fr_nonneg (dd_pos p) _ _)
  · exact le_rfl

theorem antidiagonal (k m : ℕ) :
    Bessel.r p.val (m+2) (k+1) * Bessel.r p.val m (k+3) ≤ (Bessel.r p.val (m+1) (k+2))^2 := by
  simp only [← fr_eq_r p]
  exact fr_antidiag (dd_pos p) (dd_anti p) m (k+1)

end
end BesselGeneral
