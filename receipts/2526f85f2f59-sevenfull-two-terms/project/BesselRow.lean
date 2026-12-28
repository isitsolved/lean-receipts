import BesselProduct
import Proofs.GuMain

/-!
General real parameter extension of the product argument in GuBessel.lean,
wray-lee/oeis-conjectures-lean, f3402ea3d1a6674f14602935add79be9bfc7abaf.
Copyright (c) 2026 wray-lee. MIT license included in Proofs/LICENSE.
Adaptation by ZMD Math Lab, 2026. See also Bessel.lean for the rational comparison.
-/
namespace BesselGeneral
open Finset Nat GammaULC
noncomputable section
set_option maxHeartbeats 4000000
variable (p : Param)
local notation "A" => p.val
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

theorem bb_ratio (k m : ℕ) :
    bb p (k + 1) / (2 * (k + m + 3)).choose (k + 1) * (bb p (k + 3) / (2 * (k + m + 3)).choose (k + 3))
      = (bb p (k + 2) / (2 * (k + m + 3)).choose (k + 2)) ^ 2
        * Bessel.lambda A ((k:ℝ)+2) ((m:ℝ)+1) := by
  have hp := positive p
  have b1 := bb_succ p (k + 1)
  have b2 := bb_succ p (k + 2)
  have c1 := choose_step (2 * (k + m + 3)) (k + 1)
  have c2 := choose_step (2 * (k + m + 3)) (k + 2)
  have p0 := bb_pos p (k + 2)
  have q0 : (0 : ℝ) < (2 * (k + m + 3)).choose (k + 2) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have q1 : (0 : ℝ) < (2 * (k + m + 3)).choose (k + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  push_cast at b1 b2 c1 c2
  rw [show k + 1 + 1 = k + 2 from rfl] at b1 c1
  rw [show k + 2 + 1 = k + 3 from rfl] at b2 c2
  have k0 : (0 : ℝ) ≤ k := by positivity
  have m0 : (0 : ℝ) ≤ m := by positivity
  have e1 : bb p (k + 1) = bb p (k + 2) * ((k+2)*(k+1+A)*(k+2*A)) / (4*k+4*A+2) := by
    rw [eq_div_iff (by positivity)]; linarith
  have e2 : bb p (k + 3) = bb p (k + 2) * (4*k+4*A+6) / ((k+3)*(k+2+A)*(k+2*A+1)) := by
    rw [eq_div_iff (by positivity)]; linarith
  have f1 : ((2 * (k + m + 3)).choose (k + 1) : ℝ)
      = (2 * (k + m + 3)).choose (k + 2) * (k + 2) / (k + 2 * m + 5) := by
    rw [eq_div_iff (by positivity)]; linarith
  have f2 : ((2 * (k + m + 3)).choose (k + 3) : ℝ)
      = (2 * (k + m + 3)).choose (k + 2) * (k + 2 * m + 4) / (k + 3) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [e1, e2, f1, f2]
  generalize ((2 * (k + m + 3)).choose (k + 2) : ℝ) = q at q0 ⊢
  have h : Bessel.lambda A ((k:ℝ)+2) ((m:ℝ)+1) =
      (2*A+2*k+3)*(2*A+k)*(A+k+1)*(k+2*m+5) /
      ((2*A+2*k+1)*(2*A+k+1)*(A+k+2)*(k+2*m+4)) := by
    unfold Bessel.lambda Bessel.X Bessel.Y
    congr 1 <;> ring
  rw [h]
  field_simp
  ring


theorem antidiagonal (k m : ℕ) :
    Bessel.r A (m+2) (k+1) * Bessel.r A m (k+3) ≤ (Bessel.r A (m+1) (k+2))^2 := by
  simp only [← fr_eq_r p]
  exact fr_antidiag (dd_pos p) (dd_anti p) m (k+1)

/-- Remaining comparisons use the indexing k+2 and m+1 to avoid truncated differences. -/
def comparison (k m : ℕ) :=
  Bessel.lambda A ((k:ℝ)+2) ((m:ℝ)+1) *
    (Bessel.r A (m+2) (k+1) * Bessel.r A m (k+3)) ≤ (Bessel.r A (m+1) (k+2))^2

theorem large_case (k m : ℕ) (h : A ≤ (m:ℝ)+1) : comparison p k m := by
  have hv := Bessel.large_m (positive p) (k:=k+2) (m:=m+1) (by omega)
    (by push_cast; exact h) (antidiagonal p k m)
  unfold comparison
  push_cast at hv
  rw [← mul_assoc]
  exact hv.le

theorem first_case (k : ℕ) : comparison p k 0 := by
  have hv := Bessel.first_diagonal (positive p) (k+2) (by omega)
  unfold comparison
  push_cast at hv ⊢
  rw [zero_add, ← mul_assoc]
  exact hv.le

theorem gg_ulc (N : ℕ) (hc : ∀ k m : ℕ, N = k + m + 3 → comparison p k m) : IsULC (2 * N) (gg p N) where
  nonneg := gg_nonneg p N
  zero k hk := by unfold gg; rw [if_neg (by omega)]
  niz i j k hij hjk hi hk := by
    have h1 := (gg_ne p).1 hi
    have h2 := (gg_ne p).1 hk
    exact (gg_ne p).2 ⟨by omega, by omega⟩
  lc k _ := by
    by_cases h1 : N < k + 2
    · have : gg p N (k + 2) = 0 := by unfold gg; rw [if_neg (by omega)]
      rw [this]; simp only [zero_div, mul_zero]; positivity
    rcases k with _ | k
    · have : gg p N 0 = 0 := by
        by_contra hc
        have := ((gg_ne p).1 hc).2
        omega
      rw [this]; simp only [zero_div, zero_mul]; positivity
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    have hN : k + 1 + 2 + m = k + m + 3 := by ring
    rw [hN]
    unfold gg
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k + m + 3 - (k + 1) = m + 2 by omega, show k + m + 3 - (k + 1 + 2) = m by omega,
      show k + m + 3 - (k + 1 + 1) = m + 1 by omega, show k + 1 + 2 = k + 3 by ring,
      show k + 1 + 1 = k + 2 by ring]
    have hb := bb_ratio p k m
    have hB : 0 ≤ (bb p (k + 2) / (2 * (k + m + 3)).choose (k + 2)) ^ 2 := sq_nonneg _
    have hr := hc k m hN
    unfold comparison at hr
    simp only [fr_eq_r]
    calc _ = bb p (k+1) / (2 * (k+m+3)).choose (k+1) *
          (bb p (k+3) / (2 * (k+m+3)).choose (k+3)) *
          (Bessel.r A (m+2) (k+1) * Bessel.r A m (k+3)) := by ring
      _ = (bb p (k+2) / (2 * (k+m+3)).choose (k+2))^2 *
          (Bessel.lambda A ((k:ℝ)+2) ((m:ℝ)+1) *
          (Bessel.r A (m+2) (k+1) * Bessel.r A m (k+3))) := by rw [hb]; ring
      _ ≤ (bb p (k+2) / (2 * (k+m+3)).choose (k+2))^2 * Bessel.r A (m+1) (k+2)^2 :=
          mul_le_mul_of_nonneg_left hr hB
      _ = _ := by ring

theorem row_ulc (N : ℕ) (hc : ∀ k m : ℕ, N = k + m + 3 → comparison p k m) :
    IsULC (2*N) fun i => (row p N).coeff i := by
  rw [row_eq p]
  refine gamma_ulc (2*N) (gg p N) (fun k hk => ?_) (gg_ulc p N hc)
  unfold gg
  rw [if_neg (by omega)]

end
end BesselGeneral

