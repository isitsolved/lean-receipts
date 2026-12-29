import BesselSeries

/-! # Finite extraction of a bidegree from the quotient -/
namespace BesselGeneral.Bivariate
open MvPowerSeries Finset
noncomputable section
set_option maxHeartbeats 750000

private def cut (p : Param) (s : Fin 2) (N : ℕ) : Series :=
  ∑ k ∈ range (N+1), (kap p 0 k) • ((X s : Series)^(2*k))

private theorem cut_spec (p : Param) (s : Fin 2) (N : ℕ) (d : Fin 2 →₀ ℕ)
    (h : d s ≤ 2*N) : coeff d (normK p (X s)) = coeff d (cut p s N) := by
  have hh : PowerSeries.HasSubst ((X s : Series)^2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [normK, PowerSeries.coeff_subst hh, cut, map_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := range (N+1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul, K, PowerSeries.coeff_mk, map_smul]
  · intro k hk
    change _ ≠ 0 at hk
    change k ∈ range (N+1)
    rw [mem_range]
    by_contra! hkn
    have hd : d ≠ Finsupp.single s (2*k) := by
      intro he
      rw [he, Finsupp.single_eq_same] at h
      omega
    apply hk
    dsimp only
    rw [← pow_mul, coeff_X_pow, if_neg hd, smul_zero]

private theorem mul_congr_below {F G H L : Series} {d : Fin 2 →₀ ℕ}
    (hf : ∀ e, e ≤ d → coeff e F = coeff e H)
    (hg : ∀ e, e ≤ d → coeff e G = coeff e L) :
    coeff d (F*G) = coeff d (H*L) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun e he => ?_
  have hh := mem_antidiagonal.mp he
  have hl : e.1 ≤ d := hh ▸ le_self_add
  have hr : e.2 ≤ d := hh ▸ le_add_self
  rw [hf _ hl, hg _ hr]

/-- Only the first N+1 terms at each axis can contribute to degree 2N. -/
private theorem numerator_cut (p : Param) {a b N : ℕ} (hab : a+b = 2*N) (F : Series) :
    coeff (idx a b) (normK p Z * normK p W * F) =
      coeff (idx a b) (cut p 0 N * cut p 1 N * F) := by
  refine mul_congr_below (fun d hd => ?_) (fun _ _ => rfl)
  refine mul_congr_below (fun e he => cut_spec p 0 N e ?_) (fun e he => cut_spec p 1 N e ?_)
  · exact ((he.trans hd) 0).trans (by rw [idx_left]; omega)
  · exact ((he.trans hd) 1).trans (by rw [idx_right]; omega)

/-- Shift by a numerator monomial in the product with the reciprocal. -/
def part (p : Param) (a b i j : ℕ) :=
  kap p 0 i * kap p 0 j *
    coeff (idx a b) (monomial (idx (2*i) (2*j)) 1 *
      PowerSeries.subst ((Z+W)^2) ((K p 0)⁻¹))

theorem quotient_double (p : Param) {a b N : ℕ} (hab : a+b = 2*N) :
    coeff (idx a b) (quotient p) =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), part p a b i j := by
  rw [quotient, normK_inv p (by simp [Z,W]), numerator_cut p hab, cut, cut]
  simp only [sum_mul, mul_sum, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, vars, smul_mul_assoc, smul_mul_assoc,
      coeff_smul, coeff_smul, part]
  ring

theorem part_zero (p : Param) {a b N i j : ℕ} (hab : a+b = 2*N) (hij : N < i+j) :
    part p a b i j = 0 := by
  rw [part, coeff_monomial_mul, if_neg (show ¬ idx (2*i) (2*j) ≤ idx a b by
    rw [idx_le]; omega), mul_zero]

theorem part_eval (p : Param) {a b N M i : ℕ} (hab : a+b = 2*N)
    (hM : M ≤ N) (hi : i ≤ M) :
    part p a b i (M-i) =
      ei p (N-M) * (kap p 0 i * kap p 0 (M-i)) *
        (if 2*i ≤ a then ((2*(N-M)).choose (a-2*i) : ℝ) else 0) := by
  rw [part, coeff_monomial_mul]
  by_cases hv : 2*i ≤ a ∧ 2*(M-i) ≤ b
  · rw [if_pos (idx_le.mpr hv), if_pos hv.1, idx_sub,
      coeff_sum_subst _ _ _ (N-M) (by omega), ei]
    ring
  rw [if_neg (mt idx_le.mp hv), mul_zero]
  split
  · rw [Nat.choose_eq_zero_of_lt (show 2*(N-M) < a-2*i by omega)]
    simp
  · rw [mul_zero]

end
end BesselGeneral.Bivariate
