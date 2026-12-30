import HBase
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic

/-! Coefficients of the binary Mahler product, defined by finite truncations. -/
namespace Han
open Polynomial
noncomputable section

/-- The first m factors of the product, starting at exponent one. -/
def truncProd (ρ : ℤ[X]) (m : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.range m, ρ.comp (X ^ (2 ^ k))

/-- Coefficient n of the product. Every later factor is invisible through degree n. -/
def mahler (ρ : ℤ[X]) (n : ℕ) : ℤ := (truncProd ρ (n+1)).coeff n

theorem truncProd_expand (ρ : ℤ[X]) (m : ℕ) :
    truncProd ρ m = ∏ k ∈ Finset.range m, expand ℤ (2 ^ k) ρ := rfl

theorem truncProd_succ (ρ : ℤ[X]) (m : ℕ) :
    truncProd ρ (m+1) = ρ * expand ℤ 2 (truncProd ρ m) := by
  rw [truncProd_expand, Finset.prod_range_succ', truncProd_expand, map_prod, mul_comm ρ]
  simp only [pow_zero, expand_one, pow_succ', expand_expand]

theorem invisible_factor (ρ p : ℤ[X]) (h0 : ρ.coeff 0 = 1) {n d : ℕ} (hd : n < d) :
    (p * expand ℤ d ρ).coeff n = p.coeff n := by
  have hd' : 0 < d := Nat.zero_le _ |>.trans_lt hd
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [coeff_expand hd', h0]
  · rintro ⟨i,j⟩ hij hne
    have e : i + j = n := Finset.mem_antidiagonal.mp hij
    have hj : j ≠ 0 := by
      intro h
      apply hne
      simp [h, show i = n by omega]
    have nd : ¬ d ∣ j := fun hh => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hh
      omega
    simp [coeff_expand hd', nd]
  · simp

/-- After any number of factors exceeding n, the coefficient at n has stabilized. -/
theorem mahler_stable (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) (n m : ℕ) (hm : n < m) :
    (truncProd ρ m).coeff n = mahler ρ n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [truncProd_expand, Finset.prod_range_succ, ← truncProd_expand,
        invisible_factor ρ _ h0 (show n < 2^m from lt_trans hm (Nat.lt_two_pow_self)), ih]

theorem mahler_zero (ρ : ℤ[X]) : mahler ρ 0 = ρ.coeff 0 := by
  simp [mahler, truncProd]

theorem standard_const : (1 - 2 * X - X^2 : ℤ[X]).coeff 0 = 1 := by simp

private theorem odd_expand (p : ℤ[X]) (k : ℕ) :
    (expand ℤ 2 p).coeff (2*k+1) = 0 := by
  rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)]

private theorem model_trunc_even (p : ℤ[X]) (k : ℕ) :
    ((1 - 2*X - X^2) * expand ℤ 2 p).coeff (2*(k+1)) =
      p.coeff (k+1) - p.coeff k := by
  rw [sub_mul, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_sub, coeff_ofNat_mul,
      coeff_expand_mul' (by decide : 0 < 2), show 2*(k+1) = 2*k+1+1 by omega, coeff_X_mul,
      odd_expand, show 2*k+1+1 = 2*k+2 by omega, coeff_X_pow_mul,
      coeff_expand_mul' (by decide : 0 < 2)]
  ring

private theorem model_trunc_odd (p : ℤ[X]) (k : ℕ) :
    ((1 - 2*X - X^2) * expand ℤ 2 p).coeff (2*k+1) = -2 * p.coeff k := by
  rw [sub_mul, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_sub, coeff_ofNat_mul,
    odd_expand, coeff_X_mul, coeff_expand_mul' (by decide : 0 < 2), coeff_X_pow_mul']
  have h : (if 2 ≤ 2*k+1 then (expand ℤ 2 p).coeff (2*k+1-2) else 0) = 0 := by
    split
    · rw [show 2*k+1-2 = 2*(k-1)+1 by omega, odd_expand]
    · rfl
  rw [h]
  ring

theorem mahler_model : Model (mahler (1 - 2*X - X^2)) := by
  refine ⟨(mahler_zero _).trans standard_const, ?_, ?_⟩
  · intro k
    cases k with
    | zero => simp [prev]
    | succ k =>
      rw [← mahler_stable _ standard_const (2*(k+1)) (2*k+3+1) (by omega),
        truncProd_succ, model_trunc_even,
        mahler_stable _ standard_const (k+1) (2*k+3) (by omega),
        mahler_stable _ standard_const k (2*k+3) (by omega)]
      simp [prev]
  · intro k
    rw [← mahler_stable _ standard_const (2*k+1) (2*k+2+1) (by omega), truncProd_succ,
       model_trunc_odd, mahler_stable _ standard_const k (2*k+2) (by omega)]

theorem Model.unique {g h : ℕ → ℤ} (hg : Model g) (hh : Model h) : g = h := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, hg.zero, hh.zero]
    have hi := ih (n/2) (by omega)
    by_cases he : n%2 = 0
    · have hj := ih (n/2-1) (by omega)
      conv_lhs => rw [show n = 2*(n/2) by omega, hg.even]
      conv_rhs => rw [show n = 2*(n/2) by omega, hh.even]
      simp [prev, hi, hj]
    · conv_lhs => rw [show n = 2*(n/2)+1 by omega, hg.odd]
      conv_rhs => rw [show n = 2*(n/2)+1 by omega, hh.odd]
      rw [hi]

theorem mahler_mod (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, (16 : ℤ) ∣ ρ.coeff k - ((1-2*X-X^2 : ℤ[X]).coeff k))
    (g : ℕ → ℤ) (hg : Model g) (k : ℕ) : 16 ∣ mahler ρ k - g k := by
  let r : ℤ[X] := 1-2*X-X^2
  let f := Int.castRingHom (ZMod 16)
  have hmap : r.map f = ρ.map f := by
    ext i
    rw [coeff_map, coeff_map]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 16).mpr (hc i)
  have hprod (m : ℕ) : (truncProd r m).map f = (truncProd ρ m).map f := by
    simp only [truncProd, Polynomial.map_prod, map_comp, hmap]
  rw [hg.unique mahler_model, ← mahler_stable ρ h0 k (k+2) (by omega),
    ← mahler_stable r standard_const k (k+2) (by omega)]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 16).mp
  have he := congrArg (fun q : (ZMod 16)[X] => q.coeff k) (hprod (k+2))
  simp only [coeff_map] at he
  exact he

end
end Han
