import HDet
import Mathlib.Algebra.Polynomial.Div

/-! A perturbation of the leading multiplier that changes a single Hankel entry. -/
namespace Han
open Polynomial Matrix
noncomputable section

private theorem expand_div {d : ℕ} {P Q : ℤ[X]} (h : X^d ∣ Q-P) :
    X^(2*d) ∣ expand ℤ 2 Q - expand ℤ 2 P := by
  obtain ⟨p,hp⟩ := h
  rw [← map_sub, hp, map_mul, map_pow, expand_X, ← pow_mul]
  exact dvd_mul_right _ _

private theorem trunc_div (ρ : ℤ[X]) (d m : ℕ) :
    X^d ∣ truncProd (ρ + 8 * X^d) m - truncProd ρ m := by
  induction m with
  | zero => simp [truncProd]
  | succ m ih =>
    rw [truncProd_succ, truncProd_succ]
    have hd : (X : ℤ[X]) ^ d ∣ X ^ (2 * d) := pow_dvd_pow _ (by omega)
    have he := hd.trans (expand_div ih)
    rw [add_mul, add_sub_right_comm, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_right he _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

private theorem trunc_const (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) (m : ℕ) :
    (truncProd ρ m).coeff 0 = 1 := by
  cases m with
  | zero => simp [truncProd]
  | succ m => rw [mahler_stable ρ h0 0 (m+1) (by omega), mahler_zero, h0]

/-- Up to and including d, only coefficient d changes. -/
theorem mahler_perturb (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) (d : ℕ) (hd : 0 < d)
    (k : ℕ) (hk : k ≤ d) :
    mahler (ρ + 8 * X^d) k = mahler ρ k + (if k = d then 8 else 0) := by
  let q : ℤ[X] := ρ + 8 * X^d
  have hq : q.coeff 0 = 1 := by
    simp [q, h0, coeff_X_pow, ne_of_lt hd]
  have h₁ : X^(2*d) ∣ ρ * (expand ℤ 2 (truncProd q k) - expand ℤ 2 (truncProd ρ k)) :=
    dvd_mul_of_dvd_right (expand_div (trunc_div ρ d k)) ρ
  have h₂ := X_pow_dvd_iff.mp h₁ k (by omega)
  rw [mul_sub, coeff_sub, sub_eq_zero] at h₂
  have h₃ : (8 * (X^d) * expand ℤ 2 (truncProd q k)).coeff k =
      (if k = d then 8 else 0) := by
    rw [mul_assoc, coeff_ofNat_mul, coeff_X_pow_mul']
    by_cases hkd : k = d
    · rw [hkd, if_pos (le_refl _), if_pos rfl, Nat.sub_self, coeff_expand (by decide : 0 < 2)]
      simp [trunc_const q hq]
    · rw [if_neg (by omega : ¬ d ≤ k), if_neg hkd, mul_zero]
  rw [mahler, mahler, truncProd_succ, truncProd_succ, add_mul, coeff_add, h₂, h₃]

private theorem last_corner {m : ℕ}
    (A B : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (h : ∀ (i : Fin m) (j : Fin (m+1)), B i.castSucc j = A i.castSucc j)
    (h' : ∀ i : Fin m, B (Fin.last m) i.castSucc = A (Fin.last m) i.castSucc)
    (h'' : B (Fin.last m) (Fin.last m) = A (Fin.last m) (Fin.last m) + 8) :
    B.det = A.det + 8 * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  have hsub (j : Fin (m+1)) : B.submatrix Fin.castSucc j.succAbove =
      A.submatrix Fin.castSucc j.succAbove := Matrix.ext fun i k => h i (j.succAbove k)
  rw [det_succ_row B (Fin.last m), det_succ_row A (Fin.last m)]
  simp_rw [Fin.succAbove_last, hsub]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp_rw [h', h'', Fin.succAbove_last, Fin.val_last]
  have hp : (-1:ℤ) ^ (m + m) = 1 := by
    rw [pow_add, ← mul_pow]
    simp
  rw [hp]
  ring

/-- Perturbing at the last visible coefficient affects only the lower-right corner.
The cofactor is the preceding leading principal determinant. -/
theorem hankel_perturb (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) (n : ℕ) :
    hankel (ρ + 8 * X^(2*n+3)) (n+2) = hankel ρ (n+2) + 8 * hankel ρ (n+1) := by
  unfold hankel
  apply last_corner (m := n+1)
  · intro i j
    rw [of_apply, of_apply, Fin.val_castSucc,
      mahler_perturb _ h0 _ (by omega) _ (by omega), if_neg (by omega), add_zero]
  · intro i
    rw [of_apply, of_apply, Fin.val_castSucc, Fin.val_last,
      mahler_perturb _ h0 _ (by omega) _ (by omega), if_neg (by omega), add_zero]
  · rw [of_apply, of_apply, Fin.val_last,
      mahler_perturb _ h0 _ (by omega) _ (by omega), if_pos (by omega)]

end
end Han
