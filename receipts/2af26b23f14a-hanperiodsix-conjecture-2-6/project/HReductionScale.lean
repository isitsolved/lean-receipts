import HReductionBasis
import HParity
import Mathlib.Data.ZMod.Basic

/-! Splitting off the two initial rows and dividing every subsequent row by two. -/
namespace Han.Reduction
open Matrix Polynomial
noncomputable section

def polys (u : ℕ → ℤ[X]) {n : ℕ} : Fin 2 ⊕ Fin n → ℤ[X]
  | .inl i => X ^ i.val
  | .inr i => van (u i.val)

def scaled (g : ℕ → ℤ) (u : ℕ → ℤ[X]) (n : ℕ) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ :=
  Matrix.of fun i j =>
    let a := fm g (polys u i * polys u j)
    match i with
    | .inl _ => a
    | .inr _ => a / 2

theorem fm_mod {g h : ℕ → ℤ} (hc : ∀ k, 16 ∣ h k - g k) (p : ℤ[X]) :
    16 ∣ fm h p - fm g p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add]
    omega
  | monomial n c =>
    simp only [fm, mom_monomial]
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (hc (n+1)) c

private theorem det_mod_eight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (h : ∀ i j, 8 ∣ B i j - A i j) :
    8 ∣ B.det - A.det := by
  let f := Int.castRingHom (ZMod 8)
  have h' : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) 8).mpr (h i j)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub A.det B.det 8).mp
  change f A.det = f B.det
  rw [f.map_det, f.map_det, h']

theorem scaled_mod {g h : ℕ → ℤ} (hc : ∀ k, 16 ∣ h k - g k)
    (u : ℕ → ℤ[X]) (n : ℕ) :
    8 ∣ (scaled g u n).det - (scaled h u n).det := by
  refine det_mod_eight _ _ ?_
  intro i j
  have hj := fm_mod hc (polys u i * polys u j)
  cases i <;> simp only [scaled, of_apply] <;> omega

private theorem poly_det (h : ℕ → ℤ) (u : ℕ → ℤ[X])
    (hm : ∀ i, (u i).Monic) (hd : ∀ i, (u i).natDegree = i) (n : ℕ) :
    (Matrix.of (fun i j : Fin 2 ⊕ Fin n => fm h (polys u i * polys u j))).det =
      (Matrix.of (fun i j : Fin (n+2) => h (i.val+j.val+1))).det := by
  let r : Fin 2 ⊕ Fin n ≃ Fin (n+2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  have mono : (X ^ 2 - 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_sub_C (1 : ℤ) (n := 2) (by decide))
  have deg : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by
    simpa using (natDegree_X_pow_sub_C (r := (1:ℤ)) (n := 2))
  have h1 (i : Fin 2 ⊕ Fin n) : (polys u i).Monic := by
    cases i with
    | inl i => exact monic_X_pow _
    | inr i => exact mono.mul (hm i.val)
  have h2 (i : Fin 2 ⊕ Fin n) : (polys u i).natDegree = (r i).val := by
    cases i with
    | inl i =>
      change (X ^ i.val : ℤ[X]).natDegree = i.val
      rw [natDegree_X_pow]
    | inr i =>
      change ((X ^ 2 - 1) * u i.val).natDegree = 2 + i.val
      rw [mono.natDegree_mul (hm i.val), deg, hd]
  rw [basis_det (fm h) r _ h1 h2]
  simp only [fm_X_pow]

theorem scaled_det (g h : ℕ → ℤ) (hg : Model g) (hc : ∀ k, 16 ∣ h k - g k)
    (u : ℕ → ℤ[X]) (hm : ∀ i, (u i).Monic) (hd : ∀ i, (u i).natDegree = i) (n : ℕ) :
    (Matrix.of (fun i j : Fin (n+2) => h (i.val+j.val+1))).det =
      2 ^ n * (scaled h u n).det := by
  let weights : Fin 2 ⊕ Fin n → ℤ := Sum.elim (fun _ => 1) (fun _ => 2)
  have hprod : (∏ i, weights i) = 2 ^ n := by
    simp [weights, Fintype.prod_sum_type]
  have hf : (Matrix.of (fun i j : Fin 2 ⊕ Fin n => fm h (polys u i * polys u j))) =
      Matrix.of fun i j => weights i * (scaled h u n) i j := by
    ext i j
    cases i with
    | inl i => simp [scaled, weights]
    | inr i =>
      have he := fm_van_mul_even g hg (u i.val) (polys u j)
      have hm' := fm_mod hc (van (u i.val) * polys u j)
      change fm h (van (u i.val) * polys u j) =
        2 * (fm h (van (u i.val) * polys u j) / 2)
      omega
  rw [← poly_det h u hm hd n, hf, det_mul_column, hprod]

end
end Han.Reduction
