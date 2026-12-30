import HMatrixAdj
import HMatrixExact

/-!
Integer Schur reduction. At a nonsingular section modulo two the rectangular
off-diagonal block is even. In the cleared Schur complement its correction
is divisible by four, and the diagonal correction is divisible by eight.
-/
namespace Han.Border
open Matrix

private theorem sum_even {s : ℕ} (F : Fin s → Fin s → ℤ)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, 2 ∣ F i i) :
    2 ∣ ∑ i, ∑ j, F i j := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := ih (fun i j => F i.succ j.succ)
      (fun i j => hs i.succ j.succ) (fun i => hd i.succ)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (fun j => F (Fin.succ _) j)]
    rw [Finset.sum_add_distrib]
    have e : (∑ i : Fin s, F i.succ 0) = ∑ i : Fin s, F 0 i.succ :=
      Finset.sum_congr rfl fun i _ => hs i.succ 0
    rw [e]
    rw [add_assoc, ← add_assoc (∑ i : Fin s, F 0 i.succ), ← two_mul]
    exact dvd_add (hd 0) (dvd_add (dvd_mul_right _ _) h)

private theorem quad_even {s n : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, 2 ∣ A i i)
    (Y : Matrix (Fin s) (Fin n) ℤ) (k : Fin n) :
    2 ∣ (Yᵀ * A * Y) k k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  apply sum_even
  · intro i j
    rw [hs j i]
    ring
  · intro i
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd i) _) _

private theorem correction_even {s n : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, 2 ∣ A i i)
    (ho : Exact 0 A.det) (Y : Matrix (Fin s) (Fin n) ℤ) (k : Fin n) :
    2 ∣ (Yᵀ * A.adjugate * Y) k k := by
  have hA : Aᵀ = A := Matrix.ext fun i j => hs j i
  have h := quad_even A hs hd (A.adjugate * Y) k
  have eq : ((A.adjugate * Y)ᵀ * A * (A.adjugate * Y)) =
      A.det • (Yᵀ * A.adjugate * Y) := by
    rw [transpose_mul, adjugate_transpose, hA, Matrix.mul_assoc Yᵀ,
      adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_assoc Yᵀ]
  rw [eq, Matrix.smul_apply, smul_eq_mul] at h
  by_contra h'
  exact Exact.zero_iff.mp ((Exact.odd_mul ho).mpr (Exact.zero_iff.mpr h')) h

/-- Properties of the reduced tail, stated before computing its determinant. -/
structure Preserves {n : ℕ} (D K : Matrix (Fin n) (Fin n) ℤ) : Prop where
  symm : ∀ i j, K i j = K j i
  even : ∀ i j, 2 ∣ D i j → 2 ∣ K i j
  low : ∀ e : ℕ, e ≤ 1 → ∀ i j, Exact e (D i j) → Exact e (K i j)
  two : ∀ i, Exact 2 (D i i) → Exact 2 (K i i)

theorem reduce {s n : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (B : Matrix (Fin s) (Fin n) ℤ) (D : Matrix (Fin n) (Fin n) ℤ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, 2 ∣ A i i)
    (hs' : ∀ i j, D i j = D j i)
    (ho : Exact 0 A.det) (hB : ∀ i j, 2 ∣ B i j) :
    ∃ K, Preserves D K ∧ ∀ e, Exact e K.det → Exact e (fromBlocks A B Bᵀ D).det := by
  choose y hy using hB
  let Y := Matrix.of y
  have eB : B = (2 : ℤ) • Y := Matrix.ext fun i j => hy i j
  let R := Yᵀ * A.adjugate * Y
  let K := A.det • D - (4 : ℤ) • R
  have kval (i j : Fin n) : K i j = A.det * D i j - 4 * R i j := rfl
  have hA : Aᵀ = A := Matrix.ext fun i j => hs j i
  have hR : Rᵀ = R := by
    unfold R
    rw [transpose_mul, transpose_mul, adjugate_transpose, hA, transpose_transpose,
        Matrix.mul_assoc]
  refine ⟨K, ?_, ?_⟩
  · constructor
    · intro i j
      have hsR : R i j = R j i := congrArg (fun M => M j i) hR
      rw [kval,kval,hs' i j,hsR]
    · intro i j h
      rw [kval]
      have h₀ := dvd_mul_of_dvd_right h A.det
      omega
    · intro e he i j h
      have h' := (Exact.odd_mul ho).mpr h
      apply h'.change
      rw [kval, sub_sub_cancel]
      have q : e = 0 ∨ e = 1 := by omega
      rcases q with rfl|rfl <;> norm_num
      omega
    · intro i h
      have h' := (Exact.odd_mul ho).mpr h
      apply h'.change
      rw [kval, sub_sub_cancel]
      have r : 2 ∣ R i i := correction_even A hs hd ho Y i
      change 8 ∣ 4 * R i i
      omega
  · intro e h
    have hK : A.det • D - Bᵀ * A.adjugate * B = K := by
      rw [eB,transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rfl
    apply (Exact.odd_mul (ho.pow_odd (Fintype.card (Fin n)))).mp
    rw [block_adj_det,hK]
    exact (Exact.odd_mul ho).mpr h

end Han.Border
