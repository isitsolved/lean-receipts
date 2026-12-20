import OqpA49.PauliAlgebra

/-!
# Subcodes of arbitrary distance-two codes

Delete one unit vector by compressing a diagonal matrix unit. All scalar
compressions are inherited, even when the scalars are nonzero. Iterating
shows why the upper bound in A49 reduces to a single dimension.
-/

namespace OqpA49
open scoped Matrix

/-- Eliminate a prescribed occupied coordinate. -/
theorem delete_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hh : P.IsHermitian) (hp : P * P = P)
    (i : ι) (hi : P i i ≠ 0) :
    ∃ Q : Matrix ι ι ℂ, Q.IsHermitian ∧ Q * Q = Q ∧
      Q.trace = P.trace - 1 ∧ Q * P = Q ∧ P * Q = Q ∧ Q i i = 0 := by
  let E : Matrix ι ι ℂ := Matrix.single i i (P i i)⁻¹
  have hs : star (P i i) = P i i := by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun M => M i i) hh.eq
  have he : Eᴴ = E := by simp [E, Matrix.conjTranspose_single, hs]
  have hepe : E * P * E = E := by
    simp only [E, Matrix.single_mul_mul_single, inv_mul_cancel₀ hi, one_mul]
  have het : (E * P).trace = 1 := by
    rw [show E = Matrix.single i i (P i i)⁻¹ from rfl, Matrix.trace_single_mul, smul_eq_mul, inv_mul_cancel₀ hi]
  let R := P * E * P
  have hr : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, hh.eq, he, Matrix.mul_assoc]
  have hrp : R * P = R := by rw [show R = P * E * P from rfl, Matrix.mul_assoc, hp]
  have hpr : P * R = R := by simp only [R, ← Matrix.mul_assoc, hp]
  have hrr : R * R = R := by
    calc
      R * R = R * P * E * P := by simp only [R, Matrix.mul_assoc]
      _ = R * E * P := by rw [hrp]
      _ = P * (E * P * E) * P := by simp only [R, Matrix.mul_assoc]
      _ = R := by rw [hepe]
  have hrt : R.trace = 1 := by
    rw [show R = P * E * P from rfl, Matrix.trace_mul_cycle, hp, Matrix.trace_mul_comm, het]
  refine ⟨P - R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (P - R)ᴴ = P - R
    rw [Matrix.conjTranspose_sub, hh.eq, hr]
  · rw [sub_mul, mul_sub, mul_sub, hp, hpr, hrp, hrr, sub_self, sub_zero]
  · rw [Matrix.trace_sub, hrt]
  · rw [sub_mul, hp, hrp]
  · rw [mul_sub, hp, hpr]
  · have hEQ : E * (P - R) = 0 := by
      rw [mul_sub, show R = P * E * P from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hepe, sub_self]
    have hz := congrArg (fun M => M i i) hEQ
    simp only [E, Matrix.single_mul_apply_same, Matrix.zero_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hi)

/-- A nonzero projection has a one-dimensional subprojection. -/
theorem delete_one_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hh : P.IsHermitian) (hp : P * P = P)
    (ht : P.trace ≠ 0) :
    ∃ Q : Matrix ι ι ℂ, Q.IsHermitian ∧ Q * Q = Q ∧
      Q.trace = P.trace - 1 ∧ Q * P = Q ∧ P * Q = Q := by
  obtain ⟨i, hi⟩ : ∃ i : ι, P i i ≠ 0 := by
    by_contra! h
    apply ht
    exact Finset.sum_eq_zero fun i _ => h i
  obtain ⟨Q,hq,hp',htr,h1,h2,_⟩ := delete_at hh hp i hi
  exact ⟨Q,hq,hp',htr,h1,h2⟩

/-- Distance two passes to a subcode of codimension one. -/
theorem ExistsQuantumCode.pred {n K : ℕ} (h : ExistsQuantumCode n (K + 1)) :
    ExistsQuantumCode n K := by
  obtain ⟨P, hP⟩ := h
  have ht : P.trace ≠ 0 := by rw [hP.trace_eq]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  obtain ⟨Q, hh, hp, htr, hqp, hpq⟩ :=
    delete_one_projection hP.hermitian hP.idempotent ht
  refine ⟨Q, hh, hp, ?_, ?_⟩
  · rw [htr, hP.trace_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · intro s hs
    obtain ⟨c, hc⟩ := hP.kl s hs
    refine ⟨c, ?_⟩
    calc
      Q * pauliMat s * Q = Q * P * pauliMat s * (P * Q) := by rw [hqp, hpq]
      _ = Q * (P * pauliMat s * P) * Q := by simp only [Matrix.mul_assoc]
      _ = c • Q := by rw [hc, Matrix.mul_smul, hqp, Matrix.smul_mul, hp]

theorem ExistsQuantumCode.mono {n K L : ℕ} (h : ExistsQuantumCode n K)
    (hle : L ≤ K) : ExistsQuantumCode n L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- Sharp dimension 24 is equivalent to the exclusion of rank 25. -/
theorem upper_bound_iff_no_25 :
    (∀ K, ExistsQuantumCode 7 K → K ≤ 24) ↔ ¬ExistsQuantumCode 7 25 := by
  constructor
  · intro h h25
    exact (by decide : ¬(25 ≤ 24)) (h 25 h25)
  · intro h K hK
    by_contra! hgt
    exact h (hK.mono (by omega))

end OqpA49
