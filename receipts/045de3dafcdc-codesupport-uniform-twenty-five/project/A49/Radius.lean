import A49.Rank25

/-!
# Positive diagonal tests for arbitrary rank-25 codes

An arbitrary computational coordinate is occupied if the corresponding
row of the orthogonal projector is nonzero. A strictly positive scalar
compression of a real diagonal observable forces the code dimension to be
at most the number of occupied positive coordinates.
-/
noncomputable section
namespace A49
open OqpA49 Matrix
open scoped ComplexOrder BigOperators

section Rank
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def selectRows (F : Finset ι) : Matrix ι ι ℂ :=
  diagonal (fun x => if x ∈ F then 1 else 0)

lemma select_dim (F : Finset ι) : imageDim (selectRows F) = F.card := by
  have he : selectRows F * selectRows F = selectRows F := by
    rw [selectRows, diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have h := projection_trace_eq_rank he
  have htr : (selectRows F).trace = (F.card : ℂ) := by
    simp [selectRows]
  rw [htr] at h
  exact Nat.cast_injective (R := ℂ) h.symm

lemma supp_dim (F : Finset ι) (A : Matrix ι ι ℂ)
    (hz : ∀ x ∉ F, ∀ y, A x y = 0) : imageDim A ≤ F.card := by
  have he : selectRows F * A = A := by
    ext i j
    rw [selectRows, diagonal_mul]
    by_cases hi : i ∈ F
    · simp [hi]
    · simp [hi, hz _ hi]
  have ht := dim_mul_left (selectRows F) A
  rwa [he, select_dim] at ht

/-- Inertia inequality restricted to the occupied coordinates. -/
lemma diagonal_test {P : Matrix ι ι ℂ} (hp : P * P = P) (hh : P.IsHermitian)
    (F : Finset ι) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (d : ι → ℝ) (u : ℝ) (hu : 0 < u)
    (hc : P * diagonal (fun x => (d x : ℂ)) * P = (u : ℂ) • P) :
    imageDim P ≤ (F.filter fun x => 0 < d x).card := by
  let D : Matrix ι ι ℂ := diagonal (fun x => (d x : ℂ))
  let N : Matrix ι ι ℂ := diagonal (fun x => (↑(max 0 (-d x)) : ℂ))
  let v := (u : ℂ)⁻¹
  have hn : N.PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    intro x
    exact Complex.zero_le_real.mpr (le_max_left _ _)
  have hv : 0 < v := by
    unfold v
    rw [← Complex.ofReal_inv, Complex.zero_lt_real]; exact inv_pos.mpr hu
  have hn' := hn.conjTranspose_mul_mul_same P
  rw [hh.eq] at hn'
  have hi : (1 + v • (P * N * P)).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hn'.smul hv.le)
  have hi' : ((1-P) + (v • P) * ((D+N) * P)).PosDef := by
    have huv : v * (u:ℂ) = 1 := inv_mul_cancel₀ (Complex.zero_lt_real.mpr hu).ne'
    change P * D * P = (u:ℂ) • P at hc
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, mul_add, add_mul, hc, smul_add,
      smul_smul, huv, one_smul, ← add_assoc, sub_add_cancel]
    exact hi
  have hdim := (dim_posDef hi').trans (rank_add_bound _ _)
  have hD : imageDim ((D+N)*P) ≤ (F.filter fun x => 0 < d x).card := by
    apply supp_dim
    intro x hx y
    simp only [Finset.mem_filter, not_and] at hx
    rw [add_mul]
    simp only [D, N, Matrix.add_apply, diagonal_mul]
    by_cases h : x ∈ F
    · rw [max_eq_right (neg_nonneg.mpr (le_of_not_gt (hx h)))]
      simp
    · simp [hF _ h y]
  have hb := (dim_mul_right (v • P) ((D+N)*P)).trans hD
  have hp' : (1-P)*(1-P) = 1-P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have hsum : imageDim (1-P) + imageDim P = Fintype.card ι := by
    have he := congrArg Matrix.trace (sub_add_cancel (1 : Matrix ι ι ℂ) P)
    rw [Matrix.trace_add, projection_trace_eq_rank hp', projection_trace_eq_rank hp,
      Matrix.trace_one] at he
    exact_mod_cast he
  omega
end Rank

def signBit (b : Bool) : ℝ := if b then -1 else 1

def score (w : Fin 7 → ℝ) (x : QubitIdx 7) : ℝ :=
  1 + ∑ i, w i * signBit (x i)

lemma gate_z (i : Fin 7) (x y : QubitIdx 7) :
    gate i 3 x y = if x = y then (signBit (x i) : ℂ) else 0 := by
  rw [gate, pauliMat_singleAt_apply]
  by_cases h : x = y
  · subst y
    simp only [↓reduceIte]
    cases x i <;> norm_num [signBit, pauli1]
  rw [if_neg h]
  split
  · rename_i he
    have hn : x i ≠ y i := by
      intro h0
      apply h
      rw [← i.insertNth_self_removeNth x, ← i.insertNth_self_removeNth y, h0, he]
    cases hx : x i <;> cases hy : y i <;> simp_all [pauli1]
  · rfl

lemma score_diagonal (w : Fin 7 → ℝ) :
    diagonal (fun x => (score w x : ℂ)) =
      (1 : Op 7) + ∑ i, (w i : ℂ) • gate i 3 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [score, Matrix.sum_apply, gate_z, Complex.ofReal_sum]
  · simp [h, one_apply, Matrix.sum_apply, gate_z]

variable {P : Op 7}

/-- Each coordinate of every one-qubit Bloch vector is less than 1/7 in
absolute value. -/
lemma axis_bound (hp : IsQuantumCode 7 25 P) (i : Fin 7) :
    |response P 25 i 2| < (1:ℝ)/7 := by
  have h := bloch_25 hp i
  change ∑ p, (response P 25 i p)^2 ≤ _ at h
  rw [Fin.sum_univ_three] at h
  apply abs_lt.mpr
  constructor <;> nlinarith [sq_nonneg (response P 25 i 0), sq_nonneg (response P 25 i 1)]

theorem score_test (hp : IsQuantumCode 7 25 P)
    (F : Finset (QubitIdx 7)) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (w : Fin 7 → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    25 ≤ (F.filter fun x => 0 < score w x).card := by
  let u := 1 + ∑ i, w i * response P 25 i 2
  have hu : 0 < u := by
    have hl : (∑ _ : Fin 7, -(1 : ℝ)/7) < ∑ i, w i * response P 25 i 2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have hv : |w i * response P 25 i 2| < (1 : ℝ)/7 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hw i)) (axis_bound hp i)
      simpa only [neg_div] using (abs_lt.mp hv).1
    norm_num at hl
    unfold u
    linarith
  have hc : P * diagonal (fun x => (score w x : ℂ)) * P = (u : ℂ) • P := by
    have hz (i : Fin 7) : P * gate i 3 * P = (response P 25 i 2 : ℂ) • P :=
      (code_detects (n := 6) hp (by decide) i).compression 2
    rw [score_diagonal, mul_add, add_mul, mul_one, hp.idempotent]
    simp only [u, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hz, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_mul,
      smul_smul, add_smul, Finset.sum_smul, one_smul]
  have hr := diagonal_test hp.idempotent hp.hermitian F hF (score w) u hu hc
  have hd : imageDim P = 25 := by
    have ht := hp.trace_eq
    rw [projection_trace_eq_rank hp.idempotent] at ht
    exact_mod_cast ht
  rwa [hd] at hr

end A49
end
