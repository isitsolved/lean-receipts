import FourierTrace

/-! §5. Estimate (9) with explicit constants from the square-root
bound (1). The tail is majorized by a telescoping series. -/
noncomputable section
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
open Finset Filter

namespace Trinomial.FourierTrace

private def H (m : ℕ) : ℝ := ∑ j ∈ range (m+1), 1/(j:ℝ)

private lemma Hmono {n m : ℕ} (h : n ≤ m) : H n ≤ H m :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n+1 ≤ m+1))
    (by intros; positivity)

private lemma harmonic (m : ℕ) (hm : 0 < m) : H m ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [H,sum_range_succ]
  | succ m hm ih =>
    have h : 0 < (m:ℝ) := by exact_mod_cast hm
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos h hp)
    rw [Real.log_div h.ne' hp.ne'] at hl
    have he : (m:ℝ)/(m+1)-1 = -(1/(m+1)) := by field_simp; ring
    rw [he] at hl
    rw [H,sum_range_succ,Nat.cast_add,Nat.cast_one]
    unfold H at ih
    linarith

private lemma centered (n : ℕ) :
    ∑ j ∈ range (2*n+1), 1/|(n:ℝ)-j| = H n + H n := by
  rw [show 2*n+1 = n+(n+1) by omega,sum_range_add]
  congr 1
  · rw [H,sum_range_succ',Nat.cast_zero,div_zero,add_zero]
    rw [← sum_range_reflect (fun j => 1/((j+1:ℕ):ℝ)) n]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le : (j:ℝ) ≤ n)),
      show n-1-j+1 = n-j by omega,Nat.cast_sub h.le]
  · apply sum_congr rfl
    intro j _
    rw [Nat.cast_add,sub_add_cancel_left,abs_neg,abs_of_nonneg (by positivity)]

private lemma translated (n : ℕ) :
    ∑ j ∈ range (2*n+1), 1/((n:ℝ)+j) ≤ H (3*n) := by
  rw [H,show 3*n+1 = n+(2*n+1) by omega,sum_range_add _ n (2*n+1)]
  simp only [Nat.cast_add]
  apply le_add_of_nonneg_left
  apply sum_nonneg
  intros
  positivity

private def major (n j : ℕ) : ℝ :=
  1/|(n:ℝ)-j| + 1/((n:ℝ)+j) + 1/(j:ℝ)

private lemma near_major (n j : ℕ) : |weight n j| ≤ major n j := by
  rw [weight,kernel,kernel,Int.cast_natCast,Int.cast_neg,Int.cast_natCast,
    sub_neg_eq_add,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+j)]
  have h (x : ℝ) (hx : 0 ≤ x) : 1/(2*x) ≤ 1/x := by
    rw [div_mul_eq_div_mul_one_div]
    linarith [show 0 ≤ 1/x by positivity]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 1/(2*|(n:ℝ)-j|) + 1/(2*((n:ℝ)+j))),
      abs_of_nonneg (by positivity : 0 ≤ 1/(j:ℝ))]
  unfold major
  exact add_le_add (add_le_add (h _ (abs_nonneg _)) (h ((n:ℝ)+j) (by positivity))) le_rfl

private lemma near_sum (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range (2*n+1), major n j ≤ 4*(1 + Real.log (3*n)) := by
  unfold major
  rw [sum_add_distrib,sum_add_distrib,centered]
  have h3 := harmonic (3*n) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h3
  have h2 := Hmono (show 2*n ≤ 3*n by omega)
  change (H n + H n + _) + H (2*n) ≤ _
  linarith [translated n,Hmono (show n ≤ 3*n by omega)]

private lemma tail_major (n j : ℕ) (hn : 0 < n) (hj : 2*n < j) :
    |weight n j| * Real.sqrt j ≤
      (4 * Real.sqrt n * n) * (1/(j:ℝ) - 1/(j+1:ℝ)) := by
  rw [weight_tail n j (by omega)]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (2:ℝ)*n < j := by exact_mod_cast hj
  have h : 0 < (j:ℝ) := by linarith
  have hd : 0 < (j:ℝ)^2 - (n:ℝ)^2 := by nlinarith
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hnj : Real.sqrt n ≤ Real.sqrt j := Real.sqrt_le_sqrt (by linarith)
  have hu' : Real.sqrt n * Real.sqrt j ≤ j := by
    nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg (j:ℝ)]
  have hden : (j:ℝ)*(j+1) ≤ 4*((j:ℝ)^2 - (n:ℝ)^2) := by nlinarith
  rw [abs_of_pos (by positivity)]
  have h1 : Real.sqrt n * Real.sqrt j * (j+1) ≤ 4*((j:ℝ)^2 - (n:ℝ)^2) :=
    (mul_le_mul_of_nonneg_right hu' (by positivity)).trans hden
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sqrt n)
  field_simp
  nlinarith only [h2,congrArg (fun x : ℝ => x * Real.sqrt j * (j+1))
    (Real.sq_sqrt hp.le)]

private lemma near_bound (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range (2*n+1), |weight n j| * Real.sqrt j ≤
      2 * Real.sqrt n * (4*(1 + Real.log (3*n))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (near_sum n hn) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have h : (j:ℝ) ≤ 2*n := by exact_mod_cast (show j ≤ 2*n from Nat.le_of_lt_succ (mem_range.mp hj))
  have hs : Real.sqrt j ≤ 2 * Real.sqrt n :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]⟩
  rw [mul_comm]
  exact mul_le_mul hs (near_major n j) (abs_nonneg _) (by positivity)

private lemma tail_bound (n m : ℕ) (hn : 0 < n) :
    ∑ j ∈ range m, |weight n (2*n+1+j)| * Real.sqrt (2*n+1+j : ℕ) ≤
      4 * Real.sqrt n := by
  let f (i : ℕ) := 1 / ((2*n+1+i : ℕ):ℝ)
  calc
    _ ≤ ∑ j ∈ range m, (4 * Real.sqrt n * n) * (f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      simpa only [f,Nat.cast_add,Nat.cast_one,add_assoc] using
        tail_major n (2*n+1+j) hn (by omega)
    _ = (4 * Real.sqrt n * n) * (f 0 - f m) := by rw [←mul_sum,sum_range_sub']
    _ ≤ (4 * Real.sqrt n * n) * f 0 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold f; positivity)) (by positivity)
    _ ≤ _ := by
      unfold f
      rw [Nat.add_zero, mul_assoc]
      apply mul_le_of_le_one_right (by positivity)
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (show n ≤ 2*n+1 by omega)

/-- The absolute convergence needed for (9) was proved in kernel_remainder.
This explicit estimate uses only (1) and no lower bound on the radii. -/
theorem weighted_sum_bound {T : ℕ → ℝ} {K b : ℝ} {n : ℕ} (hn : 0 < n)
    (hK : 0 ≤ K) (ht : ∀ j : ℕ, |T j| ≤ K * Real.sqrt j)
    (hs : HasSum (fun j => weight n j * T j) b) :
    |b| ≤ K * Real.sqrt n * (12 + 8 * Real.log (3*n)) := by
  refine le_of_tendsto hs.tendsto_sum_nat.abs ?_
  filter_upwards [eventually_ge_atTop (2*n+1)] with m hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (2*n+1+r), K * (|weight n j| * Real.sqrt j) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,mul_left_comm K]
      exact mul_le_mul_of_nonneg_left (ht j) (abs_nonneg _)
    _ = K * (∑ j ∈ range (2*n+1), |weight n j| * Real.sqrt j +
      ∑ j ∈ range r, |weight n (2*n+1+j)| * Real.sqrt (2*n+1+j : ℕ)) := by
      rw [←mul_sum,sum_range_add]
    _ ≤ K * (2 * Real.sqrt n * (4*(1 + Real.log (3*n))) + 4*Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (add_le_add (near_bound n hn) (tail_bound n r hn)) hK
    _ = _ := by ring

theorem formula9 {p N k n : ℕ} {s : ℤ} {A : ℤ[X]} {K : ℝ}
    (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (hK : 0 ≤ K)
    (h1 : ∀ j : ℕ, |reciprocalTrace (cpoly A).roots j| ≤ K * Real.sqrt j) :
    |convolution (reciprocalTrace (cpoly A).roots) n + offset A| ≤
      K * Real.sqrt n * (12 + 8 * Real.log (3*n)) :=
  weighted_sum_bound hn hK h1 (kernel_remainder hr ha n)

#print axioms formula9
end Trinomial.FourierTrace
