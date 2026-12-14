import ResidueRecovery

/-! Lemma 4 on unit-separated grids, including the factorial lower
bound at every pole and every node. -/
noncomputable section
open Finset Polynomial Lagrange
namespace Trinomial.ResidueRecovery

lemma sep_int (r k : ℕ) (hk : k ∈ range (r+1)) :
    sep r (fun i => (i:ℝ)) k = k.factorial * ((r-k).factorial:ℝ) := by
  have hkr : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
  have hu : (range (r+1)).erase k = range k ∪ Ico (k+1) (r+1) := by
    ext i
    simp only [mem_erase,mem_union,mem_range,mem_Ico]
    omega
  have hd : Disjoint (range k) (Ico (k+1) (r+1)) := by
    rw [disjoint_left]
    intro i hi hj
    rw [mem_range] at hi
    rw [mem_Ico] at hj
    omega
  rw [sep,eval_nodal,abs_prod,hu,prod_union hd,prod_Ico_eq_prod_range,
    show r+1-(k+1) = r-k by omega]
  congr 1
  · rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
      ← prod_range_reflect (fun i => (↑(i+1:ℕ):ℝ))]
    apply prod_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show k-1-i+1 = k-i by omega,Nat.cast_sub (by omega),abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hi.le)
  · rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    rw [abs_of_nonpos] <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

def separated (r : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ i ∈ range (r+1), ∀ j ∈ range (r+1), |(i:ℝ)-j| ≤ |y i-y j|

def gap (r : ℕ) : ℝ := r.factorial / 2^r

lemma gap_pos (r : ℕ) : 0 < gap r := by
  have hf := Nat.factorial_pos r
  unfold gap
  positivity

theorem gap_le (r : ℕ) (x : ℕ → ℝ) (hx : separated r x) {k : ℕ} (hk : k ∈ range (r+1)) :
    gap r ≤ sep r x k := by
  refine le_trans (b:=sep r (fun i => (i:ℝ)) k) ?_ ?_
  · rw [gap,div_le_iff₀ (by positivity),sep_int r k hk]
    have hkr := Nat.le_of_lt_succ (mem_range.mp hk)
    have he : r.factorial ≤ k.factorial * (r-k).factorial * 2^r := by
      calc
        _ = r.choose k * k.factorial * (r-k).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hkr).symm
        _ = k.factorial * (r-k).factorial * r.choose k := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow r k)
    exact_mod_cast he
  · rw [sep,sep,eval_nodal,eval_nodal,abs_prod,abs_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    exact fun j hj => hx k hk j (mem_erase.mp hj).2

lemma ratio_le (r : ℕ) (T C : ℝ) (ht : 0 ≤ T) (h : T ≤ C*r) :
    T^r / gap r ≤ (2*Real.exp 1*C)^r := by
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos _
  have he := Real.pow_div_factorial_le_exp (r:ℝ) (by positivity) r
  rw [div_le_iff₀ hf,← show (r:ℝ)*1 = r by ring,Real.exp_nat_mul,mul_one] at he
  have hC : 0 ≤ C ∨ r = 0 := by
    by_cases hr : r = 0
    · exact Or.inr hr
    · exact Or.inl (nonneg_of_mul_nonneg_left (ht.trans h) (by positivity : (0:ℝ) < r))
  rcases hC with hC|rfl
  · rw [gap,div_div_eq_mul_div,div_le_iff₀ hf]
    calc
      _ ≤ (C*r)^r * 2^r := by gcongr
      _ = C^r * ((r:ℝ)^r) * 2^r := by rw [mul_pow]
      _ ≤ C^r * (Real.exp 1^r * r.factorial) * 2^r := by gcongr
      _ = _ := by rw [mul_pow,mul_pow];ring
  · simp [gap]

theorem recover_grid (r : ℕ) (x y c : ℕ → ℝ) (T C E : ℝ)
    (hx : separated r x) (hy : separated r y)
    (hd : ∀ i ∈ range (r+1), ∀ j ∈ range (r+1), x i ≠ y j ∧ |x i - y j| ≤ T)
    (h : T ≤ C*r)
    (he : ∀ i ∈ range (r+1), |frac r y c (x i)| ≤ E)
    {k : ℕ} (hk : k ∈ range (r+1)) :
    |c k| ≤ ((r:ℝ)+1)*E*T*((2*Real.exp 1*C)^r)^2 := by
  have ht : 0 ≤ T := (abs_nonneg _).trans (hd k hk k hk).2
  have he0 : 0 ≤ E := (abs_nonneg _).trans (he k hk)
  have hgap := gap_pos r
  apply (recover r x y c (gap r) (gap r) T E hgap hgap
    (fun _ hi => gap_le r x hx hi) (fun _ hi => gap_le r y hy hi) hd he hk).trans
  calc
    _ = ((r:ℝ)+1)*E*T*(T^r/gap r)^2 := by rw [pow_succ]; simp only [div_eq_mul_inv];ring
    _ ≤ _ := by gcongr;exact ratio_le r T C ht h

#print axioms gap_le
#print axioms recover_grid
end Trinomial.ResidueRecovery
