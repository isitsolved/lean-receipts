import PeriodTwelve

/-! §10. Newton interpolation with a common denominator on each
arithmetic progression. The polynomial itself is stored after clearing
12^h h!, so that its coefficients are integers. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.PeriodTwelve

def den (h : ℕ) : ℕ := 12^h * h.factorial

lemma den_step (h : ℕ) : den (h+1) = 12*(h+1)*den h := by
  simp only [den,pow_succ,Nat.factorial_succ]
  ring

lemma den_div {k h : ℕ} (hk : k ≤ h) : den h / den k * den k = den h :=
  Nat.div_mul_cancel (mul_dvd_mul (pow_dvd_pow 12 hk) (Nat.factorial_dvd_factorial hk))

lemma den_ratio {k h : ℕ} (hk : k ≤ h) :
    den (h+1) / den (k+1) * (12*(k+1)) = 12*(h+1)*(den h / den k) := by
  apply Nat.mul_right_cancel (show 0 < den k by unfold den; positivity)
  rw [mul_assoc,← den_step,den_div (by omega),mul_assoc,den_div hk,den_step]

def basis (n k : ℕ) : ℤ[X] := ∏ i ∈ range k, (X - C ((n:ℤ)+12*i))

lemma basis_deg (n k : ℕ) : (basis n k).natDegree ≤ k := by
  unfold basis
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum (s:=range k) (fun i _ => natDegree_X_sub_C_le ((n:ℤ)+12*i))

lemma basis_start (n k : ℕ) : eval (n:ℤ) (basis n (k+1)) = 0 := by
  simp [basis,prod_range_succ']

lemma basis_step (n k : ℕ) (x : ℤ) :
    eval (x+12) (basis n (k+1)) - eval x (basis n (k+1)) =
      12*((k:ℤ)+1)*eval x (basis n k) := by
  unfold basis
  simp only [eval_prod,eval_sub,eval_X,eval_C]
  rw [prod_range_succ' (fun i : ℕ => x+12-((n:ℤ)+12*i)),prod_range_succ _ k]
  have hf : (fun i : ℕ => x+12-((n:ℤ)+12*(↑(i+1 : ℕ):ℤ))) =
      (fun i : ℕ => x-((n:ℤ)+12*i)) := by
    funext i; push_cast; ring
  rw [hf]
  push_cast
  ring

def newton (n h : ℕ) (D : ℕ → ℤ) : ℤ[X] :=
  ∑ k ∈ range (h+1), C (((den h / den k : ℕ):ℤ) * diff 12 k D n) * basis n k

lemma newton_deg (n h : ℕ) (D : ℕ → ℤ) : (newton n h D).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_le _ _).trans ((basis_deg n k).trans (Nat.le_of_lt_succ (mem_range.mp hk)))

lemma newton_start (n h : ℕ) (D : ℕ → ℤ) :
    eval (n:ℤ) (newton n h D) = (den h:ℤ) * D n := by
  unfold newton
  rw [eval_finsetSum,sum_range_succ']
  simp only [eval_mul,eval_C,basis_start,mul_zero,sum_const_zero,zero_add]
  simp [diff,basis,show den 0 = 1 by simp [den]]

lemma newton_step (n h : ℕ) (D : ℕ → ℤ) (x : ℤ) :
    eval (x+12) (newton n (h+1) D) - eval x (newton n (h+1) D) =
      12*((h:ℤ)+1)*eval x (newton n h (diff 12 1 D)) := by
  unfold newton
  rw [eval_finsetSum,eval_finsetSum,eval_finsetSum,← sum_sub_distrib,
    sum_range_succ',mul_sum]
  simp only [eval_mul,eval_C,← mul_sub]
  have hz : basis n 0 = 1 := by simp [basis]
  rw [hz,eval_one,eval_one,sub_self,mul_zero,add_zero]
  refine sum_congr rfl ?_
  intro k hk
  have hd : ((den (h+1) / den (k+1) : ℕ):ℤ)*(12*((k:ℤ)+1)) =
      12*((h:ℤ)+1)*((den h / den k : ℕ):ℤ) := by
    exact_mod_cast den_ratio (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [basis_step,← diff_add, Nat.add_comm 1 k]
  linear_combination diff 12 (k+1) D n * eval x (basis n k) * hd

/-- Minimal stencil version: the hypothesis is only needed for windows
of h+2 successive values wholly contained in the specified progression. -/
theorem newton_eval (n h j : ℕ) (D : ℕ → ℤ)
    (hv : ∀ i, i+(h+1) ≤ j → diff 12 (h+1) D (n+12*i) = 0) :
    eval ((n:ℤ)+12*j) (newton n h D) = (den h:ℤ)*D (n+12*j) := by
  induction h generalizing j D with
  | zero =>
    have he : D (n+12*j) = D n := by
      induction j with
      | zero => simp
      | succ j ij =>
        have ht := hv j (by omega)
        simp only [diff] at ht
        rw [Nat.mul_succ,← Nat.add_assoc,sub_eq_zero.mp ht,ij (fun i hi => hv i (by omega))]
    rw [he]
    simp [newton,diff,basis,den]
  | succ h ih =>
    induction j with
    | zero => simpa using newton_start n (h+1) D
    | succ j ij =>
      have hl := ih j (diff 12 1 D) (by
        intro i hi
        rw [← diff_add,show 1+(h+1) = h+1+1 by omega]
        exact hv i (by omega))
      have ht := newton_step n h D ((n:ℤ)+12*j)
      rw [hl, ij (fun i hi => hv i (by omega))] at ht
      simp only [diff,den_step,Nat.cast_mul,Nat.cast_add,Nat.cast_one, Nat.cast_ofNat] at ht
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Nat.mul_succ, ← Nat.add_assoc,
        den_step]
      push_cast
      linear_combination ht


/-- Integrality is valid even on the backward continuation, including
the value at the origin for residue zero. -/
theorem newton_integral (n h : ℕ) (D : ℕ → ℤ) (j : ℤ) :
    (den h:ℤ) ∣ eval ((n:ℤ)+12*j) (newton n h D) := by
  induction h generalizing j D with
  | zero => simp [den]
  | succ h ih =>
    have delta (i : ℤ) : (den (h+1):ℤ) ∣
        eval ((n:ℤ)+12*i+12) (newton n (h+1) D) -
          eval ((n:ℤ)+12*i) (newton n (h+1) D) := by
      rw [newton_step,den_step]
      push_cast
      exact mul_dvd_mul_left _ (ih (diff 12 1 D) i)
    induction j using Int.induction_on with
    | zero => simp [newton_start]
    | succ i hi =>
      rw [mul_add,mul_one,← add_assoc]
      exact (dvd_sub_left hi).mp (delta i)
    | pred i hi =>
      have he := delta (-↑i-1)
      rw [show (n:ℤ)+12*(-(i:ℤ)-1)+12 = n+12*(-(i:ℤ)) by ring] at he
      exact (dvd_sub_right hi).mp he

lemma basis_height {n k U : ℕ} (hn : n+12*k ≤ U) (i : ℕ) :
    ((basis n k).coeff i).natAbs ≤ (U+1)^k := by
  induction k generalizing i with
  | zero =>
    simp only [basis,range_zero,prod_empty,coeff_one,pow_zero]
    split <;> simp
  | succ k ih =>
    have hb : basis n (k+1) = basis n k * (X - C ((n:ℤ)+12*k)) := by
      simp only [basis,prod_range_succ]
    have hx : ((basis n k * X).coeff i).natAbs ≤ (U+1)^k := by
      cases i with
      | zero => simp
      | succ j => rw [coeff_mul_X]; exact ih (by omega) j
    rw [hb,mul_sub,coeff_sub,coeff_mul_C]
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul,pow_succ,mul_add,mul_one,add_comm (_ * U)]
    refine Nat.add_le_add hx (Nat.mul_le_mul (ih (by omega) i) ?_)
    omega

lemma diff_height {n k B : ℕ} {D : ℕ → ℤ}
    (hb : ∀ i, n ≤ i → i ≤ n+12*k → (D i).natAbs ≤ B) :
    (diff 12 k D n).natAbs ≤ 2^k * B := by
  induction k generalizing n with
  | zero => simpa [diff] using hb n le_rfl (by omega)
  | succ k ih =>
    rw [diff,pow_succ',mul_assoc,two_mul]
    refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ih ?_) (ih ?_))
    · intro i hi hi'; exact hb i (by omega) (by omega)
    · intro i hi hi'; exact hb i hi (by omega)

def height (h U B : ℕ) := (h+1)*(den h*(2^h*B)*(U+1)^h)

/-- A polynomial-exponential bound requiring only h+1 sample positions. -/
theorem newton_height {n h U B : ℕ} {D : ℕ → ℤ} (hn : n+12*h ≤ U)
    (hb : ∀ i, n ≤ i → i ≤ n+12*h → (D i).natAbs ≤ B) (m : ℕ) :
    ((newton n h D).coeff m).natAbs ≤ height h U B := by
  rw [newton,finsetSum_coeff]
  refine (Int.natAbs_sum_le _ _).trans ?_
  unfold height
  conv_rhs => rw [← card_range (h+1),← smul_eq_mul]
  apply sum_le_card_nsmul
  intro k hk
  have hkh := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [coeff_C_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.div_le_self _ _) ?_) ?_
  · exact (diff_height (k:=k) (fun i hi hi' => hb i hi (by omega))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hkh))
  · exact (basis_height (n:=n) (k:=k) (U:=U) (by omega) m).trans (Nat.pow_le_pow_right (by omega) hkh)

/-- Lemma 2 downstream of the rank step. The integer polynomials P are
the numerators for the common denominator 12^(H+4) (H+4)! . -/
theorem lemma_two {f a : ℤ} {L U r B : ℕ} (D : ℕ → ℤ) (H : ℕ)
    (hf : 0 < f) (hc : IsCoprime f a)
    (hr : ∀ i, L ≤ i → i+4 ≤ U → row f a (row f a (diff 1 (H+1) D)) i = 0)
    (hb : ∀ i, L ≤ i → i ≤ U → (diff 1 (H+1) D i).natAbs ≤ B)
    (hs : 2^r * ((2*f.natAbs + a.natAbs)*B) < 3^r) :
    ∃ P : ℕ → ℤ[X], (∀ j, (P j).natDegree ≤ H+4) ∧
      (∀ n : ℕ, L+2*r ≤ n → n+2*r ≤ U+(H+1) →
        eval (n:ℤ) (P (n%12)) = (den (H+4):ℤ)*D n) ∧
      (∀ j : ℕ, j < 12 → ∀ x : ℤ, x%12 = j → (den (H+4):ℤ) ∣ eval x (P j)) ∧
      (den (H+4):ℤ) ∣ eval 0 (P 0) ∧
      (∀ T M : ℕ, L+2*r+11+12*(H+4) ≤ T →
        (∀ i, L+2*r ≤ i → i ≤ T → (D i).natAbs ≤ M) →
        ∀ j m, ((P j).coeff m).natAbs ≤ height (H+4) T M) := by
  let m := L + 2*r
  let start (j : ℕ) := m + ((j+12-m%12)%12)
  let P (j : ℕ) := newton (start j) (H+4) D
  have hint (j : ℕ) (hj : j < 12) (x : ℤ) (hx : x%12 = j) :
      (den (H+4):ℤ) ∣ eval x (P j) := by
    let i := (x-(start j:ℤ))/12
    have hx' : x = (start j:ℤ)+12*i := by unfold i start; omega
    rw [hx']
    exact newton_integral _ _ _ i
  refine ⟨P,fun j => newton_deg _ _ _,?_,hint,hint 0 (by decide) 0 rfl,?_⟩
  case refine_2 =>
    intro T M hT hM j i
    have he : start j + 12*(H+4) ≤ T := by unfold start m; omega
    exact newton_height he (fun l hl hl' => hM l (by unfold start m at hl; omega) (by omega)) i
  intro n hn hu
  let b := start (n%12)
  let j := (n-b)/12
  have he : b+12*j = n := by unfold j b start m; omega
  have h := newton_eval b (H+4) j D (by
    intro i hi
    refine period_twelve D H hf hc hr hb hs _ ?_ ?_
    · unfold b start m; omega
    · omega)
  have he' : (b:ℤ)+12*j = n := by exact_mod_cast he
  rw [he',he] at h
  exact h

#print axioms newton_eval
#print axioms newton_integral
#print axioms lemma_two
end Trinomial.PeriodTwelve
