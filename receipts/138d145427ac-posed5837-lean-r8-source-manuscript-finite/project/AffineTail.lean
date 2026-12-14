import InfiniteCommutator
import FiniteRank

/-! §13. Explicit two-sided bounds for the signed coefficient in (27).
The order in (27) is h = r + 1. -/
noncomputable section
open Finset Trinomial.Residues
namespace Trinomial.AffineTail

def denom (d r n i : ℕ) : ℝ := ∏ j ∈ range (r+1), ((n:ℝ)+i+j*d)

lemma denom_pos (d r n i : ℕ) (hn : 0 < n) : 0 < denom d r n i := by
  apply prod_pos
  intro j _
  positivity

lemma denom_left (d r n i : ℕ) :
    denom d (r+1) n i = denom d r (n+d) i * ((n:ℝ)+i) := by
  unfold denom
  rw [prod_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  congr 1
  apply prod_congr rfl
  intro j _
  push_cast
  ring

lemma denom_right (d r n i : ℕ) :
    denom d (r+1) n i = denom d r n i * ((n:ℝ)+i+((r:ℝ)+1)*d) := by
  unfold denom
  rw [prod_range_succ]
  push_cast
  rfl

theorem diff_reciprocal (d r n i : ℕ) (hn : 0 < n) :
    diff d r (fun m => 1/((m:ℝ)+i)) n = (-(d:ℝ))^r * r.factorial / denom d r n i := by
  induction r generalizing n with
  | zero => simp [diff,denom]
  | succ r ih =>
    rw [diff,ih (n+d) (by omega),ih n hn]
    apply (eq_div_iff (denom_pos d (r+1) n i hn).ne').2
    rw [sub_mul,denom_left,← mul_assoc,div_mul_cancel₀ _ (denom_pos d r (n+d) i (by omega)).ne',
      ← denom_left,denom_right,← mul_assoc,div_mul_cancel₀ _ (denom_pos d r n i hn).ne',
      Nat.factorial_succ,pow_succ]
    push_cast
    ring

lemma denom_bounds (r i : ℕ) (hi : i ≤ 12) :
    (100*((r:ℝ)+1))^(r+1) ≤ denom 12 r (100*(r+1)) i ∧
    denom 12 r (100*(r+1)) i ≤ (113*((r:ℝ)+1))^(r+1) := by
  unfold denom
  have hL : ∏ _j ∈ range (r+1), (100*((r:ℝ)+1)) = (100*((r:ℝ)+1))^(r+1) := by simp
  have hU : ∏ _j ∈ range (r+1), (113*((r:ℝ)+1)) = (113*((r:ℝ)+1))^(r+1) := by simp
  rw [← hL,← hU]
  constructor <;> apply prod_le_prod (fun j _ => by positivity)
  · intro j _
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  · intro j hj
    have h : (j:ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have h' : (i:ℝ) ≤ 12 := by exact_mod_cast hi
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]

lemma numerator_lower (r : ℕ) :
    ((r:ℝ)+1)^(r+1) ≤ Real.exp 1 ^ (r+1) * (12^r * (r.factorial:ℝ)) := by
  have h := Real.pow_div_factorial_le_exp (↑(r+1:ℕ)) (by positivity) (r+1)
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)] at h
  have ht : r+1 ≤ 12^r := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=r))).trans
    (Nat.pow_le_pow_left (by decide) r)
  have hf : ((r+1).factorial:ℝ) ≤ 12^r * (r.factorial:ℝ) := by
    rw [Nat.factorial_succ]; exact_mod_cast Nat.mul_le_mul_right _ ht
  rw [← Real.exp_nat_mul,mul_one]
  push_cast at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)

lemma numerator_upper (r : ℕ) :
    8^(r+1) * (12^r * (r.factorial:ℝ)) ≤ (100*((r:ℝ)+1))^(r+1) := by
  have hf : (r.factorial:ℝ) ≤ ((r:ℝ)+1)^r := by
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.le_succ r) _)
  calc
    _ ≤ 8^(r+1) * (12^r * ((r:ℝ)+1)^r) := by gcongr
    _ = 8 * (96*((r:ℝ)+1))^r := by rw [show (96:ℝ) = 8*12 by norm_num,mul_pow,mul_pow,pow_succ]; ring
    _ ≤ 100*((r:ℝ)+1) * (100*((r:ℝ)+1))^r := by
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) r]
    _ = _ := (pow_succ' _ _).symm

def low (r : ℕ) : ℝ := 1/(113*Real.exp 1)^(r+1)
def high (r : ℕ) : ℝ := 1/8^(r+1)

theorem individual_bounds (r i : ℕ) (hi : i ≤ 12) :
    let x := (-1:ℝ)^r * diff 12 r (fun m => 1/((m:ℝ)+i)) (100*(r+1))
    low r ≤ x ∧ x ≤ high r := by
  dsimp only
  rw [diff_reciprocal _ _ _ _ (by omega),← mul_div_assoc,← mul_assoc,
    ← mul_pow,neg_one_mul,neg_neg, Nat.cast_ofNat]
  have hd := denom_pos 12 r (100*(r+1)) i (by omega)
  obtain ⟨hl,hu⟩ := denom_bounds r i hi
  constructor
  · rw [low,div_le_div_iff₀ (by positivity) hd,one_mul]
    apply hu.trans
    rw [mul_pow, mul_pow]
    calc
      _ ≤ 113^(r+1)*(Real.exp 1^(r+1)*(12^r*(r.factorial:ℝ))) := by
        exact mul_le_mul_of_nonneg_left (numerator_lower r) (by positivity)
      _ = _ := by ring
  · rw [high,div_le_div_iff₀ hd (by positivity),one_mul,mul_comm]
    exact (numerator_upper r).trans hl

def wt (i : ℕ) : ℝ := if i = 0 ∨ i = 12 then 1/2 else 1

lemma wt_pos (i : ℕ) : 0 < wt i := by unfold wt; split <;> norm_num

lemma wt_sum : ∑ i ∈ range 13, wt i = 12 := by
  norm_num [wt,sum_range_succ]

def coeff (r : ℕ) : ℝ :=
  ∑ i ∈ range 13, wt i * diff 12 r (fun m => 1/((m:ℝ)+i)) (100*(r+1))

theorem signed_bounds (r : ℕ) :
    12*low r ≤ (-1:ℝ)^r*coeff r ∧ (-1:ℝ)^r*coeff r ≤ 12*high r := by
  unfold coeff
  rw [mul_sum]
  have sumc (x : ℝ) : 12*x = ∑ i ∈ range 13, wt i * x := by rw [← sum_mul,wt_sum]
  rw [sumc (low r),sumc (high r)]
  constructor <;> apply sum_le_sum <;> intro i hi <;> rw [mul_left_comm ((-1:ℝ)^r)]
  · exact mul_le_mul_of_nonneg_left (individual_bounds r i
      (Nat.le_of_lt_succ (mem_range.mp hi))).1 (wt_pos i).le
  · exact mul_le_mul_of_nonneg_left (individual_bounds r i
      (Nat.le_of_lt_succ (mem_range.mp hi))).2 (wt_pos i).le

theorem coeff_bounds (r : ℕ) : 12*low r ≤ |coeff r| ∧ |coeff r| ≤ 12*high r := by
  have hb := signed_bounds r
  have hp : 0 ≤ 12*low r := by unfold low; positivity
  have he : (-1:ℝ)^r*coeff r = |coeff r| := by
    calc
      _ = |(-1:ℝ)^r*coeff r| := (abs_of_nonneg (hp.trans hb.1)).symm
      _ = _ := by rw [abs_mul,abs_neg_one_pow, one_mul]
  rwa [he] at hb

#print axioms diff_reciprocal
#print axioms signed_bounds
#print axioms coeff_bounds
end Trinomial.AffineTail
