import GeneralBoth
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial Finset
namespace Trinomial

def bin (d : ℕ) : ℤ[X] := X * (X^d + 1)^2 - C 3

theorem bin_monic {d : ℕ} (hd : 0 < d) : (bin d).Monic ∧ (bin d).natDegree = 2*d+1 := by
  have h : (X^d + 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (n := d) hd.ne')
  have hp := (monic_X (R := ℤ)).mul (h.pow 2)
  have hdeg : (X * (X^d + 1)^2 : ℤ[X]).natDegree = 2*d+1 := by
    have hb : (X^d + 1 : ℤ[X]).natDegree = d := by
      simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℤ)) (n := d))
    rw [natDegree_mul X_ne_zero (h.pow 2).ne_zero, natDegree_X, natDegree_pow, hb]
    omega
  unfold bin
  refine ⟨hp.sub_of_left ?_, by rw [natDegree_sub_C, hdeg]⟩
  exact lt_of_not_ge fun h' => by
    have := natDegree_le_natDegree h'
    rw [natDegree_C,hdeg] at this
    omega

lemma bin_coeff (d i : ℕ) :
    (bin d).coeff i = (if i = 2*d+1 then 1 else 0) + (if i = d+1 then 2 else 0) +
      (if i = 1 then 1 else 0) - (if i = 0 then 3 else 0) := by
  have h : bin d = X^(2*d+1) + C 2 * X^(d+1) + X^1 - C 3 := by
    unfold bin
    rw [pow_succ (X : ℤ[X]) (2*d), mul_comm 2 d, pow_mul, pow_succ X d]
    norm_num
    ring
  rw [h]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  split_ifs <;> norm_num

lemma bin_energy {d : ℕ} (hd : 0 < d) :
    ∑ k ∈ range (2*d+2), ((bin d).coeff k)^2 = 15 := by
  have hs (k : ℕ) : ((bin d).coeff k)^2 =
      (if k = 2*d+1 then 1 else 0) + (if k = d+1 then 4 else 0) +
      (if k = 1 then 1 else 0) + (if k = 0 then 9 else 0) := by
    rw [bin_coeff]
    split_ifs <;> norm_num
    all_goals omega
  simp_rw [hs, sum_add_distrib]
  rw [sum_ite_eq', sum_ite_eq', sum_ite_eq', sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> norm_num
  all_goals omega

private lemma coeff_mul_reflect_self {M : ℕ} (F : ℤ[X]) :
    (F * F.reflect M).coeff M = ∑ k ∈ Finset.range (M + 1), (F.coeff k) ^ 2 := by
  rw [coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * (F.reflect M).coeff j) M]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_reflect, revAt_le (Nat.sub_le M k), Nat.sub_sub_self hkM, sq]

private lemma reflect_reflect_self {M : ℕ} (F : ℤ[X]) :
    (F.reflect M).reflect M = F := by
  ext k
  rw [coeff_reflect, coeff_reflect, revAt_invol]


lemma flip_data {d : ℕ} (hd : 0 < d) {A B : ℤ[X]} (ha : A.Monic) (hb : B.Monic)
    (hf : bin d = A*B) :
    let Q := A.reverse * B
    (∑ k ∈ range (2*d+2), (Q.coeff k)^2) = 15 ∧
    (∑ k ∈ range (2*d+2), Q.coeff k) = 1 ∧ Q.coeff 0 = B.coeff 0 := by
  intro Q
  have hD : A.natDegree+B.natDegree = 2*d+1 := by
    rw [← natDegree_mul ha.ne_zero hb.ne_zero, ← hf, (bin_monic hd).2]
  have hr : A.reverse.natDegree ≤ A.natDegree := by
    change (A.reflect A.natDegree).natDegree ≤ _
    simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
  have hp : Q * Q.reflect (2*d+1) = bin d * (bin d).reflect (2*d+1) := by
    rw [hf, ← hD]
    unfold Q
    rw [reflect_mul A.reverse B hr le_rfl, reflect_mul A B le_rfl le_rfl]
    change A.reflect _ * B * ((A.reflect A.natDegree).reflect A.natDegree * _) = _
    rw [reflect_reflect_self]
    ring
  have hdeg : Q.natDegree < 2*d+2 := by
    have := natDegree_mul_le (p := A.reverse) (q := B)
    unfold Q
    omega
  refine ⟨?_,?_,?_⟩
  · rw [← coeff_mul_reflect_self (M := 2*d+1),hp,coeff_mul_reflect_self,bin_energy hd]
  · have he : A.reverse.eval 1 = A.eval 1 := by
      let _ : Invertible (1 : ℤ) := ⟨1, by simp, by simp⟩
      simpa [invOf_eq_inv, eval₂_at_apply] using eval₂_reverse_mul_pow (RingHom.id ℤ) 1 A
    have hv : Q.eval 1 = 1 := by
      unfold Q
      rw [eval_mul, he, ← eval_mul, ← hf]
      norm_num [bin]
    simpa using (eval_eq_sum_range' hdeg 1).symm.trans (by simpa using hv : Q.eval 1 = 1)
  · unfold Q
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_reverse,revAt_le (Nat.zero_le _),Nat.sub_zero,
      ha.coeff_natDegree,one_mul]

lemma small_coeff {n : ℕ} {Q : ℤ[X]} {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hsq : ∑ k ∈ range (n+1), (Q.coeff k)^2 = 15)
    (hs : ∑ k ∈ range (n+1), Q.coeff k = 1)
    (hc : a * Q.coeff 0 = -3) {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    -1 ≤ a * Q.coeff j ∧ a * Q.coeff j ≤ 2 := by
  let w (k : ℕ) := (Q.coeff k)^2 - a * Q.coeff k
  have hw (k : ℕ) : 0 ≤ w k := by
    unfold w
    have h : Q.coeff k ≤ -1 ∨ Q.coeff k = 0 ∨ 1 ≤ Q.coeff k := by omega
    rcases ha with h1|h1 <;> rcases h with h2|h2|h2 <;> nlinarith
  have hw0 : w 0 = 12 := by
    unfold w
    rcases ha with h|h <;> rw [h] at hc ⊢ <;> norm_num at hc ⊢ <;> nlinarith
  have hsum : ∑ k ∈ range (n+1), w k = 15-a := by
    unfold w
    rw [sum_sub_distrib, ← mul_sum, hsq,hs,mul_one]
  have hjm : j ∈ (range (n+1)).erase 0 := mem_erase.mpr ⟨hj.ne',mem_range.mpr (by omega)⟩
  have hle := single_le_sum (f := w) (fun i _ => hw i) hjm
  have hadd := sum_erase_add (range (n+1)) w (mem_range.mpr (by omega : 0 < n+1))
  rw [hw0,hsum] at hadd
  have hb : w j ≤ 4 := by omega
  have hsqa : (a * Q.coeff j)^2 = (Q.coeff j)^2 := by rcases ha with h|h <;> simp [h]
  unfold w at hb
  constructor <;> by_contra! hn
  · have : a * Q.coeff j ≤ -2 := by omega
    nlinarith
  · have : 3 ≤ a * Q.coeff j := by omega
    nlinarith
end Trinomial
