import Energy
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod

noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

set_option maxHeartbeats 1200000

def tri (d q : ℕ) : ℤ[X] := X * (X^d + 1)^3 - C (q : ℤ)

lemma tri_monic {d q : ℕ} (hd : 0 < d) :
    (tri d q).Monic ∧ (tri d q).natDegree = 3*d+1 := by
  have h : (X^d + 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (n := d) hd.ne')
  have hp := (monic_X (R := ℤ)).mul (h.pow 3)
  have hdeg : (X * (X^d + 1)^3 : ℤ[X]).natDegree = 3*d+1 := by
    have hb : (X^d + 1 : ℤ[X]).natDegree = d := by
      simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℤ)) (n := d))
    rw [natDegree_mul X_ne_zero (h.pow 3).ne_zero, natDegree_X, natDegree_pow, hb]
    omega
  unfold tri
  refine ⟨hp.sub_of_left ?_, by rw [natDegree_sub_C, hdeg]⟩
  exact lt_of_not_ge fun h' => by
    have := natDegree_le_natDegree h'
    rw [natDegree_C,hdeg] at this
    omega

lemma tri_expand (d q : ℕ) :
    tri d q = X^(3*d+1) + C 3 * X^(2*d+1) + C 3 * X^(d+1) + X^1 - C (q : ℤ) := by
  unfold tri
  rw [pow_succ X (3*d),pow_succ X (2*d),pow_succ X d,mul_comm 3 d,
      mul_comm 2 d,pow_mul,pow_mul]
  norm_num
  ring

lemma tri_coeff (d q i : ℕ) :
    (tri d q).coeff i = (if i = 3*d+1 then 1 else 0) +
      (if i = 2*d+1 then 3 else 0) + (if i = d+1 then 3 else 0) +
      (if i = 1 then 1 else 0) - (if i = 0 then (q:ℤ) else 0) := by
  rw [tri_expand]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  split_ifs <;> norm_num

lemma tri_energy (d q : ℕ) (hd : 0 < d) :
    ∑ k ∈ range (3*d+2), ((tri d q).coeff k)^2 = 20+(q : ℤ)^2 := by
  have hs (k : ℕ) : ((tri d q).coeff k)^2 =
      (if k = 3*d+1 then 1 else 0) + (if k = 2*d+1 then 9 else 0) +
      (if k = d+1 then 9 else 0) + (if k = 1 then 1 else 0) +
      (if k = 0 then (q : ℤ)^2 else 0) := by
    rw [tri_coeff]
    by_cases hk : k = 0
    · subst k; simp
    split_ifs <;> first | norm_num1; done | omega
  simp_rw [hs, sum_add_distrib]
  rw [sum_ite_eq', sum_ite_eq', sum_ite_eq', sum_ite_eq', sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> first | ring1 | omega

lemma refl_sq {M : ℕ} (F : ℤ[X]) :
    (F * F.reflect M).coeff M = ∑ k ∈ range (M+1), F.coeff k ^ 2 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => F.coeff i * (F.reflect M).coeff j) M]
  refine sum_congr rfl fun k hk => ?_
  have hkm : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [coeff_reflect, revAt_le (Nat.sub_le M k), Nat.sub_sub_self hkm, sq]

lemma refl_twice {M : ℕ} (F : ℤ[X]) : (F.reflect M).reflect M = F := by
  ext k
  rw [coeff_reflect,coeff_reflect,revAt_invol]

lemma coeff_mul_zero (P Q : ℤ[X]) : (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [coeff_zero_eq_eval_zero,eval_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

def flip (A B : ℤ[X]) := C (A.coeff 0) * (A.reverse * B)

structure Data (d q : ℕ) (A B : ℤ[X]) : Prop where
  hd : 0 < d
  hm : A.Monic
  hn : B.Monic
  ha : 1 ≤ A.natDegree
  hb : 1 ≤ B.natDegree
  hf : tri d q = A*B
  hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1

namespace Data
variable {d q : ℕ} {A B : ℤ[X]} (h : Data d q A B)
include h

lemma deg : A.natDegree+B.natDegree = 3*d+1 := by
  rw [← natDegree_mul h.hm.ne_zero h.hn.ne_zero, ← h.hf, (tri_monic h.hd).2]

lemma deg_flip : (flip A B).natDegree ≤ 3*d+1 := by
  rw [← h.deg]
  exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
    (Nat.add_le_add_right (by unfold reverse; simpa using
      (natDegree_reflect_le (N := A.natDegree) (p := A))) _))

lemma const_prod : A.coeff 0 * B.coeff 0 = -(q:ℤ) := by
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,← eval_mul,← h.hf]
  simp [tri]

lemma sign_sq : A.coeff 0 * A.coeff 0 = 1 := by
  rcases h.hu with hh|hh <;> simp [hh]

lemma coeff_zero : (flip A B).coeff 0 = -(q:ℤ) := by
  rw [flip,coeff_C_mul,coeff_mul_zero,coeff_reverse,revAt_le (Nat.zero_le _),
    Nat.sub_zero,h.hm.coeff_natDegree,one_mul,h.const_prod]

lemma corr : flip A B * (flip A B).reflect (3*d+1) =
    tri d q * (tri d q).reflect (3*d+1) := by
  have hr : A.reverse.natDegree ≤ A.natDegree := by
    change (A.reflect A.natDegree).natDegree ≤ _
    simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
  rw [h.hf,← h.deg,flip,reflect_C_mul,reflect_mul A.reverse B hr le_rfl,
    reflect_mul A B le_rfl le_rfl]
  unfold reverse
  rw [refl_twice]
  have hm : C (A.coeff 0) * C (A.coeff 0) = (1 : ℤ[X]) := by rw [← C_mul,h.sign_sq,C_1]
  linear_combination A * B * reflect A.natDegree A * reflect B.natDegree B * hm

lemma coeff_top (hq : q ≠ 0) : (flip A B).coeff (3*d+1) = 1 := by
  have hh := congrArg (fun p : ℤ[X] => p.coeff 0) h.corr
  change (_ * _ : ℤ[X]).coeff 0 = (_ * _ : ℤ[X]).coeff 0 at hh
  rw [coeff_mul_zero,coeff_mul_zero,coeff_reflect,coeff_reflect,
    revAt_le (Nat.zero_le _),Nat.sub_zero,h.coeff_zero] at hh
  have hx : (tri d q).coeff 0 = -(q:ℤ) := by rw [coeff_zero_eq_eval_zero]; simp [tri]
  have hy : (tri d q).coeff (3*d+1) = 1 := by
    simpa only [(tri_monic (q:=q) h.hd).2] using (tri_monic (q:=q) h.hd).1.coeff_natDegree
  rw [hx,hy] at hh
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by exact_mod_cast hq : (q:ℤ) ≠ 0)) hh

lemma energy : ∑ k ∈ range (3*d+2), (flip A B).coeff k ^ 2 = 20 + (q:ℤ)^2 := by
  rw [← refl_sq (M:=3*d+1),h.corr,refl_sq,tri_energy d q h.hd]

lemma at_one : (flip A B).eval 1 = A.coeff 0 * (8-(q:ℤ)) := by
  have he : A.reverse.eval 1 = A.eval 1 := by
    let _ : Invertible (1 : ℤ) := ⟨1, by simp, by simp⟩
    simpa [invOf_eq_inv, eval₂_at_apply] using eval₂_reverse_mul_pow (RingHom.id ℤ) 1 A
  rw [flip,eval_mul,eval_C,eval_mul,he,← eval_mul,← h.hf]
  norm_num [tri]

end Data
end Trinomial.Cubic
