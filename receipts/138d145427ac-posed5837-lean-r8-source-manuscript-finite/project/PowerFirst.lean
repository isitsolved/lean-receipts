import CubeEdges
import GeneralCoprime

/-!
# The first coefficient changed by reversal modulo p

For an integral factor of X (X^d + 1)^e − p with unit constant term, a
nontrivial discrepancy modulo p between the factor and its signed reversal
appears in degree at most d when p does not divide e.
-/

noncomputable section
open Polynomial Finset
namespace Trinomial.Lifting

variable {p : ℕ} [Fact p.Prime]

private lemma mul_low_zero {P Q : (ZMod p)[X]} {d : ℕ}
    (hQ : Q.coeff 0 ≠ 0) (h : ∀ i ≤ d, (P*Q).coeff i = 0) :
    ∀ i ≤ d, P.coeff i = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he : (P*Q).coeff i = P.coeff i * Q.coeff 0 := by
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => P.coeff j * Q.coeff k) i,sum_eq_single i]
      · simp
      · intro j hj hne
        rw [mem_range] at hj
        rw [ih j (by omega) (by omega),zero_mul]
      · simp
    exact (mul_eq_zero.mp (he.symm.trans (h i hi))).resolve_right hQ

/-- Equal coefficients through degree d suffice to recognize equality of
e-th powers of polynomials of degree at most d, if the base polynomials
have equal nonzero constants and p does not divide e. -/
theorem power_eq_of_low {d e : ℕ} {W V : (ZMod p)[X]} (hp : ¬p ∣ e)
    (hw : W.natDegree ≤ d) (hv : V.natDegree ≤ d)
    (hc : W.coeff 0 = V.coeff 0) (hn : V.coeff 0 ≠ 0)
    (h : ∀ i ≤ d, (W^e - V^e).coeff i = 0) : W = V := by
  let Q := ∑ i ∈ range e, W^i * V^(e-1-i)
  have he : Q.coeff 0 = (e : ZMod p) * V.coeff 0 ^ (e-1) := by
    unfold Q
    rw [coeff_zero_eq_eval_zero,eval_finsetSum]
    calc
      _ = ∑ _i ∈ range e, V.coeff 0 ^ (e-1) := by
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [eval_mul,eval_pow,eval_pow,← coeff_zero_eq_eval_zero,
          ← coeff_zero_eq_eval_zero,hc,← pow_add,show i+(e-1-i)=e-1 by omega]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hq : Q.coeff 0 ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff e p).mp hp) (pow_ne_zero _ hn)
  have hl : ∀ i ≤ d, (W-V).coeff i = 0 := by
    apply mul_low_zero hq
    rw [mul_comm,show Q * (W-V) = W^e - V^e from geom_sum₂_mul W V e]
    exact h
  apply sub_eq_zero.mp
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i ≤ d
  · exact hl i hi
  · exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_sub_le W V).trans (max_le hw hv)) (lt_of_not_ge hi))

/-- A power decomposition alone already controls the first change. -/
theorem power_window {d e : ℕ} {A : ℤ[X]} {R : (ZMod p)[X]}
    (hp : ¬p ∣ e) (ha : A.Monic) (ha0 : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hr : R.Monic) (hrd : R.natDegree ≤ d) (hA : A.map (red p) = R^e)
    (hn : ∃ j, ¬(p:ℤ) ∣ (Trinomial.Cubic.diff A).coeff j) :
    ∃ i ≤ d, ¬(p:ℤ) ∣ (Trinomial.Cubic.diff A).coeff i := by
  let a := red p (A.coeff 0)
  have hsq : a*a = 1 := by unfold a; rcases ha0 with u|u <;> simp [u]
  have ha' : a ≠ 0 := by intro hz; rw [hz,zero_mul] at hsq; exact zero_ne_one hsq
  have hr0 : R.coeff 0 ^ e = a := by
    unfold a
    rw [← coeff_map,hA,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_pow]
  have hrn : R.coeff 0 ≠ 0 := by
    intro hz
    rw [hz,zero_pow (show e ≠ 0 from fun he => hp (by rw [he]; exact dvd_zero _))] at hr0
    exact ha' hr0.symm
  let W := C (R.coeff 0) * R.reverse
  have hwd : W.natDegree ≤ d := by
    have hrr : R.reverse.natDegree ≤ R.natDegree := by
      unfold reverse
      simpa using (natDegree_reflect_le (N := R.natDegree) (p := R))
    exact (natDegree_C_mul_le _ _).trans (hrr.trans hrd)
  have hw0 : W.coeff 0 = R.coeff 0 := by
    unfold W
    rw [coeff_C_mul,coeff_reverse,revAt_zero,hr.coeff_natDegree,mul_one]
  have heq : C a * ((Trinomial.Cubic.diff A).map (red p)) = W^e - R^e := by
    have hca : C a * C a = (1 : (ZMod p)[X]) := by rw [← C_mul,hsq,C_1]
    unfold W Trinomial.Cubic.diff
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,hA,map_reverse_pow ha hA,
      mul_pow,← C_pow,hr0,mul_sub,← mul_assoc (C a) (C (red p (A.coeff 0))),hca,one_mul]
  by_contra! hl
  have hw : W = R := by
    apply power_eq_of_low hp hwd hrd hw0 hrn
    intro i hi
    rw [← heq,coeff_C_mul,coeff_map]
    have hzi : red p ((Trinomial.Cubic.diff A).coeff i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hl i hi)
    rw [hzi,mul_zero]
  rw [hw,sub_self] at heq
  have hz := (mul_eq_zero.mp heq).resolve_left (C_ne_zero.mpr ha')
  obtain ⟨j,hj⟩ := hn
  apply hj
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change red p ((Trinomial.Cubic.diff A).coeff j) = 0
  rw [← coeff_map,hz,Polynomial.coeff_zero]

theorem power_first {d e p : ℕ} [Fact p.Prime] {A B : ℤ[X]}
    (hd : 0 < d) (he : 2 ≤ e) (hp : ¬p ∣ e)
    (hf : X * (X^d+1)^e - C (p:ℤ) = A*B) (ha : A.Monic)
    (ha0 : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hn : ∃ j, ¬(p:ℤ) ∣ (Trinomial.Cubic.diff A).coeff j) :
    ∃ i ≤ d, ¬(p:ℤ) ∣ (Trinomial.Cubic.diff A).coeff i := by
  obtain ⟨_,_,R,hr,hdiv,hA⟩ := monic_factor_of_prime_shift (H:=X^d+1) he hf ha ha0
  rw [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,← C_1] at hdiv
  have hrd : R.natDegree ≤ d := by
    have t := natDegree_le_of_dvd hdiv (monic_X_pow_add_C 1 hd.ne').ne_zero
    rwa [natDegree_X_pow_add_C] at t
  exact power_window hp ha ha0 hr hrd hA hn

#print axioms power_window
#print axioms power_eq_of_low
#print axioms power_first
end Trinomial.Lifting
