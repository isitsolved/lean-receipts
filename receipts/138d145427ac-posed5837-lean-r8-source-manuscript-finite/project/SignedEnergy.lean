import BinomialBound

/-! The value at −1 sharpens the coefficient square sum when d is even. -/

noncomputable section
open Polynomial Finset
namespace Trinomial
open Cubic BinEnergy

set_option maxHeartbeats 1200000

private lemma neg_one_square (i : ℕ) : ((-1 : ℤ)^i)^2 = 1 := by
  rw [← pow_mul,mul_comm,pow_mul,neg_sq,one_pow,one_pow]

private lemma sign_nonneg (s z : ℤ) (hs : s^2 = 1) : 0 ≤ z^2 - s*z := by
  have h : s=1 ∨ s= -1 := by
    have he : (s-1)*(s+1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp he with h|h <;> omega
  rcases h with h|h <;> rw [h] <;>
    rcases (show z ≤ -1 ∨ z = 0 ∨ 1 ≤ z by omega) with hz|hz|hz <;> nlinarith

/-- A single sign works for all the indices. Its value is
the constant term of A times (−1) raised to the degree of A. -/
theorem signed_energy_sum {d e q : ℕ} {A B : ℤ[X]} (hd : 0 < d) (he : Even d)
    (ha : A.Monic) (hb : B.Monic) (hf : BinEnergy.poly d e q = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    let s := A.coeff 0 * (-1 : ℤ)^A.natDegree
    (s = 1 ∨ s = -1) ∧
    ∑ i ∈ (range (d*e+2)).erase 0, (((Cubic.flip A B).coeff i)^2 -
      s * (-1 : ℤ)^(i+1) * (Cubic.flip A B).coeff i) =
      (Nat.choose (2*e) e : ℤ) - 2^e - (1-s)*q := by
  intro s
  let n := d*e+1
  let F := poly d e q
  let G := Cubic.flip A B
  have hd' : A.natDegree + B.natDegree = n := by
    rw [← natDegree_mul ha.ne_zero hb.ne_zero,← hf,bin_degree _ _ _ hd]
  have cp : A.coeff 0 * B.coeff 0 = -(q:ℤ) := by
    rw [← coeff_mul_zero,← hf,BinEnergy.coeff_zero]
  have sg : A.coeff 0 * A.coeff 0 = 1 := by rcases hu with h|h <;> simp [h]
  have ss : C (A.coeff 0)*C (A.coeff 0) = (1 : ℤ[X]) := by rw [← C_mul,sg,C_1]
  have hr : A.reverse.natDegree ≤ A.natDegree := by
    change (A.reflect A.natDegree).natDegree ≤ _
    simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
  have cc : G * G.reflect n = F * F.reflect n := by
    unfold G F
    rw [hf,← hd',Cubic.flip,reflect_C_mul,reflect_mul A.reverse B hr le_rfl,
      reflect_mul A B le_rfl le_rfl]
    unfold reverse
    rw [refl_twice]
    linear_combination A * B * reflect A.natDegree A * reflect B.natDegree B * ss
  have h0 : G.coeff 0 = -(q:ℤ) := by
    rw [show G = Cubic.flip A B by rfl,Cubic.flip,coeff_C_mul,coeff_mul_zero,coeff_reverse,
      revAt_le (Nat.zero_le _),Nat.sub_zero,ha.coeff_natDegree,one_mul,cp]
  have en : ∑ i ∈ range (n+1), G.coeff i ^ 2 = (Nat.choose (2*e) e : ℤ) + (q:ℤ)^2 := by
    rw [← refl_sq,cc,refl_sq]
    exact BinEnergy.energy _ _ _ hd
  have gd : G.natDegree < n+1 := by
    rw [← hd']
    exact Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add_right hr _)))
  have ssq : s^2 = 1 := by unfold s; rw [mul_pow,neg_one_square,mul_one,sq,sg]
  have hsign : s = 1 ∨ s = -1 := by
    have h : (s-1)*(s+1) = 0 := by linear_combination ssq
    rcases mul_eq_zero.mp h with h|h <;> omega
  have rev : A.reverse.eval (-1) = (-1)^A.natDegree * A.eval (-1) := by
    let _ : Invertible (-1 : ℤ) := ⟨-1, by simp, by simp⟩
    have h : A.reverse.eval (-1) * (-1)^A.natDegree = A.eval (-1) :=
      eval₂_reverse_mul_pow (RingHom.id ℤ) (-1) A
    rw [← h]
    linear_combination -A.reverse.eval (-1) * neg_one_square A.natDegree
  have ev : G.eval (-1) = s * (-(2:ℤ)^e-(q:ℤ)) := by
    have fval : F.eval (-1) = -(2:ℤ)^e-(q:ℤ) := by
      unfold F poly
      rw [eval_sub,eval_mul,eval_X,eval_pow,eval_add,eval_pow,eval_X,he.neg_one_pow,
        eval_one,eval_C]
      norm_num
    rw [← fval]
    unfold G F s
    rw [Cubic.flip,eval_mul,eval_C,eval_mul,rev,hf,eval_mul]
    ring
  have ev' : ∑ i ∈ range (n+1), G.coeff i * (-1)^i = s * (-(2:ℤ)^e-(q:ℤ)) :=
    (eval_eq_sum_range' gd (-1)).symm.trans ev
  let w (i : ℕ) := G.coeff i ^ 2 - s * (-1)^(i+1) * G.coeff i
  have sumw : ∑ i ∈ range (n+1), w i = (Nat.choose (2*e) e : ℤ) + (q:ℤ)^2 - 2^e - q := by
    have eq (i : ℕ) : w i = G.coeff i ^ 2 + s * (G.coeff i * (-1)^i) := by
      unfold w
      rw [pow_succ]
      ring
    simp_rw [eq,sum_add_distrib,← mul_sum,en,ev']
    linear_combination (-(2:ℤ)^e-(q:ℤ))*ssq
  have zero : w 0 = (q:ℤ)^2 - s*q := by unfold w; rw [h0]; ring
  have hw := sum_erase_add (range (n+1)) w (mem_range.mpr (by omega : 0 < n+1))
  rw [sumw,zero] at hw
  refine ⟨hsign,?_⟩
  change ∑ i ∈ (range (n+1)).erase 0, w i = _
  linear_combination hw

theorem signed_energy {d e q : ℕ} {A B : ℤ[X]} (hd : 0 < d) (he : Even d)
    (ha : A.Monic) (hb : B.Monic) (hf : BinEnergy.poly d e q = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (j : ℕ) (hj : 0 < j) (hj' : j ≤ d*e+1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((Cubic.flip A B).coeff j)^2 - s * ((-1 : ℤ)^(j+1)) * (Cubic.flip A B).coeff j ≤
        (Nat.choose (2*e) e : ℤ) - 2^e - (1-s)*q := by
  let s := A.coeff 0 * (-1 : ℤ)^A.natDegree
  obtain ⟨hs,hsum⟩ := signed_energy_sum hd he ha hb hf hu
  refine ⟨s,hs,?_⟩
  have jm : j ∈ (range (d*e+2)).erase 0 :=
    mem_erase.mpr ⟨hj.ne',mem_range.mpr (by omega)⟩
  have hs2 : s^2 = 1 := by rcases hs with h|h <;> simp [s,h]
  let w (i : ℕ) := (Cubic.flip A B).coeff i ^ 2 - s * (-1)^(i+1) * (Cubic.flip A B).coeff i
  have hw (i : ℕ) : 0 ≤ w i :=
    sign_nonneg _ _ (by rw [mul_pow,hs2,neg_one_square,one_mul])
  exact (single_le_sum (f:=w) (fun i _ => hw i) jm).trans_eq hsum

#print axioms signed_energy_sum
#print axioms signed_energy
end Trinomial
