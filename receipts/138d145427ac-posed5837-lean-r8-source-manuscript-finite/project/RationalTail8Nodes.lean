import RationalTail8

/-!
§12. Evaluation of the second partial fraction sum, and the explicit
node error obtained by applying (24) to (17), (19) and Lemma 3.
-/
noncomputable section
open Finset Polynomial Trinomial.Residues Trinomial.AffineTail Trinomial.ResidueRecovery
namespace Trinomial.RationalTail

def stripModel (P : ℕ → ℝ[X]) (c t : ℝ) (m : ℕ) :=
  ∑ i ∈ range 13, wt i * (c * cont P t (m+i) / (↑(m+i:ℕ):ℝ))

lemma divX_split (p : ℝ[X]) (c t x : ℝ) (hx : 0 < x) :
    c*(p.eval x - t)/x = c*p.divX.eval x + c*(p.eval 0 - t)/x := by
  have he := congrArg (eval x) (divX_mul_X_add p)
  rw [eval_add,eval_mul,eval_C,eval_X,coeff_zero_eq_eval_zero] at he
  field_simp
  linear_combination -c * he

lemma second_copy (P : ℕ → ℝ[X]) (c t : ℝ) (A : ℕ) {r : ℕ} (hr : 0 < r)
    (hp : ∀ i < 12, (P i).natDegree ≤ r)
    {n : ℕ} (hn : 0 < n) (h12 : 12 ∣ n) :
    diff 12 r (stripModel P c t) n = sampled (r+1) A (secondCoeff r c t P) n := by
  rw [diff_bin,second_value]
  simp only [stripModel,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  let p := P (i%12)
  have hd : p.divX.natDegree < r := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have : p.natDegree ≤ r := hp _ (by omega)
    omega
  have hz := eval_bin hd ((n:ℝ)+i)
  conv_rhs =>
    rw [← add_zero (∑ j ∈ range (r+1), c*wt i*((P (i%12)).eval 0-t)*bin r j /
      ((n:ℝ)+i+12*j))]
    rhs
    rw [← mul_zero (c*wt i),← hz,Finset.mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  have hm : (n+12*j+i)%12 = i%12 := by omega
  have hx : (0:ℝ) < ↑(n+12*j+i:ℕ) := by positivity
  rw [cont,hm,divX_split _ _ _ _ hx]
  push_cast
  unfold p
  rw [show (n:ℝ)+12*j+i = n+i+12*j by ring]
  ring

lemma strip_bound (P : ℕ → ℝ[X]) (c t E : ℝ) (a : ℤ → ℝ) (m : ℕ)
    (h : ∀ k : ℕ, m ≤ k → k ≤ m+12 → |a k - c*cont P t k/k| ≤ E) :
    |strip 12 a m - stripModel P c t m| ≤ 12*E := by
  change |(∑ i ∈ range 13, wt i*a ((m:ℤ)+i)) - _| ≤ _
  rw [stripModel,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : 12*E = ∑ i ∈ range 13, wt i * E := by rw [← sum_mul,wt_sum]
  rw [hs]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_pos (wt_pos i),← Nat.cast_add]
  rw [mem_range] at hi
  exact mul_le_mul_of_nonneg_left (h (m+i) (by omega) (by omega)) (wt_pos i).le

def lhsModel (P : ℕ → ℝ[X]) (c t lam u v : ℝ) (m : ℕ) :=
  lam*c*cont P t m + u*m + v

lemma lhs_killed (P : ℕ → ℝ[X]) (c t lam u v : ℝ) {r : ℕ} (hr : 0 < r)
    (hp : ∀ i < 12, (P i).natDegree ≤ r) (n : ℕ) :
    diff 12 (r+1) (lhsModel P c t lam u v) n = 0 := by
  let Q (i : ℕ) := C (lam*c)*(P i - C t) + C u * X + C v
  have hq : ∀ i < 12, (Q i).natDegree ≤ r := by
    intro i hi
    unfold Q
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le (hp i hi) (by simp)))
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
  have he : lhsModel P c t lam u v = cont Q 0 := by
    funext m
    simp [lhsModel,cont,Q]
  rw [he,cont_diff Q hq]

def coeffs (r A : ℕ) (D : ℕ → ℤ) (P : ℕ → ℝ[X]) (c t : ℝ) (k : ℤ) :=
  first r c (patch A D P t) k + secondCoeff r c t P k

def nodeError (r : ℕ) (F E δ : ℝ) := F + 2^r*(12*E) + 2^(r+1)*δ

/-- The explicit uniform estimate required by Lemma 4 at each allowed node.
The error parameters F, E and δ correspond respectively to Lemma 3, (17)
and (19). -/
theorem node_bound {a : ℤ → ℝ} (ha : Summable a) (hb : Summable (moment a))
    (D : ℕ → ℤ) (P : ℕ → ℝ[X]) (c t lam u v F E δ : ℝ)
    {A r : ℕ} (hr : 0 < r) (hp : ∀ i < 12, (P i).natDegree ≤ r)
    {n : ℕ} (hn : 3*A < n) (h12 : 12 ∣ n)
    (h3 : |convolution (zDiff 12 (r+1) (moment a)) n -
      convolution (zDiff 12 (r+1) (oddMoment c (patch A D P t))) n| ≤ F)
    (h17 : ∀ k : ℕ, n ≤ k → k ≤ n+12*(r+1) → |a k - c*cont P t k/k| ≤ E)
    (h19 : ∀ m : ℕ, n ≤ m → m ≤ n+12*(r+1) →
      |(m:ℝ)*convolution a m - lhsModel P c t lam u v m| ≤ δ) :
    |sampled (r+1) A (coeffs r A D P c t) n| ≤ nodeError r F E δ := by
  have hs := diff_error 12 r n (strip 12 a) (stripModel P c t) (12*E)
    (fun m hm hm' => strip_bound P c t E a m
      (fun k hk hk' => h17 k (by omega) (by omega)))
  have hd := diff_error 12 (r+1) n (fun m => (m:ℝ)*convolution a m)
    (lhsModel P c t lam u v) δ h19
  rw [lhs_killed P c t lam u v hr hp,sub_zero,commutator_infinite ha hb 12 (by decide)] at hd
  rw [second_copy P c t A hr hp (by omega) h12] at hs
  have he : sampled (r+1) A (coeffs r A D P c t) n =
      sampled (r+1) A (first r c (patch A D P t)) n +
      sampled (r+1) A (secondCoeff r c t P) n := by
    simp only [sampled_eq,coeffs,add_div,sum_add_distrib]
  rw [he,first_value A D P c t hp hn]
  have ht := (abs_add_le _ _).trans (add_le_add h3 hs)
  rw [← add_sub_add_comm] at ht
  unfold nodeError
  have aux : ∀ x y w z : ℝ, |x-y| ≤ w → |x| ≤ z → |y| ≤ w+z := by
    intro x y w z h1 h2
    rw [show y = x-(x-y) by ring,add_comm w]
    exact (abs_sub _ _).trans (add_le_add h2 h1)
  exact aux _ _ _ _ ht hd

#print axioms second_copy
#print axioms node_bound

end Trinomial.RationalTail
