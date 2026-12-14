import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Inductions
import ResidueRecoveryZero
import AffineTailModel

/-!
§§11–12. The odd extension and both tails, on the full integer lattice.
Here h = r+1. Polynomial values at zero may be nonintegral away from
residue class zero.
-/
noncomputable section
open Finset Polynomial Trinomial.Residues Trinomial.AffineTail Trinomial.ResidueRecovery
namespace Trinomial.RationalTail

def bin (r j : ℕ) : ℝ := (-1:ℝ)^(r-j)*r.choose j

lemma diff_bin (r n : ℕ) (f : ℕ → ℝ) :
    diff 12 r f n = ∑ j ∈ range (r+1), bin r j * f (n+12*j) := by
  have he : diff 12 r f = (fwdDiff 12)^[r] f := by
    induction r with
    | zero => rfl
    | succ r ih =>
      funext m
      rw [diff,ih,Function.iterate_succ_apply']
      rfl
  rw [he,fwdDiff_iter_eq_sum_shift]
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,smul_eq_mul,bin,Nat.mul_comm 12]

lemma eval_bin {r : ℕ} {p : ℝ[X]} (hp : p.natDegree < r) (x : ℝ) :
    (∑ j ∈ range (r+1), bin r j * p.eval (x+12*j)) = 0 := by
  let q := p.comp (C x + C 12 * X)
  have hq : q.natDegree < r := by
    have hl : (C x + C 12 * X).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    unfold q
    rw [natDegree_comp]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) (by simpa using hp)
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hq) (0:ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simpa only [q,eval_comp,eval_add,eval_C,eval_mul,eval_X,zero_add,nsmul_eq_mul,
    zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,mul_one,Pi.zero_apply,bin] using hz

/-- Quasi-polynomial continuation on all progressions. -/
def cont (P : ℕ → ℝ[X]) (t : ℝ) (n : ℕ) : ℝ := (P (n%12)).eval (n:ℝ) - t

lemma cont_diff (P : ℕ → ℝ[X]) {r : ℕ} (hp : ∀ i < 12, (P i).natDegree ≤ r)
    (t : ℝ) (n : ℕ) : diff 12 (r+1) (cont P t) n = 0 := by
  rw [diff_bin]
  have h : (P (n%12) - C t).natDegree < r+1 :=
    Nat.lt_succ_of_le (natDegree_sub_le _ _ |>.trans (max_le (hp _ (by omega)) (by simp)))
  refine Eq.trans (sum_congr rfl ?_) (eval_bin h n)
  intro j _
  simp [cont]

/-- Positive branch of the manuscript's auxiliary sequence, before scaling by c. -/
def patch (A : ℕ) (D : ℕ → ℤ) (P : ℕ → ℝ[X]) (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n < 3*A then (D n:ℝ)-t else cont P t n

lemma tail (A : ℕ) (D : ℕ → ℤ) (P : ℕ → ℝ[X]) (t : ℝ) {n : ℕ} (hn : 3*A < n) :
    patch A D P t n = cont P t n := by
  rw [patch,if_neg (by omega),if_neg (by omega)]

def oddMoment (c : ℝ) (f : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then c*f k.toNat else -(c*f (-k).toNat)

lemma positive (c : ℝ) (f : ℕ → ℝ) (h n : ℕ) :
    zDiff 12 h (oddMoment c f) n = c * diff 12 h f n := by
  induction h generalizing n with
  | zero => simp [zDiff,diff,oddMoment]
  | succ h ih =>
    rw [zDiff,diff,← Nat.cast_add,ih,ih,mul_sub]

lemma negative (c : ℝ) (f : ℕ → ℝ) (h n : ℕ) (hn : 0 < n) :
    zDiff 12 h (oddMoment c f) (-(n:ℤ) - 12*h) =
      (-1:ℝ)^(h+1) * (c * diff 12 h f n) := by
  induction h generalizing n with
  | zero =>
    simp [zDiff,diff,oddMoment,hn.ne']
  | succ h ih =>
    rw [zDiff,show -(n:ℤ)-12*(↑(h+1):ℤ)+(↑(12:ℕ):ℤ) = -↑n-12*↑h by omega,
      show -(n:ℤ)-12*(↑(h+1):ℤ) = -↑(n+12:ℕ)-12*↑h by omega,
      ih n hn,ih (n+12) (by omega),diff,pow_succ _ (h+1)]
    ring

def poles (h A : ℕ) := Icc (-12*(h:ℤ)-3*A) (3*(A:ℤ))

lemma supported (A : ℕ) (D : ℕ → ℤ) (P : ℕ → ℝ[X]) (c t : ℝ)
    {r : ℕ} (hp : ∀ i < 12, (P i).natDegree ≤ r) (k : ℤ) (hk : k ∉ poles (r+1) A) :
    zDiff 12 (r+1) (oddMoment c (patch A D P t)) k = 0 := by
  have hz : ∀ n, 3*A < n → diff 12 (r+1) (patch A D P t) n = 0 := by
    intro n hn
    rw [diff_congr 12 (r+1) n _ (cont P t) (fun m hm => tail A D P t (by omega)),
      cont_diff P hp t n]
  simp only [poles,mem_Icc] at hk
  by_cases h : 0 ≤ k
  · rw [← Int.toNat_of_nonneg h,positive,hz _ (by omega),mul_zero]
  · let n := (-k-12*(r+1:ℤ)).toNat
    have hn : 3*A < n := by unfold n; omega
    rw [show k = -(n:ℤ)-12*(↑(r+1):ℤ) by unfold n;omega,
      negative _ _ _ _ (by omega),hz n hn,mul_zero,mul_zero]

#print axioms supported

lemma sampled_eq (h A : ℕ) (u : ℤ → ℝ) (n : ℕ) :
    sampled h A u n = ∑ k ∈ poles h A, u k / ((n:ℝ)-k) := by
  unfold sampled frac
  refine sum_bij (fun i _ => pole h A i) ?_ ?_ ?_ (fun i _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    rw [poles,mem_Icc,pole]
    omega
  · intro i _ j _ he
    unfold pole at he
    omega
  · intro k hk
    rw [poles,mem_Icc] at hk
    exact ⟨(k+12*h+3*A).toNat,by rw [mem_range];omega,by unfold pole;omega⟩

def first (r : ℕ) (c : ℝ) (f : ℕ → ℝ) (k : ℤ) :=
  zDiff 12 (r+1) (oddMoment c f) k / 2

theorem first_value (A : ℕ) (D : ℕ → ℤ) (P : ℕ → ℝ[X]) (c t : ℝ)
    {r : ℕ} (hp : ∀ i < 12, (P i).natDegree ≤ r)
    {n : ℕ} (hn : 3*A < n) :
    sampled (r+1) A (first r c (patch A D P t)) n =
      convolution (zDiff 12 (r+1) (oddMoment c (patch A D P t))) n := by
  rw [sampled_eq,convolution,tsum_eq_sum (s := poles (r+1) A) (fun k hk => by
    rw [supported A D P c t hp k hk,mul_zero])]
  refine sum_congr rfl ?_
  intro k hk
  rw [poles,mem_Icc] at hk
  have hn' : (k:ℝ) < n := by exact_mod_cast (by omega : k < (n:ℤ))
  rw [kernel,abs_of_pos (sub_pos.mpr hn'),first,div_mul_eq_div_div]
  ring

/-- Coefficient of 1/(x-k) in R₂. Terms at a repeated pole are added. -/
def secondCoeff (r : ℕ) (c t : ℝ) (P : ℕ → ℝ[X]) (k : ℤ) :=
  ∑ i ∈ range 13, ∑ j ∈ range (r+1),
    if k = -(i:ℤ)-12*j then c*wt i*((P (i%12)).eval 0-t)*bin r j else 0

lemma second_value (r A : ℕ) (c t : ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    sampled (r+1) A (secondCoeff r c t P) n =
      ∑ i ∈ range 13, ∑ j ∈ range (r+1),
        c*wt i*((P (i%12)).eval 0-t)*bin r j / ((n:ℝ)+i+12*j) := by
  rw [sampled_eq]
  simp only [secondCoeff,Finset.sum_div,ite_div,zero_div]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hi hj
  have hk : -(i:ℤ)-12*j ∈ poles (r+1) A := by rw [poles,mem_Icc]; omega
  rw [sum_ite_eq',if_pos hk]
  push_cast
  ring

#print axioms first_value
#print axioms second_value

end Trinomial.RationalTail

