import RCore
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.Ring.Real

/-!
The infinite product is taken in the topology of coefficientwise convergence.
Its coefficients are exactly constant after the appropriate finite truncation.
-/
namespace BinaryHan

open Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

/-- The factor at binary scale k. -/
def binaryFactor (c : ℝ) (k : ℕ) : PowerSeries ℝ :=
  1 + C (2 : ℝ) * X^(2^k) + C c * X^(2^(k+1))

def binaryTrunc (c : ℝ) (m : ℕ) : PowerSeries ℝ :=
  ∏ k ∈ Finset.range m, binaryFactor c k

/-- The unshifted Mahler product. -/
def binaryProduct (c : ℝ) : PowerSeries ℝ := ∏' k : ℕ, binaryFactor c k

/-- Coefficient n of the shifted series xG from Part E. -/
def productMoment (c : ℝ) (n : ℕ) : ℝ :=
  coeff n (X * binaryProduct c)

private lemma factor_coeff (c : ℝ) (k n : ℕ) (p : PowerSeries ℝ) :
    coeff n (binaryFactor c k * p) =
      coeff n p +
      2*(if 2^k ≤ n then coeff (n-2^k) p else 0) +
      c*(if 2^(k+1) ≤ n then coeff (n-2^(k+1)) p else 0) := by
  simp only [binaryFactor, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul']

private lemma tail_coeff (c : ℝ) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, n < 2^k) (p : PowerSeries ℝ) :
    coeff n ((∏ k ∈ s, binaryFactor c k)*p) = coeff n p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have h := hs k (Finset.mem_insert_self k s)
    have h' : n < 2^(k+1) := by rw [pow_succ]; omega
    rw [Finset.prod_insert hk, mul_assoc, factor_coeff, if_neg (not_le.mpr h),
      if_neg (not_le.mpr h'), mul_zero, add_zero, mul_zero, add_zero]
    exact ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))

private lemma stable_coeff (c : ℝ) (n m : ℕ) (hm : n < 2^m)
    (s : Finset ℕ) (hs : Finset.range m ⊆ s) :
    coeff n (∏ k ∈ s, binaryFactor c k) = coeff n (binaryTrunc c m) := by
  rw [← Finset.prod_sdiff (f:=binaryFactor c) hs]
  apply tail_coeff
  intro k hk
  have h := (Finset.mem_sdiff.mp hk).2
  rw [Finset.mem_range] at h
  exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

private lemma prod_mk (c : ℝ) :
    HasProd (binaryFactor c) (PowerSeries.mk (fun n => coeff n (binaryTrunc c n))) := by
  change Tendsto (fun s : Finset ℕ => ∏ k ∈ s, binaryFactor c k) atTop
    (𝓝 (PowerSeries.mk (fun n => coeff n (binaryTrunc c n))))
  rw [tendsto_iff_coeff_tendsto]
  intro n
  rw [coeff_mk]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Finset.range n, ?_⟩)
  intro s hs
  exact (stable_coeff c n n Nat.lt_two_pow_self s hs).symm

/-- Convergence over all finite subsets of the factors, ordered by inclusion. -/
theorem binary_hasProd (c : ℝ) : HasProd (binaryFactor c) (binaryProduct c) := by
  rw [binaryProduct, (prod_mk c).tprod_eq]
  exact prod_mk c

/-- The first m factors determine every coefficient strictly below degree 2^m. -/
theorem coeff_binaryProduct (c : ℝ) (n m : ℕ) (hm : n < 2^m) :
    coeff n (binaryProduct c) = coeff n (binaryTrunc c m) := by
  rw [binaryProduct, (prod_mk c).tprod_eq, coeff_mk]
  let s := Finset.range n ∪ Finset.range m
  exact (stable_coeff c n n Nat.lt_two_pow_self s Finset.subset_union_left).symm.trans
    (stable_coeff c n m hm s Finset.subset_union_right)

private def binaryTail (c : ℝ) (m : ℕ) : PowerSeries ℝ :=
  ∏ k ∈ Finset.range m, binaryFactor c (k+1)

private lemma trunc_succ (c : ℝ) (m : ℕ) :
    binaryTrunc c (m+1) = binaryFactor c 0 * binaryTail c m := by
  rw [binaryTrunc, Finset.prod_range_succ', binaryTail, mul_comm]

/-- The product with its first factor omitted has just the even coefficients
of a series obtained by substituting X² for X. -/
private lemma tail_split (c : ℝ) (m n : ℕ) :
    coeff (2*n) (binaryTail c m) = coeff n (binaryTrunc c m) ∧
    coeff (2*n+1) (binaryTail c m) = 0 := by
  induction m generalizing n with
  | zero => simp [binaryTail, binaryTrunc, coeff_one]
  | succ m ih =>
    have he (k : ℕ) :
        (if 2^(k+1) ≤ 2*n then coeff (2*n-2^(k+1)) (binaryTail c m) else 0) =
        (if 2^k ≤ n then coeff (n-2^k) (binaryTrunc c m) else 0) := by
      rw [pow_succ']
      split
      · rw [if_pos (by omega), show 2*n-2*2^k = 2*(n-2^k) by omega, (ih _).1]
      · rw [if_neg (by omega)]
    have ho (k : ℕ) :
        (if 2^(k+1) ≤ 2*n+1 then coeff (2*n+1-2^(k+1)) (binaryTail c m) else 0) = 0 := by
      rw [pow_succ']
      split
      · rw [show 2*n+1-2*2^k = 2*(n-2^k)+1 by omega, (ih _).2]
      · rfl
    have ht : binaryTail c (m+1) = binaryFactor c (m+1) * binaryTail c m := by
      rw [binaryTail, binaryTail, Finset.prod_range_succ, mul_comm]
    have hg : binaryTrunc c (m+1) = binaryFactor c m * binaryTrunc c m := by
      rw [binaryTrunc, binaryTrunc, Finset.prod_range_succ, mul_comm]
    rw [ht, hg]
    constructor
    · rw [factor_coeff, factor_coeff, (ih n).1, he m, he (m+1)]
    · rw [factor_coeff, (ih n).2, ho m, ho (m+1)]
      ring

private lemma trunc_even (c : ℝ) (m k : ℕ) :
    coeff (2*(k+1)) (binaryTrunc c (m+1)) =
      coeff (k+1) (binaryTrunc c m) + c*coeff k (binaryTrunc c m) := by
  rw [trunc_succ, factor_coeff, pow_zero, pow_one, if_pos (by omega), if_pos (by omega),
    (tail_split c m (k+1)).1, show 2*(k+1)-1 = 2*k+1 by omega, (tail_split c m k).2,
    show 2*(k+1)-2=2*k by omega, (tail_split c m k).1, mul_zero, add_zero]

private lemma trunc_odd (c : ℝ) (m k : ℕ) :
    coeff (2*k+1) (binaryTrunc c (m+1)) = 2*coeff k (binaryTrunc c m) := by
  rw [trunc_succ, factor_coeff, pow_zero, pow_one, (tail_split c m k).2,
    if_pos (by omega), Nat.add_sub_cancel, (tail_split c m k).1]
  split
  · rw [show 2*k+1-2=2*(k-1)+1 by omega, (tail_split c m (k-1)).2]
    ring
  · ring

private lemma coeff_even (c : ℝ) (k : ℕ) :
    coeff (2*(k+1)) (binaryProduct c) =
      coeff (k+1) (binaryProduct c) + c*coeff k (binaryProduct c) := by
  let m := 2*(k+1)
  have h : m < 2^m := Nat.lt_two_pow_self
  rw [coeff_binaryProduct c (2*(k+1)) (m+1) (by rw [pow_succ]; unfold m at *; omega),
    trunc_even, coeff_binaryProduct c (k+1) m (by unfold m at *; omega),
    coeff_binaryProduct c k m (by unfold m at *; omega)]

private lemma coeff_odd (c : ℝ) (k : ℕ) :
    coeff (2*k+1) (binaryProduct c) = 2*coeff k (binaryProduct c) := by
  have h : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  rw [coeff_binaryProduct c (2*k+1) (k+1+1) (by rw [pow_succ]; omega),
    trunc_odd, coeff_binaryProduct c k (k+1) (by omega)]

lemma productMoment_succ (c : ℝ) (n : ℕ) :
    productMoment c (n+1) = coeff n (binaryProduct c) := by
  simpa only [productMoment, pow_one] using coeff_X_pow_mul (binaryProduct c) 1 n

/-- The coefficient sequence of the infinite product has exactly the required moments. -/
theorem product_moments (c : ℝ) : Moments c (productMoment c) := by
  have h0 : productMoment c 0 = 0 := by simp [productMoment, coeff_zero_eq_constantCoeff]
  have h1 : productMoment c 1 = 1 := by
    rw [productMoment_succ c 0, coeff_binaryProduct c 0 0 (by decide)]
    simp [binaryTrunc]
  refine ⟨h0, h1, ?_, ?_⟩
  · rintro (_|k)
    · simp [h0]
    · rw [show 2*(k+1)=2*k+1+1 by omega, productMoment_succ, productMoment_succ, coeff_odd]
  · rintro (_|k)
    · simp [h0]
    · rw [productMoment_succ, productMoment_succ, productMoment_succ, coeff_even]

end
end BinaryHan
