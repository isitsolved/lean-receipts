import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.NormNum

/-!
# Coefficient estimates for X (X^d + 1)^e − q

The substitution X ↦ X^d preserves the multiset of nonzero coefficients for
d > 0. After shifting by X, the constant perturbation has disjoint support.
-/

noncomputable section
open Polynomial Finset
namespace Trinomial.BinEnergy

def poly (d e q : ℕ) : ℤ[X] := X * (X^d + 1)^e - C (q:ℤ)

lemma coeff_zero (d e q : ℕ) : (poly d e q).coeff 0 = -(q:ℤ) := by
  simp [poly,coeff_zero_eq_eval_zero]

lemma coeff_succ (d e q i : ℕ) (hd : 0 < d) :
    (poly d e q).coeff (i+1) = if d ∣ i then (Nat.choose e (i/d) : ℤ) else 0 := by
  have h : (X^d + 1 : ℤ[X])^e = expand ℤ d ((X+1)^e) := by
    rw [map_pow,map_add,expand_X,map_one]
  rw [poly,coeff_sub,coeff_C,if_neg (Nat.succ_ne_zero i),sub_zero,coeff_X_mul,
    h,coeff_expand hd,coeff_X_add_one_pow]

lemma coeff_step (d e q i : ℕ) (hd : 0 < d) :
    (poly d e q).coeff (d*i+1) = (Nat.choose e i : ℤ) := by
  rw [coeff_succ _ _ _ _ hd,if_pos (dvd_mul_right d i),Nat.mul_div_cancel_left _ hd]

lemma bound (d e q j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    0 ≤ (poly d e q).coeff j ∧ (poly d e q).coeff j ≤ (Nat.choose e (e/2) : ℤ) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [coeff_succ _ _ _ _ hd]
  split_ifs
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.choose_le_middle _ _)⟩
  · exact ⟨le_rfl, Int.natCast_nonneg _⟩

lemma energy_pos (d e q : ℕ) (hd : 0 < d) :
    ∑ i ∈ range (d*e+1), (poly d e q).coeff (i+1) ^ 2 = (Nat.choose (2*e) e : ℤ) := by
  let s := (range (e+1)).image (fun k => d*k)
  have hs : s ⊆ range (d*e+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hk))))
  have hz (i : ℕ) (hi : i ∈ range (d*e+1)) (hni : i ∉ s) :
      (poly d e q).coeff (i+1) ^ 2 = 0 := by
    have h : ¬ d ∣ i := by
      intro hv
      exact hni (mem_image.mpr ⟨i/d,mem_range.mpr <| Nat.lt_succ_of_le <|
        Nat.div_le_of_le_mul (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.mul_div_cancel' hv⟩)
    rw [coeff_succ _ _ _ _ hd,if_neg h,zero_pow (by decide)]
  have hinj : Set.InjOn (fun k => d*k) ↑(range (e+1)) := by
    intro i _ j _ hij
    exact mul_left_cancel₀ hd.ne' hij
  rw [← sum_subset hs hz]
  unfold s
  rw [sum_image hinj,← Nat.sum_range_choose_sq,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_step _ _ _ _ hd,Nat.cast_pow]

lemma energy (d e q : ℕ) (hd : 0 < d) :
    ∑ j ∈ range (d*e+2), (poly d e q).coeff j ^ 2 = (Nat.choose (2*e) e : ℤ) + (q:ℤ)^2 := by
  rw [sum_range_succ' _ (d*e+1),energy_pos d e q hd,coeff_zero,neg_sq]

#print axioms energy
#print axioms bound
end Trinomial.BinEnergy
