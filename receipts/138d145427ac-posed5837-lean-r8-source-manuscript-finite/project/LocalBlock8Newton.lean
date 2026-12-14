import TraceWindow
import NewtonGap
import Mathlib.Algebra.Polynomial.Reverse

/-! Newton recurrences in the two directions, with multiplicities and
with the actual constant coefficient in the reciprocal recurrence. -/

noncomputable section
open Polynomial Finset
namespace Trinomial.FiniteApplication

variable {A : ℤ[X]} {n : ℕ}

lemma newton_complex (P : ℂ[X]) (hn : 0 < n) (hd : n ≤ P.natDegree) :
    (n:ℂ)*P.coeff (P.natDegree-n) +
      ∑ i ∈ range n, P.coeff (P.natDegree-i) * NewtonGap.tr P.roots (n-i) = 0 := by
  have hv (i : ℕ) (hi : i ≤ n) :
      P.coeff (P.natDegree-i) = P.leadingCoeff * (-1:ℂ)^i * P.roots.esymm i := by
    rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (Nat.sub_le _ _),
      Nat.sub_sub_self (hi.trans hd)]
  have hr : (∑ i ∈ (range n).erase 0, P.coeff (P.natDegree-i) * NewtonGap.tr P.roots (n-i)) =
      P.leadingCoeff *
        ∑ a ∈ antidiagonal n with a.1 ∈ Set.Ioo 0 n,
          (-1:ℂ)^a.1 * P.roots.esymm a.1 * NewtonGap.tr P.roots a.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun i _ => (i,n-i))
    · intro i hi
      simp only [mem_erase, mem_range] at hi
      simp only [mem_filter, mem_antidiagonal, Set.mem_Ioo]
      omega
    · intro i _ j _ hij
      exact congrArg Prod.fst hij
    · rintro ⟨i,j⟩ hij
      simp only [mem_filter, mem_antidiagonal, Set.mem_Ioo] at hij
      refine ⟨i, by simp only [mem_erase, mem_range]; omega, ?_⟩
      exact Prod.ext rfl (by simp; omega)
    · intro i hi
      have hin := (mem_range.mp (mem_erase.mp hi).2).le
      rw [hv i hin]
      simp only [mul_assoc]
  rw [← Finset.sum_erase_add _ _ (mem_range.mpr hn), hr, hv n le_rfl, Nat.sub_zero,
    Nat.sub_zero, ← leadingCoeff]
  have hi := NewtonGap.newton P.roots n hn
  rw [pow_succ] at hi
  linear_combination P.leadingCoeff * hi

theorem powerTrace_newton (ha : A.Monic) (hn : 0 < n) (hd : n ≤ A.natDegree) :
    (n:ℂ) * (A.coeff (A.natDegree-n):ℂ) +
      ∑ i ∈ range n, (A.coeff (A.natDegree-i):ℂ) * powerTrace (cpoly A).roots (n-i) = 0 := by
  have hd' : n ≤ (cpoly A).natDegree := by rwa [cpoly, ha.natDegree_map]
  have he := newton_complex (cpoly A) hn hd'
  simpa only [cpoly, ha.natDegree_map, coeff_map, Int.coe_castRingHom,
    powerTrace, NewtonGap.tr] using he

lemma reverse_linear {z : ℂ} (hz : z ≠ 0) :
    (X - C z).reverse = C (-z) * (X - C z⁻¹) := by
  have hx : reflect 1 (X : ℂ[X]) = 1 := by
    rw [← pow_one (X : ℂ[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  rw [reverse, natDegree_X_sub_C, reflect_sub, hx, reflect_C, pow_one, map_neg,
    mul_sub, neg_mul, neg_mul, ← map_mul, mul_inv_cancel₀ hz, map_one]
  ring

lemma reverse_product_roots (Z : Multiset ℂ) (hz : 0 ∉ Z) :
    (Z.map (fun z => X-C z)).prod.reverse ≠ 0 ∧
    (Z.map (fun z => X-C z)).prod.reverse.roots = Z.map (fun z => z⁻¹) := by
  induction Z using Multiset.induction_on with
  | empty =>
    have h1 : (1:ℂ[X]).reverse = 1 := by simp [reverse, reflect_one]
    simp [h1]
  | cons z Z ih =>
    have hz' : z ≠ 0 := fun h => hz (by rw [h]; simp)
    obtain ⟨hne,hroots⟩ := ih (fun h => hz (Multiset.mem_cons_of_mem h))
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_linear hz']
    have hprod := mul_ne_zero
      (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hz')) (X_sub_C_ne_zero z⁻¹)) hne
    refine ⟨hprod, ?_⟩
    rw [roots_mul hprod, roots_C_mul _ (neg_ne_zero.mpr hz'), roots_X_sub_C, hroots]
    simp

lemma reverse_roots_complex {P : ℂ[X]} (hp : P.Monic) (h0 : P.coeff 0 ≠ 0) :
    P.reverse.roots = P.roots.map (fun z => z⁻¹) := by
  have hz : 0 ∉ P.roots := by
    rw [mem_roots hp.ne_zero, IsRoot, ← coeff_zero_eq_eval_zero]
    exact h0
  have hh := (reverse_product_roots P.roots hz).2
  rwa [← (IsAlgClosed.splits P).eq_prod_roots_of_monic hp] at hh

theorem inverseTrace_newton (ha : A.Monic) (h0 : A.coeff 0 ≠ 0)
    (hn : 0 < n) (hd : n ≤ A.natDegree) :
    (n:ℂ) * (A.coeff n:ℂ) +
      ∑ i ∈ range n, (A.coeff i:ℂ) * inverseTrace (cpoly A).roots (n-i) = 0 := by
  let P := cpoly A
  have hp : P.Monic := ha.map _
  have hdeg : P.natDegree = A.natDegree := ha.natDegree_map _
  have hp0 : P.coeff 0 ≠ 0 := by
    change (cpoly A).coeff 0 ≠ 0
    rw [cpoly, coeff_map, Int.coe_castRingHom]
    change (A.coeff 0 : ℂ) ≠ 0
    exact_mod_cast h0
  have hr : P.reverse.natDegree = P.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (reverse_natDegree_le _)
    rwa [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
  have hcoef (i : ℕ) (hi : i ≤ n) :
      P.reverse.coeff (P.reverse.natDegree-i) = (A.coeff i : ℂ) := by
    rw [hr, coeff_reverse, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self (hi.trans (hd.trans_eq hdeg.symm))]
    exact coeff_map (Int.castRingHom ℂ) i
  have htr (j : ℕ) : NewtonGap.tr P.reverse.roots j = inverseTrace P.roots j := by
    rw [reverse_roots_complex hp hp0, NewtonGap.tr, Multiset.map_map]
    rfl
  have he := newton_complex P.reverse hn (by rwa [hr,hdeg])
  rw [hcoef n le_rfl] at he
  convert he using 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcoef i (mem_range.mp hi).le, htr]

#print axioms powerTrace_newton
#print axioms inverseTrace_newton
end Trinomial.FiniteApplication

