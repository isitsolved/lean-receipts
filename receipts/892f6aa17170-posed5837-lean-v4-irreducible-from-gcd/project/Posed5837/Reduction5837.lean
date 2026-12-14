import Mathlib

/-!
A kernel-checked reduction of the irreducibility problem to a trinomial.
This file does not assume primality or restrictions on the exponents.
-/
noncomputable section
open Polynomial IntermediateField
namespace Posed5837

private theorem transfer (f g : ℚ[X]) (hf : f.Monic) (hg : g.Monic)
    (hf0 : f.natDegree ≠ 0) (hd : f.natDegree = g.natDegree)
    (transport : ∀ (K : Type) [Field K] [Algebra ℚ K] (x : K),
      aeval x f = 0 → ∃ y : K, aeval y g = 0)
    (hirr : Irreducible g) : Irreducible f := by
  have hdf : f.degree ≠ 0 := by
    simpa using (degree_ne_of_natDegree_ne hf0)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) f hdf
  have hi : IsIntegral ℚ x := ⟨f,hf,hx⟩
  let K := ℚ⟮x⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let x' : K := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hx' : aeval x' f = 0 := by
    apply K.val.injective
    rw [map_zero]
    exact (aeval_algHom_apply K.val x' f).symm.trans hx
  obtain ⟨y,hy⟩ := transport K x' hx'
  have eqg := minpoly.eq_of_irreducible_of_monic hirr hy hg
  have le : f.natDegree ≤ (minpoly ℚ x).natDegree := by
    rw [hd, eqg, ← IntermediateField.adjoin.finrank hi]
    exact minpoly.natDegree_le y
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hf (minpoly.dvd ℚ x hx) le]
  exact minpoly.irreducible hi

/-- The reduction used here holds for every nonzero rational constant. -/
theorem trinomial_iff (m : ℕ) (a : ℚ) (ha : a ≠ 0) :
    Irreducible (X * (X^2 + 1)^m + C a : ℚ[X]) ↔
    Irreducible (X^(2*m+1) - X^(2*m) - C (a^2) : ℚ[X]) := by
  have deglt {p q : ℚ[X]} (h : p.natDegree < q.natDegree) : p.degree < q.degree :=
    lt_of_not_ge fun h' => (not_le.mpr h) (natDegree_le_natDegree h')
  have hbase : (X^2 + 1 : ℚ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℚ) (n := 2) (by decide))
  have hp := (monic_X (R := ℚ)).mul (hbase.pow m)
  have dp : (X * (X^2 + 1)^m : ℚ[X]).natDegree = 2*m+1 := by
    have hb : (X^2 + 1 : ℚ[X]).natDegree = 2 := by
      simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℚ)) (n := 2))
    rw [natDegree_mul X_ne_zero (hbase.pow m).ne_zero, natDegree_X, natDegree_pow, hb]
    omega
  have hm : (X * (X^2 + 1)^m + C a : ℚ[X]).Monic :=
    hp.add_of_left (deglt (by rw [natDegree_C,dp]; omega))
  have lt : (X^(2*m) : ℚ[X]).natDegree < (X^(2*m+1) : ℚ[X]).natDegree := by
    simp
  have dt : (X^(2*m+1) - X^(2*m) : ℚ[X]).natDegree = 2*m+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_X_pow]
  have ht : (X^(2*m+1) - X^(2*m) - C (a^2) : ℚ[X]).Monic :=
    ((monic_X_pow _).sub_of_left (deglt lt)).sub_of_left
      (deglt (by rw [natDegree_C,dt]; omega))
  constructor
  · refine transfer _ _ ht hm (by rw [natDegree_sub_C,dt]; omega)
      (by rw [natDegree_sub_C,dt,natDegree_add_C,dp]) ?_
    intro K inst alg y hy
    simp only [map_sub, map_pow, aeval_X, aeval_C] at hy
    let b := algebraMap ℚ K a
    have hb : b ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr ha
    have he : (y^m)^2 * (y-1) = b^2 := by
      change y^(2*m+1) - y^(2*m) - b^2 = 0 at hy
      rw [pow_succ, mul_comm 2 m, pow_mul] at hy
      linear_combination hy
    have hne : y^m ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
      exact pow_ne_zero 2 hb he.symm
    have hsq : (-b / y^m)^2 + 1 = y := by
      rw [div_pow, neg_sq, ← he, mul_comm ((y^m)^2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
      ring
    refine ⟨-b / y^m, ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, hsq]
    rw [div_mul_cancel₀ _ hne]
    exact neg_add_cancel b
  · refine transfer _ _ hm ht (by rw [natDegree_add_C,dp]; omega)
      (by rw [natDegree_sub_C,dt,natDegree_add_C,dp]) ?_
    intro K inst alg x hx
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one] at hx
    refine ⟨x^2 + 1, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [pow_succ, mul_comm 2 m, pow_mul, show algebraMap ℚ K a = -(x * (x^2+1)^m) from
      eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)]
    ring

#print axioms trinomial_iff
end Posed5837
