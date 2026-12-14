import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Minpoly.Finite

/-!
A kernel-checked reduction of the irreducibility problem to a trinomial.
This file does not assume primality or restrictions on the exponents.
-/
noncomputable section
open Polynomial IntermediateField
namespace Trinomial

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
theorem reduction (d : ℕ) (hd : d ≠ 0) (m : ℕ) (a : ℚ) (ha : a ≠ 0) :
    Irreducible (X * (X^d + 1)^m - C a : ℚ[X]) ↔
    Irreducible (X^(d*m+1) - X^(d*m) - C (a^d) : ℚ[X]) := by
  have deglt {p q : ℚ[X]} (h : p.natDegree < q.natDegree) : p.degree < q.degree :=
    lt_of_not_ge fun h' => (not_le.mpr h) (natDegree_le_natDegree h')
  have hbase : (X^d + 1 : ℚ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℚ) (n := d) hd)
  have hp := (monic_X (R := ℚ)).mul (hbase.pow m)
  have dp : (X * (X^d + 1)^m : ℚ[X]).natDegree = d*m+1 := by
    have hb : (X^d + 1 : ℚ[X]).natDegree = d := by
      simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℚ)) (n := d))
    rw [natDegree_mul X_ne_zero (hbase.pow m).ne_zero, natDegree_X, natDegree_pow, hb, mul_comm m d]
    omega
  have hm : (X * (X^d + 1)^m - C a : ℚ[X]).Monic :=
    hp.sub_of_left (deglt (by rw [natDegree_C,dp]; omega))
  have lt : (X^(d*m) : ℚ[X]).natDegree < (X^(d*m+1) : ℚ[X]).natDegree := by
    simp
  have dt : (X^(d*m+1) - X^(d*m) : ℚ[X]).natDegree = d*m+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_X_pow]
  have ht : (X^(d*m+1) - X^(d*m) - C (a^d) : ℚ[X]).Monic :=
    ((monic_X_pow _).sub_of_left (deglt lt)).sub_of_left
      (deglt (by rw [natDegree_C,dt]; omega))
  constructor
  · refine transfer _ _ ht hm (by rw [natDegree_sub_C,dt]; omega)
      (by rw [natDegree_sub_C,natDegree_sub_C,dt,dp]) ?_
    intro K inst alg y hy
    simp only [map_sub, map_pow, aeval_X, aeval_C] at hy
    let b := algebraMap ℚ K a
    have hb : b ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr ha
    have he : (y^m)^d * (y-1) = b^d := by
      change y^(d*m+1) - y^(d*m) - b^d = 0 at hy
      rw [pow_succ, mul_comm d m, pow_mul] at hy
      linear_combination hy
    have hne : y^m ≠ 0 := by
      intro h
      rw [h, zero_pow hd, zero_mul] at he
      exact pow_ne_zero d hb he.symm
    have hsq : (b / y^m)^d + 1 = y := by
      rw [div_pow, ← he, mul_comm ((y^m)^d), mul_div_cancel_right₀ _ (pow_ne_zero d hne)]
      ring
    refine ⟨b / y^m, ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, hsq]
    rw [div_mul_cancel₀ _ hne]
    exact sub_self b
  · refine transfer _ _ hm ht (by rw [natDegree_sub_C,dp]; omega)
      (by rw [natDegree_sub_C,natDegree_sub_C,dt,dp]) ?_
    intro K inst alg x hx
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one] at hx
    refine ⟨x^d + 1, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [pow_succ, mul_comm d m, pow_mul, ← sub_eq_zero.mp hx, mul_pow]
    ring

theorem quadratic_factor (d : ℕ) (hd : d % 6 = 5) :
    (X^2 - 3*X + 3 : ℚ[X]) ∣ X^(2*d+1) - X^(2*d) - (3 : ℚ[X])^d := by
  let z : ℚ[X] := X-1
  let Q : ℚ[X] := X^2 - 3*X + 3
  have h₁ : Q ∣ (X : ℚ[X])^2 - 3*z := by
    unfold Q z
    exact dvd_of_eq (by ring)
  have h₂ : Q ∣ z^6 - 1 := by
    use (z+1)*(z^3-1)
    unfold Q z
    ring
  have hp : Q ∣ (X^2 : ℚ[X])^d - (3*z)^d :=
    h₁.trans (sub_dvd_pow_sub_pow _ _ d)
  have hz : Q ∣ z^(d+1) - 1 := by
    rw [show d+1 = 6*((d+1)/6) by omega, pow_mul]
    simpa using h₂.trans (sub_dvd_pow_sub_pow (z^6) 1 ((d+1)/6))
  have h := dvd_add (dvd_mul_of_dvd_left hp z) (dvd_mul_of_dvd_right hz (3^d))
  change Q ∣ _
  convert h using 1
  unfold z
  rw [mul_pow, ← pow_mul, pow_succ, pow_succ (X-1)]
  ring

theorem quadratic_factor_plus (d : ℕ) (hd : d % 6 = 2) :
    (X^2 - 3*X + 3 : ℚ[X]) ∣ X^(2*d+1) - X^(2*d) + (3 : ℚ[X])^d := by
  let z : ℚ[X] := X-1
  let Q : ℚ[X] := X^2 - 3*X + 3
  have h₁ : Q ∣ (X : ℚ[X])^2 - 3*z := by
    unfold Q z
    exact dvd_of_eq (by ring)
  have h₂ : Q ∣ z^6 - 1 := by
    use (z+1)*(z^3-1)
    unfold Q z
    ring
  have hp : Q ∣ (X^2 : ℚ[X])^d - (3*z)^d :=
    h₁.trans (sub_dvd_pow_sub_pow _ _ d)
  have hz : Q ∣ z^(d+1) + 1 := by
    have h₃ : Q ∣ z^3 + 1 := by
      use z+1
      unfold Q z
      ring
    have ht : Q ∣ z^(6*(d/6)) - 1 := by
      rw [pow_mul]
      simpa using h₂.trans (sub_dvd_pow_sub_pow (z^6) 1 (d/6))
    rw [show d+1 = 6*(d/6)+3 by omega, pow_add]
    convert dvd_add (dvd_mul_of_dvd_right ht (z^3)) h₃ using 1
    ring
  have h := dvd_add (dvd_mul_of_dvd_left hp z) (dvd_mul_of_dvd_right hz (3^d))
  change Q ∣ _
  convert h using 1
  unfold z
  rw [mul_pow, ← pow_mul, pow_succ, pow_succ (X-1)]
  ring

#print axioms quadratic_factor_plus
#print axioms reduction
#print axioms quadratic_factor
end Trinomial
