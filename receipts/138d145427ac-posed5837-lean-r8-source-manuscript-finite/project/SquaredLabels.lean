import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
namespace Trinomial.SquaredLabels

abbrev F := ZMod 2
abbrev f : F[X] := X^4 - 1
abbrev R := AdjoinRoot f
def y : R := AdjoinRoot.root f

theorem fourth : y^4 = 1 := by
  have h := AdjoinRoot.mk_self (f := f)
  change (AdjoinRoot.mk f) (X^4 - 1) = 0 at h
  rw [map_sub, map_one, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at h
  exact h

theorem square_ne : y^2 ≠ 1 := by
  intro h
  have hd : f ∣ (X^2 - C (1 : F)) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, map_one]
    exact sub_eq_zero.mpr h
  have he := natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero (by decide) _)
  change (X^4- (1 : F[X])).natDegree ≤ _ at he
  rw [← C_1, natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at he
  omega

local instance ntr : Nontrivial R := ⟨_, _, square_ne⟩

local instance ch : CharP R 2 := by
  constructor
  intro n
  rw [← map_natCast (algebraMap F R) n, ← map_zero (algebraMap F R)]
  exact (algebraMap F R).injective.eq_iff.trans (CharP.cast_eq_zero_iff F 2 n)

theorem eval_square (A : R[X]) : (A.eval (y^3))^2 = (A.eval y)^2 := by
  have hq : (y^3)^2 = y^2 := by
    rw [show (y^3)^2 = y^4*y^2 by ring, fourth, one_mul]
  induction A using Polynomial.induction_on' with
  | add P Q hp hq' =>
    simp only [eval_add, ← frobenius_def, map_add] at hp hq' ⊢
    rw [hp, hq']
  | monomial n a =>
    rw [eval_monomial, eval_monomial, mul_pow, mul_pow, pow_right_comm (y^3) n 2,
      hq, pow_right_comm y n 2]

theorem reduction (d : ℕ) (hd : 4 ∣ d) : y^d + 1 = 0 := by
  obtain ⟨m,rfl⟩ := hd
  rw [pow_mul, fourth, one_pow]
  exact CharTwo.add_self_eq_zero _

theorem ratio_square (A : R[X]) (s : ℕ) (hs : Even s) (u : R)
    (ha : IsUnit (A.eval y)) (hu : u * A.eval y = y^s * A.eval (y^3)) :
    u^2 = 1 := by
  apply (ha.pow 2).mul_right_cancel
  have hp : (y^s)^2 = 1 := by
    obtain ⟨m,hm⟩ := hs
    rw [hm, ← pow_mul, show (m+m)*2 = 4*m by omega, pow_mul, fourth, one_pow]
  rw [← mul_pow, hu, mul_pow, hp, eval_square]

/-- The equation U(Y)U(-Y) = ±Y² is impossible after reduction to the
fourth root ring in characteristic two. In this ring Y⁻¹ = Y³. -/
theorem parity_obstruction (A : R[X]) (s : ℕ) (hs : Even s)
    (U : R[X]) (ha : IsUnit (A.eval y))
    (hu : U.eval y * A.eval y = y^s * A.eval (y^3)) :
    ¬ (U.eval y * U.eval (-y) = y^2 ∨ U.eval y * U.eval (-y) = -(y^2)) := by
  rw [CharTwo.neg_eq y, CharTwo.neg_eq (y^2), or_self, ← sq,
    ratio_square A s hs _ ha hu]
  exact Ne.symm square_ne

#print axioms fourth
#print axioms square_ne
#print axioms eval_square
#print axioms reduction
#print axioms ratio_square
#print axioms parity_obstruction
end Trinomial.SquaredLabels
