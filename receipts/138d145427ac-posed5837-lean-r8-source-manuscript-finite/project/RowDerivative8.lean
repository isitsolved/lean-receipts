import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A first-order identity in the rescaled product ring.
The coefficient ring need not be a domain. -/
noncomputable section
open Polynomial
namespace Trinomial.RowDerivative
variable {R : Type*} [CommRing R]
variable {A B U V : R[X]} {u d : ℕ} {s : R}

lemma monic_short (ha : A.Monic) (hu : A.natDegree = u)
    (hd : A ∣ V) (hs : ∀ i, u ≤ i → V.coeff i = 0) : V = 0 := by
  obtain ⟨W,hW⟩ := hd
  by_contra hv
  have hlt := (natDegree_lt_iff_degree_lt hv).mpr ((degree_lt_iff_coeff_zero V u).mpr hs)
  have hw : W ≠ 0 := by intro h; rw [hW,h,mul_zero] at hv; contradiction
  have hne : A.leadingCoeff * W.leadingCoeff ≠ 0 := by
    rw [ha.leadingCoeff,one_mul];exact leadingCoeff_ne_zero.mpr hw
  rw [hW,natDegree_mul' hne,hu] at hlt
  omega

lemma euler_coeff (A : R[X]) (i : ℕ) :
    (X * derivative A).coeff i = A.coeff i * (i:R) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem first_row (hd : 0 < d) (hs : IsUnit s)
    (ha : A.Monic) (hu : A.natDegree = u)
    (hU : ∀ i, u ≤ i → U.coeff i = 0)
    (h0 : A*B = -X^d - C s) (h1 : U*B + A*V = X^d) :
    C (d:R)*U + X*derivative A = C (u:R)*A := by
  let T := C (d:R)*U + X*derivative A - C (u:R)*A
  have hp := congrArg derivative h0
  rw [derivative_mul,map_sub,map_neg,derivative_C,sub_zero,derivative_X_pow] at hp
  have hm : X*X^(d-1) = (X:R[X])^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
  have hB : A ∣ B*T := by
    refine ⟨-(C (d:R)*V + X*derivative B + C (u:R)*B),?_⟩
    unfold T
    linear_combination C (d:R)*h1 + X*hp - C (d:R)*hm
  have hX : A ∣ X^d*T := by
    rw [← h1,add_mul,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right hB U) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hC : A ∣ C s*T := by
    rw [show C s = -X^d-A*B by linear_combination h0, sub_mul,neg_mul]
    exact dvd_sub (dvd_neg.mpr hX) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hdiv : A ∣ T := (hs.map (C : R →+* R[X])).dvd_mul_left.mp hC
  have hT : T = 0 := by
    apply monic_short ha hu hdiv
    intro i hi
    unfold T
    rw [coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,euler_coeff,hU i hi,mul_zero,zero_add]
    rcases hi.eq_or_lt with rfl | h
    · ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)];ring
  exact sub_eq_zero.mp hT

theorem row_constant (hd : 0 < d) (hs : IsUnit s)
    (ha : A.Monic) (hu : A.natDegree = u)
    (hU : ∀ i, u ≤ i → U.coeff i = 0)
    (h0 : A*B = -X^d - C s) (h1 : U*B + A*V = X^d) :
    (d:R)*U.coeff 0 = (u:R)*A.coeff 0 := by
  have h := congrArg (fun P : R[X] => P.coeff 0) (first_row hd hs ha hu hU h0 h1)
  simpa only [coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero] using h

#print axioms first_row
#print axioms row_constant
end Trinomial.RowDerivative

