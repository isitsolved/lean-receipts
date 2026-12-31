import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Physics.Analysis.Polynomials
import Physics.Analysis.Symmetry

section
/-! The unbounded spectral sequence needs only one harmonic generator and
two quadratic identities, rather than a classification of spherical harmonics. -/

namespace FieldTheory.Scalar.HarmonicPowers

open scoped BigOperators

variable {I A : Type*} [Fintype I] [CommRing A]

def squareSum (D : I → Derivation ℤ A A) (f : A) : A := ∑ i, D i (D i f)

def cross (D : I → Derivation ℤ A A) (f g : A) : A := ∑ i, D i f * D i g

theorem squareSum_mul (D : I → Derivation ℤ A A) (f g : A) :
    squareSum D (f*g) = f*squareSum D g + g*squareSum D f + 2*cross D f g := by
  simp only [squareSum, cross, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(D i).leibniz]
  simp only [smul_eq_mul, map_add, (D i).leibniz]
  ring

theorem cross_pow (D : I → Derivation ℤ A A) (z : A) (n : ℕ) :
    cross D z (z^n) = (n : A) * z^(n-1) * cross D z z := by
  simp only [cross, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(D i).leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

/-- One harmonic coordinate generates the whole sequence of Casimir
eigenvalues n(n+d−1). On the sphere this coordinate is x₁+i x₂. -/
theorem harmonic_power_scaled (D : I → Derivation ℤ A A) (z d s : A)
    (h₁ : squareSum D z = -s*d*z) (h₂ : cross D z z = -s*z^2) (n : ℕ) :
    squareSum D (z^n) = -s * (n : A) * ((n : A)+d-1) * z^n := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [pow_succ, squareSum_mul, h₁, ih]
    have hc : cross D (z ^ n) z = cross D z (z ^ n) := by
      simp [cross, mul_comm]
    rw [hc, cross_pow, h₂]
    by_cases H : n = 0
    · subst n
      simp
    · have hp : z^(n-1)*z^2 = z^n*z := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [show (n : A) * z ^ (n-1) * (-s*z^2) =
        -s * (n : A) * (z ^ (n-1) * z ^ 2) by ring, hp]
      push_cast
      ring

end FieldTheory.Scalar.HarmonicPowers
end

section
/-! Scalar round modes: actual polynomial rotation fields in any ambient
dimension. Ordered pairs double the Casimir, avoiding any ordering choices. -/
namespace FieldTheory.Scalar.RotationCore

open MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev P (ι : Type*) := MvPolynomial ι ℂ

noncomputable def rotation (i j : ι) : Derivation ℤ (P ι) (P ι) :=
  ((X i : P ι) • pderiv j - (X j : P ι) • pderiv i : Derivation ℂ (P ι) (P ι)).restrictScalars ℤ

noncomputable def linear (c : ι → ℂ) : P ι := ∑ i, C (c i) * X i

omit [Fintype ι] [DecidableEq ι] in
theorem rotation_apply (i j : ι) (f : P ι) :
    rotation i j f = X i * pderiv j f - X j * pderiv i f := rfl

theorem derivative_linear (c : ι → ℂ) (i : ι) :
    pderiv i (linear c) = C (c i) := by
  simp [linear, map_sum, Pi.single_apply, mul_ite]

theorem rotation_linear (c : ι → ℂ) (i j : ι) :
    rotation i j (linear c) = X i * C (c j) - X j * C (c i) := by
  rw [rotation_apply, derivative_linear, derivative_linear]

theorem rotation_squared_linear (c : ι → ℂ) (i j : ι) :
    rotation i j (rotation i j (linear c)) =
      -(X i * C (c i)) - X j * C (c j) +
      (if i = j then 2 * (X i * C (c i)) else 0) := by
  by_cases h : i = j
  · subst j
    rw [rotation_linear, sub_self, map_zero]
    simp
    ring
  · have hj : j ≠ i := Ne.symm h
    rw [rotation_linear, rotation_apply]
    simp [map_sub, h, hj]

theorem ordered_squared_linear (c : ι → ℂ) :
    (∑ i, ∑ j, rotation i j (rotation i j (linear c))) =
      -(2 * ((Fintype.card ι : P ι) - 1)) * linear c := by
  simp only [rotation_squared_linear, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  unfold linear
  simp only [mul_comm (X _) (C _)]
  ring

theorem ordered_gradient_square (c : ι → ℂ)
    (null : (∑ i, (C (c i) : P ι)^2) = 0) :
    (∑ i, ∑ j, (rotation i j (linear c))^2) = -2 * (linear c)^2 := by
  simp only [rotation_linear]
  calc
    _ = (∑ i : ι, ∑ j : ι, (X i ^ 2 * (C (c j)) ^ 2 -
        2 * (X i * C (c i)) * (X j * C (c j)) +
        X j ^ 2 * (C (c i)) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = -2 * (linear c)^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, null, mul_zero, zero_sub,
        add_zero, linear]
      simp only [mul_comm (X _) (C _)]
      ring_nf
      simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring

open FieldTheory.Scalar.HarmonicPowers in
/-- The ordered-pair sum is twice the round Casimir. A null linear
generator and each of its powers are explicit eigenpolynomials. -/
theorem ordered_rotation_eigenpolynomial (c : ι → ℂ)
    (null : (∑ i, (C (c i) : P ι)^2) = 0) (n : ℕ) :
    (∑ i, ∑ j, rotation i j (rotation i j ((linear c)^n))) =
      -2 * (n : P ι) * ((n : P ι) + (Fintype.card ι : P ι) - 2) * (linear c)^n := by
  let D : ι × ι → Derivation ℤ (P ι) (P ι) := fun p => rotation p.1 p.2
  have h₁ : squareSum D (linear c) = -2 * ((Fintype.card ι : P ι) - 1) * linear c := by
    unfold squareSum
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, rotation i j (rotation i j (linear c))) = _
    rw [ordered_squared_linear]
    ring
  have h₂ : cross D (linear c) (linear c) = -2 * (linear c)^2 := by
    unfold cross
    rw [Fintype.sum_prod_type]
    simp only [D, ← pow_two]
    exact ordered_gradient_square c null
  have h := harmonic_power_scaled D (linear c) ((Fintype.card ι : P ι) - 1) 2 h₁ h₂ n
  unfold squareSum at h
  rw [Fintype.sum_prod_type] at h
  convert h using 1
  ring

def complexDirection (i j : ι) (k : ι) : ℂ :=
  if k = i then 1 else if k = j then Complex.I else 0

theorem direction_is_null {i j : ι} (hij : i ≠ j) :
    (∑ k, (C (complexDirection i j k) : P ι)^2) = 0 := by
  have h (k : ι) : (C (complexDirection i j k) : P ι)^2 =
      (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
    by_cases hi : k = i
    · subst k
      simp [complexDirection, hij]
    · by_cases hj : k = j
      · simp [complexDirection, Ne.symm hij, hj, pow_two, ← map_mul, Complex.I_mul_I]
      · simp [complexDirection, hi, hj]
  simp [h, Finset.sum_add_distrib]

/-- The harmonic witness is still nonzero on the sphere: its value on
the i-th coordinate unit vector is one. -/
theorem mode_at_coordinate_unit {i j : ι} (n : ℕ) :
    eval (fun k => if k=i then 1 else 0) ((linear (complexDirection i j))^n) = 1 := by
  simp [linear, complexDirection, mul_ite]

theorem explicit_mode {i j : ι} (hij : i ≠ j) (n : ℕ) :
    (∑ a, ∑ b, rotation a b (rotation a b ((linear (complexDirection i j))^n))) =
      -2 * (n : P ι) * ((n : P ι) + (Fintype.card ι : P ι) - 2) *
        (linear (complexDirection i j))^n :=
  ordered_rotation_eigenpolynomial _ (direction_is_null hij) n

end FieldTheory.Scalar.RotationCore
end

section
/-! The explicit modes live on the same polynomial L² core that also
supports the Weyl field. -/
namespace FieldTheory.Scalar.PolynomialSpectrum

open MeasureTheory MvPolynomial
open FieldTheory.Vacuum.PolynomialDensity FieldTheory.Scalar.RotationCore
open scoped BigOperators

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ

noncomputable def planeOnCoordinates (i j : Fin d) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x a := (if a=j then x i else 0) - (if a=i then x j else 0)
  map_add' x y := by
    funext a
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    funext a
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

noncomputable def plane (i j : Fin d) : E →ₗ[ℝ] E :=
  let eqv := EuclideanSpace.equiv (Fin d) ℝ
  eqv.symm.toLinearMap.comp ((planeOnCoordinates i j).comp eqv.toLinearMap)

theorem plane_coordinates (i j : Fin d) (x : E) (a : Fin d) :
    e (plane i j x) a = (if a=j then e x i else 0) - (if a=i then e x j else 0) := by
  simp [plane, planeOnCoordinates]

theorem plane_tangent (i j : Fin d) (x : E) :
    inner ℝ x (plane i j x) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change (∑ a, e (plane i j x) a * e x a) = 0
  simp only [plane_coordinates, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem plane_field (i j : Fin d) (p : Pol ℂ d) :
    linearField (ambientCoeffs (plane i j)) p = rotation i j p := by
  have h (a b : Fin d) :
      ambientCoeffs (plane i j) a b =
        (if a=j then if b=i then 1 else 0 else 0) -
          (if a=i then if b=j then 1 else 0 else 0) := by
    unfold ambientCoeffs
    simp only [plane_coordinates, Complex.ofReal_sub]
    simp [eq_comm, apply_ite Complex.ofReal]
  classical
  have innerSum (a v k : Fin d) :
      (∑ b, if a=v then if b=k then coordDeriv a b p else 0 else 0) =
        if a=v then coordDeriv a k p else 0 := by
    by_cases ha : a=v <;> simp [ha]
  simp only [linearField, LinearMap.sum_apply, LinearMap.smul_apply, h, sub_smul,
    Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul, innerSum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

variable (ν : Measure (Round d 1)) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

noncomputable def roundRotation (i j : Fin d) : Module.End ℂ (roundCore ν) :=
  roundGenerator ν (plane i j) (fun x _ => plane_tangent i j x)

theorem roundRotation_on_polynomial (i j : Fin d) (p : Pol ℂ d) :
    roundRotation ν i j ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p) =
      (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict (rotation i j p) := by
  rw [roundRotation, roundGenerator_eval, plane_field]

noncomputable def orderedCasimir : Module.End ℂ (roundCore ν) :=
  ∑ i, ∑ j, (roundRotation ν i j) * (roundRotation ν i j)

theorem orderedCasimir_on_polynomial (p : Pol ℂ d) :
    orderedCasimir ν ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p) =
      (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict
        (∑ i, ∑ j, rotation i j (rotation i j p)) := by
  simp only [orderedCasimir, LinearMap.sum_apply, Module.End.mul_apply,
    roundRotation_on_polynomial, map_sum]

/-- These are actual vectors in the measured core, not formal spectral labels. -/
noncomputable def roundMode (i j : Fin d) (n : ℕ) : roundCore ν :=
  (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict ((linear (complexDirection i j)) ^ n)

theorem roundMode_eigen {i j : Fin d} (hij : i ≠ j) (n : ℕ) :
    orderedCasimir ν (roundMode ν i j n) =
      (-2 * (n : ℂ) * ((n : ℂ) + (d : ℂ) - 2)) • roundMode ν i j n := by
  rw [roundMode, orderedCasimir_on_polynomial, explicit_mode hij]
  have scale : (-2 * (n : Pol ℂ d) * ((n : Pol ℂ d) +
      (Fintype.card (Fin d) : Pol ℂ d) - 2)) =
      C (-2 * (n : ℂ) * ((n : ℂ) + (d : ℂ) - 2)) := by
    have ctwo : C (2 : ℂ) = (2 : Pol ℂ d) := map_ofNat C 2
    simp [Fintype.card_fin, ctwo]
  rw [scale, ← smul_eq_C_mul, map_smul]

theorem roundMode_ne_zero (i j : Fin d) (n : ℕ) :
    roundMode ν i j n ≠ 0 := by
  intro h
  have hL := congrArg Subtype.val h
  change evalL2 ν (roundCoord ℂ d 1) ((linear (complexDirection i j)) ^ n) = 0 at hL
  have hC : FieldTheory.Vacuum.PolynomialDensity.eval (roundCoord ℂ d 1)
      ((linear (complexDirection i j)) ^ n) = 0 :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) ν) (by simpa [evalL2] using hL)
  let u : Round d 1 :=
    ⟨EuclideanSpace.single i (1 : ℝ), by
      simp⟩
  have hu := congrArg (fun f : C(Round d 1, ℂ) => f u) hC
  change FieldTheory.Vacuum.PolynomialDensity.eval (roundCoord ℂ d 1)
    ((linear (complexDirection i j)) ^ n) u = 0 at hu
  rw [eval_apply] at hu
  have hc : (fun k => roundCoord ℂ d 1 k u) = fun k => if k=i then 1 else 0 := by
    funext k
    simp [roundCoord, u, PiLp.single_apply, eq_comm, apply_ite Complex.ofReal]
  rw [hc, mode_at_coordinate_unit] at hu
  exact one_ne_zero hu

end FieldTheory.Scalar.PolynomialSpectrum
end

section
/-! The rotation fields give the inverse round metric directly. This uses
only the rank-one normal projection, not charts or a connection on the
sphere. Constants, coordinates and this symbol determine the operator on
every polynomial. -/

namespace FieldTheory.Scalar.RotationMetric

open MvPolynomial FieldTheory.Scalar.RotationCore FieldTheory.Scalar.HarmonicPowers
open FieldTheory.Scalar.PolynomialSpectrum FieldTheory.Vacuum.PolynomialDensity
open scoped BigOperators

section Algebra

variable {I A : Type*} [Fintype I] [CommRing A]

/-- Twice the tangential metric on radial and tangential covectors alike. -/
theorem angular_cross (x u v : I → A) :
    ∑ i, ∑ j, (x i * u j - x j * u i) * (x i * v j - x j * v i) =
      2 * ((∑ i, (x i)^2) * (∑ i, u i * v i) -
        (∑ i, x i * u i) * (∑ i, x i * v i)) := by
  calc
    _ = ∑ i, ∑ j, ((x i)^2 * (u j * v j) + (u i * v i) * (x j)^2 -
        (x i * v i) * (x j * u j) - (x i * u i) * (x j * v j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

end Algebra

section Polynomials
variable {I : Type*} [Fintype I]

noncomputable def casimir (p : P I) : P I :=
  ∑ i, ∑ j, rotation i j (rotation i j p)

noncomputable def tangentPair (p q : P I) : P I :=
  (∑ i, (X i : P I)^2) * (∑ i, pderiv i p * pderiv i q) -
    (∑ i, X i * pderiv i p) * (∑ i, X i * pderiv i q)

theorem casimir_product (p q : P I) :
    casimir (p*q) = p * casimir q + q * casimir p + 4 * tangentPair p q := by
  let D : I × I → Derivation ℤ (P I) (P I) := fun ij => rotation ij.1 ij.2
  have h (f : P I) : squareSum D f = casimir f := by
    unfold squareSum casimir
    rw [Fintype.sum_prod_type]
    rfl
  have hc : cross D p q = 2 * tangentPair p q := by
    unfold cross tangentPair
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, rotation i j p * rotation i j q) = _
    simpa only [rotation_apply] using
      angular_cross (fun i => (X i : P I)) (fun i => pderiv i p) (fun i => pderiv i q)
  have eq := squareSum_mul D p q
  rw [hc, h, h, h] at eq
  linear_combination eq

theorem casimir_coordinate [DecidableEq I] (i : I) :
    casimir (X i : P I) = -2 * ((Fintype.card I : P I) - 1) * X i := by
  let v : I → ℂ := fun j => if j = i then 1 else 0
  have h : linear v = X i := by
    simp [linear, v, apply_ite (C : ℂ →+* P I), ite_mul]
  rw [← h, casimir, ordered_squared_linear]
  ring

omit [Fintype I] in
/-- Two polynomial rules with the same cross term can differ only by a
derivation. Its readings on constants and coordinates determine it. -/
theorem operator_eq_of_product {B : Type*} [CommRing B]
    (eval : P I →+* B) (L M : P I →+ B)
    (hC : ∀ c, L (C c) = M (C c)) (hX : ∀ i, L (X i) = M (X i))
    (crossTerm : P I → P I → B)
    (hL : ∀ p q, L (p*q) = eval p * L q + eval q * L p + crossTerm p q)
    (hM : ∀ p q, M (p*q) = eval p * M q + eval q * M p + crossTerm p q) :
    L = M := by
  apply AddMonoidHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [hL, hM, hp, hX]

noncomputable def radial : Derivation ℂ (P I) (P I) :=
  ∑ i, (X i : P I) • pderiv i

theorem radial_apply (p : P I) : radial p = ∑ i, X i * pderiv i p := by
  change (radial (I := I)).toLinearMap p = _
  unfold radial
  rw [Derivation.coe_sum_linearMap]
  simp only [LinearMap.sum_apply]
  rfl

/-- The ambient trace minus the radial trace and the radial drift.
Restrict to unit radius to get the tangential second derivative. -/
noncomputable def polarTrace (p : P I) : P I :=
  (∑ i, (X i : P I)^2) * (∑ i, pderiv i (pderiv i p)) -
    radial (radial p) - ((Fintype.card I : P I)-2) * radial p

omit [Fintype I] in
private theorem square_product (D : Derivation ℂ (P I) (P I)) (p q : P I) :
    D (D (p*q)) = p * D (D q) + q * D (D p) + 2 * D p * D q := by
  simp only [D.leibniz, smul_eq_mul, map_add]
  ring

theorem polarTrace_product (p q : P I) :
    polarTrace (p*q) = p * polarTrace q + q * polarTrace p + 2 * tangentPair p q := by
  have h (i : I) := square_product (pderiv i) p q
  have hlap : (∑ i, pderiv i (pderiv i (p*q))) =
      p * (∑ i, pderiv i (pderiv i q)) + q * (∑ i, pderiv i (pderiv i p)) +
        2 * (∑ i, pderiv i p * pderiv i q) := by
    simp_rw [h]
    simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold polarTrace tangentPair
  rw [hlap, square_product, (radial (I:=I)).leibniz]
  simp only [smul_eq_mul, radial_apply p, radial_apply q]
  ring

private noncomputable def casimirHom : P I →+ P I where
  toFun := casimir
  map_zero' := by simp [casimir]
  map_add' p q := by simp [casimir, map_add, Finset.sum_add_distrib]

private noncomputable def twicePolarHom : P I →+ P I where
  toFun p := 2 * polarTrace p
  map_zero' := by simp [polarTrace]
  map_add' p q := by
    simp [polarTrace, map_add, Finset.sum_add_distrib]
    ring

/-- No harmonic decomposition is needed to compare the two operator
formulas: they have the same product defect and the same first readings. -/
theorem casimir_eq_twice_polarTrace (p : P I) : casimir p = 2 * polarTrace p := by
  classical
  have hrad (i : I) : radial (X i : P I) = X i := by
    simp [radial_apply, pderiv_X, Pi.single_apply, mul_ite]
  have hzero (i : I) (j : I) : pderiv j (pderiv j (X i : P I)) = 0 := by
    by_cases h : i = j <;> simp [pderiv_X, h]
  have heq : (casimirHom : P I →+ P I) = twicePolarHom := by
    refine operator_eq_of_product (RingHom.id (P I)) casimirHom twicePolarHom ?_ ?_
      (fun p q => 4 * tangentPair p q) ?_ ?_
    · intro c
      change casimir (C c) = 2 * polarTrace (C c)
      simp [casimir, rotation_apply, polarTrace, radial_apply]
    · intro i
      change casimir (X i) = 2 * polarTrace (X i)
      rw [casimir_coordinate]
      simp only [polarTrace, hzero, Finset.sum_const_zero, mul_zero, zero_sub, hrad]
      ring
    · exact casimir_product
    · intro a b
      change 2 * polarTrace (a*b) = a * (2 * polarTrace b) +
        b * (2 * polarTrace a) + 4 * tangentPair a b
      rw [polarTrace_product]
      ring
  exact DFunLike.congr_fun heq p

end Polynomials

section Actual
variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ

variable (ν : MeasureTheory.Measure (Round d 1))
  [MeasureTheory.IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

/-- The identity descends to the measured core. The polar trace is
independent of the ambient polynomial representative after restriction. -/
theorem orderedCasimir_eq_polarTrace (p : Pol ℂ d) :
    orderedCasimir ν ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p) =
      (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict (2 * polarTrace p) := by
  rw [orderedCasimir_on_polynomial]
  change (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict (casimir p) = _
  rw [casimir_eq_twice_polarTrace]

end Actual
end FieldTheory.Scalar.RotationMetric
end

section
/-! ## Rotation energy of the round scalar core -/
namespace FieldTheory.Scalar.RotationEnergy
open FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open PolynomialSpectrum MeasureTheory
open scoped BigOperators

noncomputable section
variable {d : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin d)
local notation "V" => (Fin d → ℝ)
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ
local notation "S" => Round d 1

/-- The ordinary oriented rotation in the (i,j) coordinate plane. -/
def rawRotate (i j : Fin d) (t : ℝ) (x : V) (a : Fin d) : ℝ :=
  if a=i then Real.cos t*x i-Real.sin t*x j
  else if a=j then Real.sin t*x i+Real.cos t*x j else x a

def rawRotateLin (i j : Fin d) (t : ℝ) : V →ₗ[ℝ] V where
  toFun := rawRotate i j t
  map_add' x y := by
    funext a
    unfold rawRotate
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext a
    unfold rawRotate
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring

def toRotate (i j : Fin d) (t : ℝ) : Ambient →ₗ[ℝ] Ambient :=
  let eqv := e
  eqv.symm.toLinearMap.comp ((rawRotateLin i j t).comp eqv.toLinearMap)

theorem toRotate_coord (i j : Fin d) (t : ℝ) (x : Ambient) (a : Fin d) :
    e (toRotate i j t x) a = rawRotate i j t (e x) a := by
  simp [toRotate,rawRotateLin]

private theorem raw_inverse {i j : Fin d} (hij : i ≠ j) (t : ℝ) (x : V) :
    rawRotate i j (-t) (rawRotate i j t x) = x := by
  funext a
  by_cases hi : a=i
  · subst a
    simp [rawRotate,Ne.symm hij]
    linear_combination x i * Real.sin_sq_add_cos_sq t
  · by_cases hj : a=j
    · subst a
      simp [rawRotate,Ne.symm hij]
      linear_combination x j * Real.sin_sq_add_cos_sq t
    · simp [rawRotate,hi,hj]

private theorem raw_norm_sq {i j : Fin d} (hij : i ≠ j) (t : ℝ) (x : V) :
    (∑ a, (rawRotate i j t x a)^2) = ∑ a, (x a)^2 := by
  let p := Real.cos t*x i - Real.sin t*x j
  let q := Real.sin t*x i + Real.cos t*x j
  have h (a : Fin d) : (rawRotate i j t x a)^2 =
      (x a)^2 + (if a=i then p^2-(x i)^2 else 0) + (if a=j then q^2-(x j)^2 else 0) := by
    by_cases hi : a=i
    · subst a
      simp [rawRotate,p,hij]
    · by_cases hj : a=j
      · subst a
        simp [rawRotate,q,Ne.symm hij]
      · simp [rawRotate,hi,hj]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  dsimp [p,q]
  linear_combination ((x i)^2+(x j)^2) * Real.sin_sq_add_cos_sq t

/-- Ambient Euclidean volume preservation for this map is inherited from
the actual orthogonal equivalence. -/
def rotationFlow {i j : Fin d} (hij : i ≠ j) (t : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient where
  toLinearEquiv :=
    { toRotate i j t with
      invFun := toRotate i j (-t)
      left_inv := fun x => by
        apply (e).injective
        funext a
        change e (toRotate i j (-t) (toRotate i j t x)) a = e x a
        rw [toRotate_coord]
        have h : e (toRotate i j t x) = rawRotate i j t (e x) :=
          funext (toRotate_coord i j t x)
        rw [h,raw_inverse hij]
      right_inv := fun x => by
        apply (e).injective
        funext a
        change e (toRotate i j t (toRotate i j (-t) x)) a = e x a
        rw [toRotate_coord]
        have h : e (toRotate i j (-t) x) = rawRotate i j (-t) (e x) :=
          funext (toRotate_coord i j (-t) x)
        rw [h]
        simpa using congrFun (raw_inverse hij (-t) (e x)) a }
  norm_map' x := by
    have h : ‖toRotate i j t x‖^2 = ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change (∑ a, (e (toRotate i j t x) a)^2) = _
      simp only [toRotate_coord]
      exact raw_norm_sq hij t (e x)
    simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

theorem rotationFlow_zero {i j : Fin d} (hij : i ≠ j) (x : S) :
    sphereAction (rotationFlow hij 0) x = x := by
  apply Subtype.ext
  apply (e).injective
  funext a
  change e (toRotate i j 0 x.val) a = _
  rw [toRotate_coord]
  by_cases hi : a=i
  · subst a
    simp [rawRotate]
  · by_cases hj : a=j
    · subst a
      simp [rawRotate,Ne.symm hij]
    · simp [rawRotate,hi,hj]

/-- The pullback acts on each Cartesian coordinate in the sup norm. -/
def orbit {i j : Fin d} (hij : i ≠ j) (t : ℝ) (a : Fin d) : C(S, ℂ) :=
  (roundCoord ℂ d 1 a).comp (sphereEquiv (rotationFlow hij t) : C(S,S))

theorem orbit_shape {i j : Fin d} (hij : i ≠ j) (t : ℝ) (a : Fin d) :
    orbit hij t a =
      (if a=i then Real.cos t • roundCoord ℂ d 1 i - Real.sin t • roundCoord ℂ d 1 j
       else if a=j then Real.sin t • roundCoord ℂ d 1 i + Real.cos t • roundCoord ℂ d 1 j
       else roundCoord ℂ d 1 a) := by
  ext x
  change ((e (toRotate i j t x.val) a : ℝ) : ℂ) = _
  rw [toRotate_coord]
  by_cases hi : a=i
  · subst a
    simp [rawRotate,roundCoord,Complex.real_smul]
  · by_cases hj : a=j
    · subst a
      simp [rawRotate,roundCoord,Ne.symm hij,Complex.real_smul]
    · simp [rawRotate, roundCoord,hi,hj]

theorem orbit_derivative {i j : Fin d} (hij : i ≠ j) (a : Fin d) :
    HasDerivAt (fun t => orbit hij t a) (axisCoord (plane i j) a) 0 := by
  simp_rw [orbit_shape]
  by_cases hi : a=i
  · subst a
    simp only [ite_true]
    have h := HasDerivAt.sub ((Real.hasDerivAt_cos 0).smul_const (roundCoord ℂ d 1 i))
      ((Real.hasDerivAt_sin 0).smul_const (roundCoord ℂ d 1 j))
    convert h using 1
    simp only [Real.sin_zero,neg_zero,Real.cos_zero,one_smul]
    ext x
    change ((e (plane i j x.val) i : ℝ) : ℂ) = _
    rw [plane_coordinates]
    simp [hij,roundCoord]
  · by_cases hj : a=j
    · subst a
      simp only [Ne.symm hij,ite_false,ite_true]
      have h := HasDerivAt.add ((Real.hasDerivAt_sin 0).smul_const (roundCoord ℂ d 1 i))
        ((Real.hasDerivAt_cos 0).smul_const (roundCoord ℂ d 1 j))
      convert h using 1
      simp only [Real.sin_zero,neg_zero,Real.cos_zero,one_smul]
      ext x
      change ((e (plane i j x.val) j : ℝ) : ℂ) = _
      rw [plane_coordinates]
      simp [Ne.symm hij,roundCoord]
    · simp only [hi,hj,ite_false]
      convert hasDerivAt_const (0:ℝ) (roundCoord ℂ d 1 a) using 1
      ext x
      change ((e (plane i j x.val) a : ℝ) : ℂ) = 0
      rw [plane_coordinates]
      simp [hi,hj]

/-- Exact differentiation of a polynomial along the true orthogonal orbit. -/
theorem rotationPolynomial_orbit {i j : Fin d} (hij : i ≠ j) (p : Pol ℂ d) :
    HasDerivAt (fun t => (eval (roundCoord ℂ d 1) p).comp
      (sphereEquiv (rotationFlow hij t) : C(S,S)))
      (eval (roundCoord ℂ d 1) (linearField (ambientCoeffs (plane i j)) p)) 0 := by
  have H := hasDerivAt_polynomial_of_coords p (orbit_derivative hij)
  have torbit (t : ℝ) : MvPolynomial.aeval (orbit hij t) p =
      (eval (roundCoord ℂ d 1) p).comp (sphereEquiv (rotationFlow hij t) : C(S,S)) := by
    ext x
    change eval _ _ _ = _
    rw [eval_apply,ContinuousMap.comp_apply,eval_apply]
    rfl
  simp_rw [torbit] at H
  convert H using 1
  ext x
  simp only [eval_apply,linearField_eval,ContinuousMap.sum_apply,ContinuousMap.mul_apply]
  change (∑ a, (∑ b, ambientCoeffs (plane i j) a b * (e x.val b : ℂ)) *
    MvPolynomial.eval _ (MvPolynomial.pderiv a p)) = _
  simp only [ambientCoeffs_apply]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change MvPolynomial.eval _ _ = eval (orbit hij 0) _ x
  rw [eval_apply]
  congr 1
  apply congrArg (fun c : Fin d → ℂ => MvPolynomial.eval c)
  funext b
  change _ = roundCoord ℂ d 1 b (sphereAction (rotationFlow hij 0) x)
  rw [rotationFlow_zero]

local notation "ν" => (roundMeasure (E := Ambient))
local notation "F" => roundCore ν

/-- Integration by parts for the actual rotation generator on round L². -/
theorem rotation_skew {i j : Fin d} (f g : F) :
    inner ℂ (roundRotation ν i j f) g = -inner ℂ f (roundRotation ν i j g) := by
  obtain ⟨p,hp⟩ := f.property
  obtain ⟨q,hq⟩ := g.property
  let R := (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict
  have fp : f = R p := Subtype.ext hp.symm
  have gq : g = R q := Subtype.ext hq.symm
  rw [fp,gq]
  by_cases hij : i=j
  · subst j
    change inner ℂ (roundRotation ν i i ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p)) _ =
      -inner ℂ _ (roundRotation ν i i ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict q))
    rw [roundRotation_on_polynomial,roundRotation_on_polynomial]
    simp [RotationCore.rotation_apply]
  · let L := rotationFlow hij
    let p₀ := eval (roundCoord ℂ d 1) p
    let q₀ := eval (roundCoord ℂ d 1) q
    let p₁ := eval (roundCoord ℂ d 1) (linearField (ambientCoeffs (plane i j)) p)
    let q₁ := eval (roundCoord ℂ d 1) (linearField (ambientCoeffs (plane i j)) q)
    have hp' := rotationPolynomial_orbit hij p
    have hq' := rotationPolynomial_orbit hij q
    have hconj := conjOnSphere.hasFDerivAt.comp_hasDerivAt 0 hp'
    have hc : HasDerivAt (fun t => (conjOnSphere p₀).comp (sphereEquiv (L t) : C(S,S)))
        (conjOnSphere p₁) 0 := hconj
    have H := bilinear_skew_from_flow L (rotationFlow_zero hij)
      (conjOnSphere p₀) q₀ (conjOnSphere p₁) q₁ hc hq'
    rw [map_add,mul_comm (conjOnSphere p₁),mul_comm (conjOnSphere p₀),
      surfaceIntegral_apply,surfaceIntegral_apply] at H
    change inner ℂ (roundGenerator ν (plane i j) _ ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p))
        ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict q) =
      -inner ℂ ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p)
        (roundGenerator ν (plane i j) _ ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict q))
    rw [roundGenerator_eval,roundGenerator_eval]
    change inner ℂ (ContinuousMap.toLp 2 ν ℂ p₁) (ContinuousMap.toLp 2 ν ℂ q₀) =
      -inner ℂ (ContinuousMap.toLp 2 ν ℂ p₀) (ContinuousMap.toLp 2 ν ℂ q₁)
    rw [ContinuousMap.inner_toLp,ContinuousMap.inner_toLp]
    exact eq_neg_of_add_eq_zero_left H

/-- The true unit-round Laplacian with a nonnegative sign convention. -/
def roundL : Module.End ℂ F := (-1/2 : ℂ) • orderedCasimir ν

theorem roundL_is_polarTrace (p : Pol ℂ d) :
    roundL ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p) =
      (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict (-(RotationMetric.polarTrace p)) := by
  simp only [roundL,LinearMap.smul_apply, RotationMetric.orderedCasimir_eq_polarTrace,
    two_mul,map_add,map_neg]
  module

/-- The angular Dirichlet form of the actual polar trace, with no
hypothesis of Green's formula or an abstract spectral energy. -/
theorem polarTrace_rotation_energy (u v : F) :
    inner ℂ u (roundL v) =
      (1/2 : ℂ) * ∑ i, ∑ j, inner ℂ (roundRotation ν i j u) (roundRotation ν i j v) := by
  have h (i j : Fin d) :
      inner ℂ u (roundRotation ν i j (roundRotation ν i j v)) =
        -inner ℂ (roundRotation ν i j u) (roundRotation ν i j v) := by
    have h0 := rotation_skew (i := i) (j := j) u (roundRotation ν i j v)
    linear_combination h0
  change inner ℂ u ((-1/2 : ℂ) • (orderedCasimir ν v)) = _
  rw [inner_smul_right (𝕜 := ℂ) (E := F)]
  simp only [orderedCasimir, LinearMap.sum_apply, Module.End.mul_apply,
    inner_sum (𝕜 := ℂ) (E := F),h,Finset.sum_neg_distrib]
  ring

end
end FieldTheory.Scalar.RotationEnergy
end
