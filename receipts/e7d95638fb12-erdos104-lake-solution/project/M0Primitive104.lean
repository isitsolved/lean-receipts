import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# M0: primitive equation and exact lifting along a generic specialization
Private draft; pinned Mathlib source inspected, not elaborated.
-/

open Polynomial
open scoped nonZeroDivisors

noncomputable section
namespace Erdos104M0.RealLift

abbrev ground (R K E : Type*) [CommRing R] [Field K] [Field E] [Algebra R K] [Algebra K E] :
    R →+* E := (algebraMap K E).comp (algebraMap R K)

variable {K E W : Type*} [Field K] [Field E] [Algebra K E] [Field W]

section Presentation

variable (R : Type*) [CommRing R] [Algebra R K]

/-- Clearing only the coefficients of a univariate polynomial over Frac R. -/
structure Scale (p : K[X]) where
  num : R[X]
  den : R
  nz : den ≠ 0
  spec : num.map (algebraMap R K) = den • p

def scaled [IsDomain R] [IsFractionRing R K] (p : K[X]) : Scale R p := by
  let h := IsLocalization.integerNormalization_spec R⁰ p
  exact ⟨IsLocalization.integerNormalization R⁰ p, h.choose,
    mem_nonZeroDivisors_iff_ne_zero.mp h.choose_spec.1, h.choose_spec.2⟩

variable {R}

theorem Scale.test {p : K[X]} (s : Scale R p) (g : K →+* W) (u : W) :
    s.num.eval₂ (g.comp (algebraMap R K)) u =
      g (algebraMap R K s.den) * p.eval₂ g u := by
  rw [← Polynomial.eval₂_map, s.spec,
    ← IsScalarTower.algebraMap_smul K s.den p, Polynomial.eval₂_smul]

def Scale.diff {p : K[X]} (s : Scale R p) : Scale R p.derivative where
  num := s.num.derivative
  den := s.den
  nz := s.nz
  spec := by rw [← Polynomial.derivative_map, s.spec, Polynomial.derivative_smul]

variable [IsDomain R] [IsFractionRing R K]

omit [IsDomain R] in
theorem Scale.unitFactor {p : K[X]} (s : Scale R p) (g : K →+* W) :
    g (algebraMap R K s.den) ≠ 0 :=
  (map_ne_zero_iff g g.injective).2
    ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).2 s.nz)

variable (R)

abbrev primitive (b : PowerBasis K E) : Scale R (minpoly K b.gen) :=
  scaled R (minpoly K b.gen)

/-- Primitive equation and formal vertical derivative at the generic point.
These are finite tests, not a specialization of a whole field at an old index. -/
theorem simple [Algebra.IsSeparable K E] (b : PowerBasis K E) :
    (primitive R b).num.eval₂ (ground R K E) b.gen = 0 ∧
      (primitive R b).num.derivative.eval₂ (ground R K E) b.gen ≠ 0 := by
  have hz : (minpoly K b.gen).eval₂ (algebraMap K E) b.gen = 0 :=
    minpoly.aeval K b.gen
  have hd : (minpoly K b.gen).derivative.eval₂ (algebraMap K E) b.gen ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero
      (Algebra.IsSeparable.isSeparable K b.gen) (minpoly.aeval K b.gen)
  constructor
  · exact ((primitive R b).test (algebraMap K E) b.gen).trans
      (by rw [hz, mul_zero])
  · change (primitive R b).diff.num.eval₂
      ((algebraMap K E).comp (algebraMap R K)) b.gen ≠ 0
    rw [Scale.test]
    exact mul_ne_zero ((primitive R b).diff.unitFactor _) hd

/-- Encode one field element by the exact numerator and denominator to be used
at an ordinary point. No division in the germ ring is necessary. -/
structure Coordinate (b : PowerBasis K E) (a : E) where
  num : R[X]
  den : R
  nz : den ≠ 0
  spec : num.eval₂ (ground R K E) b.gen = ground R K E den * a

def encode (b : PowerBasis K E) (a : E) : Coordinate R b a := by
  let p := (b.exists_eq_aeval' a).choose
  let s := scaled R p
  have h : a = p.eval₂ (algebraMap K E) b.gen := (b.exists_eq_aeval' a).choose_spec
  refine ⟨s.num, s.den, s.nz, ?_⟩
  exact (s.test (algebraMap K E) b.gen).trans
    (congrArg (fun u => ground R K E s.den * u) h.symm)

variable {R}

omit [IsDomain R] in
theorem Coordinate.denom_ne {b : PowerBasis K E} {a : E} (c : Coordinate R b a) :
    ground R K E c.den ≠ 0 := by
  exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).2
    ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).2 c.nz)

omit [IsDomain R] in
theorem Coordinate.read {b : PowerBasis K E} {a : E} (c : Coordinate R b a)
    (e : E →+* W) (g : R →+* W) (u : W)
    (he : e.comp (ground R K E) = g) (hu : e b.gen = u) :
    c.num.eval₂ g u / g c.den = e a := by
  have h := congrArg e c.spec
  rw [Polynomial.hom_eval₂, he, hu, map_mul] at h
  have h' : e (ground R K E c.den) = g c.den := RingHom.congr_fun he _
  rw [h'] at h
  have nz : g c.den ≠ 0 := by
    rw [← h']
    exact (map_ne_zero_iff e e.injective).2 c.denom_ne
  exact (div_eq_iff nz).2 (h.trans (mul_comm _ _))

/-- Extend the injected base ring to its fraction field, then lift over a
primitive root. The target does not need to be algebraically closed. -/
theorem extend (b : PowerBasis K E) (g : R →+* W) (hg : Function.Injective g)
    (u : W) (hu : (primitive R b).num.eval₂ g u = 0) :
    ∃ e : E →+* W, e.comp (ground R K E) = g ∧ e b.gen = u := by
  let j : K →+* W := IsFractionRing.lift hg
  have hj : j.comp (algebraMap R K) = g :=
    RingHom.ext fun t => IsFractionRing.lift_algebraMap hg t
  have hz := (primitive R b).test j u
  rw [hj, hu] at hz
  have hroot : (minpoly K b.gen).eval₂ j u = 0 :=
    (mul_eq_zero.mp hz.symm).resolve_left ((primitive R b).unitFactor j)
  let : Algebra K W := j.toAlgebra
  have hmin : aeval u (minpoly K b.gen) = 0 := hroot
  let e := b.lift u hmin
  refine ⟨e.toRingHom, ?_, b.lift_gen u hmin⟩
  apply RingHom.ext
  intro t
  exact (e.commutes (algebraMap R K t)).trans (RingHom.congr_fun hj t)

end Presentation

/-- One embedding works for every record's tuple, not just a chosen record. -/
theorem preserves [CharZero E] [CharZero W] {I : Type*} (e : E →+* W) {x : I → E}
    (h : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ (e ∘ x) :=
  AlgebraicIndependent.ringHom_of_comp_eq (RingHom.id ℚ) e h
    (fun r => ⟨r, rfl⟩) e.injective
    (Subsingleton.elim _ _)

end Erdos104M0.RealLift
