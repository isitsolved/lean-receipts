import Mathlib.NumberTheory.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

open Polynomial
namespace Trinomial.Lifting

/-- Raising to an exponent divisible by p^a gains at least a powers of p
in the difference. The argument works for arbitrary natural p. -/
theorem raise_lift_ring {B : Type*} [CommRing B] {p e a : ℕ} {x y : B}
    (he : p^a ∣ e) (hs : (p : B) ∣ x-y) :
    (p : B)^(a+1) ∣ x^e-y^e := by
  obtain ⟨k,rfl⟩ := he
  rw [pow_mul,pow_mul]
  exact (dvd_sub_pow_of_dvd_sub hs a).trans (sub_dvd_pow_sub_pow _ _ k)

/-- Prime-power lift of a coefficientwise congruence. -/
theorem raise_lift {p e a : ℕ} [Fact p.Prime] {R S : ℤ[X]}
    (he : p^a ∣ e) (hs : C (p:ℤ) ∣ R-S) :
    C ((p:ℤ)^(a+1)) ∣ R^e-S^e := by
  rw [map_natCast] at hs
  rw [map_pow,map_natCast]
  exact raise_lift_ring he hs

/-- The initial congruence may instead be given as equality over the residue field. -/
theorem raise_lift_mod {p e a : ℕ} [Fact p.Prime] {R S : ℤ[X]}
    (he : p^a ∣ e)
    (hs : R.map (Int.castRingHom (ZMod p)) = S.map (Int.castRingHom (ZMod p))) :
    C ((p:ℤ)^(a+1)) ∣ R^e-S^e := by
  apply raise_lift he
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have h := congrArg (fun P : (ZMod p)[X] => P.coeff i) hs
  simp only [coeff_map] at h
  rw [coeff_sub,Int.cast_sub,sub_eq_zero]
  exact h

#print axioms raise_lift_ring
#print axioms raise_lift
#print axioms raise_lift_mod
end Trinomial.Lifting
