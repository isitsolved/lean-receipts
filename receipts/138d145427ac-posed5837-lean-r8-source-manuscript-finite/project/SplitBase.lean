import GeneralCoprime
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Separable

open Polynomial
namespace Trinomial.Lifting

/-- Once the first factor is an e-th power, separability of X^d+1
forces both factors to be coprime, including in characteristic dividing e. -/
theorem split_base {d e p : ℕ} [Fact p.Prime] (hd : 0 < d) (he : 0 < e) (hpd : ¬p ∣ d)
    {A B R : (ZMod p)[X]} (hr : R.Monic) (hA : A = R^e)
    (hf : A*B = X*(X^d+1)^e) (ha0 : A.coeff 0 ≠ 0) :
    IsCoprime A B ∧ ∃ S : (ZMod p)[X], (X^d+1)=R*S ∧ B=X*S^e := by
  have haX : IsCoprime A X := by
    rwa [isCoprime_comm,prime_X.coprime_iff_not_dvd,X_dvd_iff]
  have hR : R ∣ X^d+1 := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=e) he.ne').mp
    rw [← hA]
    exact haX.dvd_of_dvd_mul_left (by rw [← hf]; exact dvd_mul_right _ _)
  obtain ⟨S,hS⟩ := hR
  have hB : B=X*S^e := by
    apply mul_left_cancel₀ (show A ≠ 0 by rw [hA]; exact (hr.pow e).ne_zero)
    rw [hf,hS,mul_pow,hA]
    ring
  have hs : (R*S).Separable := by
    rw [← hS]
    have hne : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hpd
    simpa using (X_pow_sub_C_separable_iff hd (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p) ≠ 0))).mpr hne
  refine ⟨?_,S,hS,hB⟩
  rw [hB]
  apply haX.mul_right
  rw [hA]
  exact hs.isCoprime.pow_left.pow_right

/-- A monic residue polynomial admits a monic integral lift. -/
theorem lift_monic {p : ℕ} [Fact p.Prime] {R : (ZMod p)[X]} (hr : R.Monic) :
    ∃ P : ℤ[X], P.Monic ∧ P.map (red p) = R := by
  have hl : R ∈ Polynomial.lifts (red p) :=
    Polynomial.mem_lifts_of_surjective (f:=red p) (ZMod.intCast_surjective (n:=p)) R
  obtain ⟨P,hP,_,hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hr
  exact ⟨P,hm,hP⟩

#print axioms split_base
#print axioms lift_monic
end Trinomial.Lifting
