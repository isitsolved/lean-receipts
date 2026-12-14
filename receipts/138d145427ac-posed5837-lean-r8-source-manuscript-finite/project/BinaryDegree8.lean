import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.IntervalCases

/-! A binary Frobenius test for the degree-twelve factor in the m = 8
sieve. The powers themselves are checked by the separate certificate. -/
open Polynomial
namespace Trinomial.FiniteApplication
variable {P r : (ZMod 2)[X]}

lemma binary_dvd_iff (hi : Irreducible P) (n : ℕ) :
    P ∣ X^(2^n) - X ↔ P.natDegree ∣ n := by
  have h := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=n)).symm
  rwa [Nat.card_zmod] at h

private lemma forced_degree_twelve {n : ℕ} (h : n ∣ 12)
    (h4 : ¬ n ∣ 4) (h6 : ¬ n ∣ 6) : n = 12 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 12) h
  revert h h4 h6
  interval_cases n <;> decide

/-- Any proper divisor of 12 divides either 4 or 6, so these two
coprimality tests rule out every possible smaller irreducible factor. -/
theorem binary_degree (hr : r.Monic) (hd : r.natDegree = 12)
    (h4 : IsCoprime r (X^16-X)) (h6 : IsCoprime r (X^64-X))
    (h12 : r ∣ X^4096-X) : Irreducible r := by
  have hnu : ¬IsUnit r := by
    intro hu
    exact (show (12:ℕ) ≠ 0 by decide) (hd.symm.trans (natDegree_eq_zero_of_isUnit hu))
  obtain ⟨P,hi,hP⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr.ne_zero
  have hf := binary_dvd_iff hi 12
  rw [show (2:ℕ)^12 = 4096 by decide] at hf
  have hdiv : P.natDegree ∣ 12 := hf.mp (hP.trans h12)
  have hnd4 : ¬P.natDegree ∣ 4 := fun h =>
    hi.not_isUnit (h4.isUnit_of_dvd' hP ((binary_dvd_iff hi 4).mpr h))
  have hnd6 : ¬P.natDegree ∣ 6 := fun h =>
    hi.not_isUnit (h6.isUnit_of_dvd' hP ((binary_dvd_iff hi 6).mpr h))
  have hdeg := forced_degree_twelve hdiv hnd4 hnd6
  exact (associated_of_dvd_of_natDegree_le hP hr.ne_zero
    (hd.trans hdeg.symm).le).irreducible_iff.mp hi

#print axioms binary_dvd_iff
#print axioms binary_degree
end Trinomial.FiniteApplication
