import RowFull8
import BinaryDegree8

/-! Binary factor degrees. An irreducible factor of the degree-14
Frobenius polynomial has degree dividing 14. Removing all factors of
the degree-2 Frobenius polynomial leaves only multiples of seven. -/
open Polynomial
namespace Trinomial.FiniteApplication

private lemma binary_seven_irreducible {F P : (ZMod 2)[X]}
    (h2 : IsCoprime F (X^4-X)) (h14 : F ∣ X^16384-X)
    (hi : Irreducible P) (hd : P ∣ F) : 7 ∣ P.natDegree := by
  have test := binary_dvd_iff hi 14
  rw [show (2:ℕ)^14 = 16384 by decide] at test
  have h : P.natDegree ∣ 2*7 := test.mp (hd.trans h14)
  by_contra hn
  have hc := (Nat.prime_seven.coprime_iff_not_dvd.mpr hn).symm
  have hsmall := hc.dvd_of_dvd_mul_right h
  exact hi.not_isUnit (h2.isUnit_of_dvd' hd ((binary_dvd_iff hi 2).mpr hsmall))

theorem binary_seven {F : (ZMod 2)[X]} (h2 : IsCoprime F (X^4-X))
    (h14 : F ∣ X^16384-X) : ∀ A : (ZMod 2)[X], A ∣ F → 7 ∣ A.natDegree := by
  intro A
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    intro hd
    rw [natDegree_mul hi.ne_zero ha]
    exact dvd_add (binary_seven_irreducible h2 h14 hi ((dvd_mul_right i a).trans hd))
      (ih ((dvd_mul_left a i).trans hd))

#print axioms binary_seven
end Trinomial.FiniteApplication

