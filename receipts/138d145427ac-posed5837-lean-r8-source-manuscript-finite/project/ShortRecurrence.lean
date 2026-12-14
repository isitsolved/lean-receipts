import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

open Polynomial IsFractionRing
namespace Trinomial.ShortRecurrence

/-!
The leading-shift argument of Section 5 in Uniform-Trinomials.
The coefficient polynomials are arbitrary. In the application the index
u is j E and the integer m is the last nonzero shift.
-/

theorem integral_leading_product (P : ℤ[X]) (x : ℚ) (h : aeval x P = 0) :
    ∃ z : ℤ, (P.leadingCoeff : ℚ) * x = z := by
  obtain ⟨c, hc⟩ := den_dvd_of_is_root h
  refine ⟨num ℤ x * c, ?_⟩
  have hd : ((den ℤ x : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp (den ℤ x).property)
  have hr : (num ℤ x : ℚ) / ((den ℤ x : ℤ) : ℚ) = x := by
    simpa using mk'_num_den' ℤ x
  rw [hc]
  push_cast
  have hh := (div_eq_iff hd).mp hr
  rw [hh]
  ring

theorem rational_shift_ne (P : ℤ[X]) (u m j L : ℕ)
    (hj : 0 < j) (hL : j < L) (hp : P ≠ 0)
    (hs : P.leadingCoeff.natAbs * j < L) :
    aeval ((u : ℚ) + (j : ℚ) / L - m) P ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := integral_leading_product P _ h
  have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast (lt_trans hj hL).ne'
  have hd : (L : ℤ) ∣ P.leadingCoeff * (j : ℤ) := by
    refine ⟨z - P.leadingCoeff * ((u : ℤ) - m), ?_⟩
    have he : (P.leadingCoeff : ℚ) * (j : ℚ) =
        (L : ℚ) * ((z : ℚ) - (P.leadingCoeff : ℚ) * ((u : ℚ) - m)) := by
      field_simp at hz
      linarith
    exact_mod_cast he
  have hn : P.leadingCoeff * (j : ℤ) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (by exact_mod_cast hj.ne')
  have hh := Int.natAbs_le_of_dvd_ne_zero hd hn
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hh
  exact (not_lt_of_ge hh) hs

noncomputable def component (A : ℕ → ℤ[X]) (m u j L : ℕ) (n : ℚ) : ℚ :=
  ∑ s ∈ Finset.range (m+1),
    (n+s) * (aeval n (A s)) *
    (∏ i ∈ Finset.range s, ((u : ℚ) - n - i)) *
    (∏ i ∈ Finset.Ioc s m, ((u : ℚ) - n + (j : ℚ) / L - i))

theorem leading_shift (A : ℕ → ℤ[X]) (m u j L : ℕ) (hj : 0 < j)
    (hL : j < L) (ha : A m ≠ 0)
    (hs : (A m).leadingCoeff.natAbs * j < L) :
    component A m u j L ((u : ℚ) + (j : ℚ) / L - m) ≠ 0 := by
  have hq : (j : ℚ) / L < 1 := by
    have hl : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
    exact (div_lt_one hl).mpr (by exact_mod_cast hL)
  have hpos : 0 < (j : ℚ) / L := by
    have hl : 0 < L := by omega
    positivity
  unfold component
  rw [Finset.sum_eq_single m]
  · have hfirst : (u : ℚ) + (j : ℚ) / L - m + m ≠ 0 := by
      rw [sub_add_cancel]
      exact ne_of_gt (add_pos_of_nonneg_of_pos (by positivity) hpos)
    apply mul_ne_zero
    · apply mul_ne_zero (mul_ne_zero hfirst (rational_shift_ne (A m) u m j L hj hL ha hs))
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have him : (i : ℚ) + 1 ≤ m := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      linarith
    · simp
  · intro s hsm hne
    have hlt : s < m := by
      have := Finset.mem_range.mp hsm
      omega
    have hm : m ∈ Finset.Ioc s m := Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩
    rw [Finset.prod_eq_zero hm (by ring), mul_zero]
  · simp

theorem component_ne_zero (A : ℕ → ℤ[X]) (m u j L : ℕ) (hj : 0 < j)
    (hL : j < L) (ha : A m ≠ 0)
    (hs : (A m).leadingCoeff.natAbs * j < L) :
    component A m u j L ≠ 0 := by
  intro h
  exact leading_shift A m u j L hj hL ha hs (congrFun h _)

/-! Telescoping the consecutive-minor valuations in Section 4.
The mixed difference inequality is the output of the disk estimate.
-/
section MinorCosts

variable {ι : Type*} [DecidableEq ι] (w : Finset ι → ℝ) (C : ℝ)
  (hzero : w ∅ = 0) (hone : ∀ i, w {i} = 0)
  (hloss : ∀ (S : Finset ι) (i j : ι), i ∉ S → j ∉ S → i ≠ j →
    w (insert i (insert j S)) - w (insert i S) - w (insert j S) + w S ≤ C)

include hzero hone hloss in
theorem incremental_cost (S : Finset ι) (i : ι) (hi : i ∉ S) :
    w (insert i S) - w S ≤ S.card * C := by
  induction S using Finset.induction_on with
  | empty => simp [hzero, hone]
  | @insert j S hj ih =>
    have h : i ≠ j ∧ i ∉ S := by simpa only [Finset.mem_insert, not_or] using hi
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith [ih h.2, hloss S i j h.2 hj h.1]

include hzero hone hloss in
theorem minor_cost (S : Finset ι) :
    2 * w S ≤ (S.card : ℝ) * (S.card - 1 : ℝ) * C := by
  induction S using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [incremental_cost w C hzero hone hloss S i hi]

end MinorCosts

#print axioms incremental_cost
#print axioms minor_cost
#print axioms integral_leading_product
#print axioms rational_shift_ne
#print axioms leading_shift
#print axioms component_ne_zero

end Trinomial.ShortRecurrence
