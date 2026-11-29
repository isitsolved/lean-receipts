import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! The central-binomial convolution for balanced binary words with a marked gap. -/

namespace WallisGap

open Finset
open Nat (centralBinom)

private def weight (p : ℕ × ℕ) := centralBinom p.1 * centralBinom p.2

private theorem step (n : ℕ) :
    (n + 1) * (∑ p ∈ antidiagonal (n + 1), weight p) =
      (n + 1) * (4 * ∑ p ∈ antidiagonal n, weight p) := by
  have leftSum := Finset.Nat.sum_antidiagonal_succ
    (n := n) (f := fun p : ℕ × ℕ => p.1 * weight p)
  have rightSum := Finset.Nat.sum_antidiagonal_succ'
    (n := n) (f := fun p : ℕ × ℕ => p.2 * weight p)
  simp only [zero_mul, zero_add] at leftSum rightSum
  calc
    _ = ∑ p ∈ antidiagonal (n + 1), (p.1 * weight p + p.2 * weight p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← add_mul, mem_antidiagonal.mp hp]
    _ = ∑ p ∈ antidiagonal n,
          ((p.1 + 1) * weight (p.1 + 1, p.2) + (p.2 + 1) * weight (p.1, p.2 + 1)) := by
      rw [Finset.sum_add_distrib, leftSum, rightSum, ← Finset.sum_add_distrib]
    _ = _ := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ hp
      have hab : a + b = n := mem_antidiagonal.mp hp
      subst n
      simp only [weight, mul_assoc]
      have ha := Nat.succ_mul_centralBinom_succ a
      have hb := Nat.succ_mul_centralBinom_succ b
      calc
        _ = ((a + 1) * centralBinom (a + 1)) * centralBinom b +
            ((b + 1) * centralBinom (b + 1)) * centralBinom a := by ring
        _ = _ := by rw [ha, hb]; ring

/-- The number of balanced word and marked-gap pairs whose prefix is balanced. -/
theorem centralBinomialConvolution (m : ℕ) :
    ∑ j ∈ range (m + 1), centralBinom j * centralBinom (m - j) = 4 ^ m := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => centralBinom a * centralBinom b)]
  change ∑ p ∈ antidiagonal m, weight p = 4 ^ m
  induction m with
  | zero => simp [weight]
  | succ n ih =>
    have h := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ n) (step n)
    rw [h, ih, pow_succ, mul_comm]

open Real

/-- Closed form for the odd Wallis integral occurring in Erickson’s question. -/
theorem oddWallisIntegral (m : ℕ) :
    (∫ x in 0..Real.pi / 2, Real.sin x ^ (2 * m + 1)) =
      (4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * centralBinom m) := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, integral_sin_pow, ih]
    simp only [sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, cos_pi_div_two, mul_zero,
      sub_zero, zero_div, zero_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_succ, pow_succ]
    have hc : ((n : ℝ) + 1) * centralBinom (n + 1) =
        2 * (2 * (n : ℝ) + 1) * centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have h₀ : (centralBinom n : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
    have h₁ : (centralBinom (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (n + 1)
    field_simp
    linear_combination (2 * (n:ℝ) + 1 + 2) * 2 * hc

/-- Ratio of favorable word-gap pairs to all pairs, in the integral normalization. -/
theorem gapRatio_eq_wallis (m : ℕ) :
    ((∑ j ∈ range (m + 1), centralBinom j * centralBinom (m - j) : ℕ) : ℝ) /
      ((2 * (m : ℝ) + 1) * centralBinom m) =
       ∫ x in 0..Real.pi / 2, Real.sin x ^ (2 * m + 1) := by
  rw [centralBinomialConvolution, oddWallisIntegral]
  push_cast
  rfl

/-- Positions of the first letter in a word with m occurrences of each letter. -/
abbrev BalancedWord (m : ℕ) := {s : Finset (Fin (2 * m)) // s.card = m}

/-- A gap splits a word into two balanced pieces exactly when its prefix is balanced. -/
abbrev BalancedPieces (m : ℕ) :=
  (j : Fin (m + 1)) × BalancedWord j.val × BalancedWord (m - j.val)

/-- All marked words consist of a gap index and a balanced word. -/
abbrev MarkedWord (m : ℕ) := Fin (2 * m + 1) × BalancedWord m

private theorem card_balancedWord (m : ℕ) :
    Fintype.card (BalancedWord m) = centralBinom m := by
  simp [BalancedWord, Nat.centralBinom]

/-- The cardinal ratio for balanced prefixes has exactly the Wallis value. -/
theorem balancedPieces_to_markedWords (m : ℕ) :
    (Fintype.card (BalancedPieces m) : ℝ) / Fintype.card (MarkedWord m) =
      ∫ x in 0..Real.pi / 2, Real.sin x ^ (2 * m + 1) := by
  rw [← gapRatio_eq_wallis]
  simp only [BalancedPieces, MarkedWord, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, card_balancedWord]
  rw [Fin.sum_univ_eq_sum_range (fun k => centralBinom k * centralBinom (m - k))]
  push_cast
  rfl

#print axioms balancedPieces_to_markedWords
end WallisGap
