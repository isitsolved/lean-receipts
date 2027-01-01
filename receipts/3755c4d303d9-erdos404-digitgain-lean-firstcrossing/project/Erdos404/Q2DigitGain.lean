import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos404.DigitGain

/-- A greedy cut exists within n rows and overshoots by at most its final jump. -/
theorem firstCrossing (V : ℕ → ℕ) (step : ∀ i, V i < V (i+1))
    (i n : ℕ) (hn : 0 < n) :
    ∃ j, i < j ∧ j ≤ i+n ∧ n ≤ V j - V i ∧ V (j-1) < V i+n := by
  have reach : ∀ b, V i + b ≤ V (i+b) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      have h := step (i+b)
      rw [← Nat.add_assoc i b 1]
      omega
  have hex : ∃ j, i < j ∧ V i + n ≤ V j := ⟨i+n, by omega, reach n⟩
  let j := Nat.find hex
  have hj : i < j ∧ V i + n ≤ V j := Nat.find_spec hex
  have le : j ≤ i+n := Nat.find_min' hex ⟨by omega, reach n⟩
  refine ⟨j, hj.1, le, by omega, ?_⟩
  by_cases e : j-1 = i
  · rw [e]; omega
  · have hm := Nat.find_min hex (show j-1 < Nat.find hex from
      (show j-1 < j by omega))
    omega

/-- Logarithmic maximum cost at arbitrary depth. B and E are cumulative
    bad-start and excess-jump charges. The hypotheses encode the density
    cut, one digit growth and the cost at a single reference depth n. -/
theorem blockBudget (V : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (B E : ℕ → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (n m : ℕ) (hn : 0 < n)
    (step : ∀ i, V i < V (i+1)) (hb : Monotone B) (he : Monotone E)
    (jump : ∀ j : ℕ, 0 < j →
      ((V j - V (j-1) : ℕ) : ℝ) ≤ m + (E j - E (j-1)))
    (small : ∀ i l : ℕ, F i l ≤ l)
    (grow : ∀ i l : ℕ, n ≤ l → F i l ≤ F i n + ((l-n : ℕ) : ℝ))
    (base : ∀ i, F i n + m ≤ a * n + (B (i+1) - B i))
    (cut : ∀ i j l : ℕ, i < j → V j - V i < l →
      F i l ≤ F i (V j - V i) + F j (l - (V j - V i)))
    (i l : ℕ) :
    F i l ≤ a * l + n + (B (i+l) - B i) + (E (i+l) - E i) := by
  induction l using Nat.strong_induction_on generalizing i with
  | h l ih =>
    have hbi := hb (show i ≤ i+l by omega)
    have hei := he (show i ≤ i+l by omega)
    have hal : 0 ≤ a * (l : ℝ) := mul_nonneg ha (Nat.cast_nonneg l)
    by_cases hl : l < n
    · have hln : (l : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      linarith [small i l]
    obtain ⟨j, hij, hj, hV, prev⟩ := firstCrossing V step i n hn
    have hcost : ∀ x : ℕ, n ≤ x → x ≤ V j - V i →
        F i x ≤ a * x + (B j - B i) + (E j - E i) := by
      intro x low high
      have h1 := hb (show i+1 ≤ j by omega)
      have h2 := he (show i ≤ j-1 by omega)
      have h3 : ((x-n : ℕ) : ℝ) ≤ ((V j - V (j-1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have h4 := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ x from
        Nat.cast_le.mpr low) ha
      linarith [jump j (by omega), grow i x low, base i]
    by_cases hstop : l ≤ V j - V i
    · linarith [hcost l (by omega) hstop, hb (show j ≤ i+l by omega),
        he (show j ≤ i+l by omega), Nat.cast_nonneg (α := ℝ) n]
    · have rem := ih (l-(V j-V i)) (by omega) j
      have bound : j+(l-(V j-V i)) ≤ i+l := by omega
      have eq : a * ((l-(V j-V i) : ℕ) : ℝ) =
          a * l - a * ((V j-V i : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : V j - V i ≤ l), mul_sub]
      rw [eq] at rem
      linarith [hb bound, he bound, cut i j l hij (by omega),
        hcost (V j-V i) hV le_rfl]
end Erdos404.DigitGain
