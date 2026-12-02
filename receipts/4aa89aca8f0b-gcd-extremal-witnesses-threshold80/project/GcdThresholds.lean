import Std

namespace GcdThresholds

def valid (xs : List Nat) : Bool :=
  xs.all fun a => xs.all fun b => xs.all fun c =>
    decide (a < b → b < c → ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c))

theorem sound (xs : List Nat) (h : valid xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  simpa only [valid, List.all_eq_true, decide_eq_true_eq] using h

def w80 : List Nat := [7, 10, 12, 15, 18, 20, 24, 40, 45, 48, 49, 54, 80]

theorem threshold80 : w80.length = 13 ∧ w80.Nodup ∧
    (∀ a ∈ w80, 1 ≤ a ∧ a ≤ 80) ∧
    ∀ a ∈ w80, ∀ b ∈ w80, ∀ c ∈ w80, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w80 (by decide +kernel)

def w96 : List Nat := [7, 10, 12, 15, 18, 20, 24, 40, 45, 48, 49, 54, 80, 96]

theorem threshold96 : w96.length = 14 ∧ w96.Nodup ∧
    (∀ a ∈ w96, 1 ≤ a ∧ a ≤ 96) ∧
    ∀ a ∈ w96, ∀ b ∈ w96, ∀ c ∈ w96, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w96 (by decide +kernel)

def w108 : List Nat := [5, 14, 20, 21, 24, 30, 36, 40, 48, 63, 80, 90, 96, 98, 108]

theorem threshold108 : w108.length = 15 ∧ w108.Nodup ∧
    (∀ a ∈ w108, 1 ≤ a ∧ a ≤ 108) ∧
    ∀ a ∈ w108, ∀ b ∈ w108, ∀ c ∈ w108, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w108 (by decide +kernel)

def w125 : List Nat := [14, 20, 21, 24, 25, 30, 36, 40, 48, 63, 80, 90, 96, 98, 108, 125]

theorem threshold125 : w125.length = 16 ∧ w125.Nodup ∧
    (∀ a ∈ w125, 1 ≤ a ∧ a ≤ 125) ∧
    ∀ a ∈ w125, ∀ b ∈ w125, ∀ c ∈ w125, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w125 (by decide +kernel)

def w147 : List Nat := [14, 18, 21, 25, 28, 30, 36, 45, 56, 60, 72, 112, 120, 125, 135, 144, 147]

theorem threshold147 : w147.length = 17 ∧ w147.Nodup ∧
    (∀ a ∈ w147, 1 ≤ a ∧ a ≤ 147) ∧
    ∀ a ∈ w147, ∀ b ∈ w147, ∀ c ∈ w147, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w147 (by decide +kernel)

def w160 : List Nat := [15, 20, 24, 36, 40, 42, 45, 48, 80, 91, 96, 108, 110, 126, 135, 143, 154, 160]

theorem threshold160 : w160.length = 18 ∧ w160.Nodup ∧
    (∀ a ∈ w160, 1 ≤ a ∧ a ≤ 160) ∧
    ∀ a ∈ w160, ∀ b ∈ w160, ∀ c ∈ w160, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w160 (by decide +kernel)

def w192 : List Nat := [10, 12, 15, 18, 20, 24, 40, 45, 48, 54, 77, 80, 91, 96, 135, 143, 160, 162, 192]

theorem threshold192 : w192.length = 19 ∧ w192.Nodup ∧
    (∀ a ∈ w192, 1 ≤ a ∧ a ≤ 192) ∧
    ∀ a ∈ w192, ∀ b ∈ w192, ∀ c ∈ w192, a < b → b < c →
      ¬ (Nat.gcd a b = Nat.gcd a c ∧ Nat.gcd a b = Nat.gcd b c) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound w192 (by decide +kernel)

end GcdThresholds
