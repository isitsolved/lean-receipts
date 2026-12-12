import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! IIS-N-00002, posed by 0kwas. Partial results, without a claim to the full theorem. -/
namespace IIS

/-- The exact proposition requested by the desk, recorded here as a definition. -/
def Target : Prop :=
  ∀ k n : ℕ, 239 ≤ k → 2 * k ≤ n → n < k ^ 2 →
    ∃ p : ℕ, p.Prime ∧ k < 2 * p ∧ p ≤ k ∧ p ∣ n.choose k

def Hit (k n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ k < 2 * p ∧ p ≤ k ∧ p ∣ n.choose k

theorem units {p k n : ℕ} (hp : p.Prime) (lo : k < 2 * p) (hi : p ≤ k)
    (h : n % p < k - p) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [hmod, Nat.choose_eq_zero_of_lt h, zero_mul] at e
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using e)

/-- Exact two-digit criterion, even if n has more than two digits. -/
theorem lucas_iff {p k n : ℕ} (hp : p.Prime) (lo : k < 2 * p) (hi : p ≤ k) :
    p ∣ n.choose k ↔ n % p < k - p ∨ p ∣ n / p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
  have hdiv : k / p = 1 := by
    rw [Nat.div_eq_of_lt_le (k := 1) (by simpa using hi) (by simpa [two_mul] using lo)]
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [hmod, hdiv, Nat.choose_one_right] at e
  rw [Nat.dvd_iff_mod_eq_zero, e, ← Nat.dvd_iff_mod_eq_zero, hp.dvd_mul]
  by_cases h : n % p < k - p
  · simp [h, Nat.choose_eq_zero_of_lt h]
  · have bad : ¬p ∣ (n % p).choose (k - p) := by
      intro hd
      have hf := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_not_gt h)
      have hfac : p ∣ (n % p).factorial := by
        rw [← hf]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      exact (Nat.not_le.mpr (Nat.mod_lt n hp.pos)) ((hp.dvd_factorial).mp hfac)
    simp [bad, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sharp : ¬Hit 238 8755 := by
  have c : ∀ p ∈ List.range 239, Nat.Prime p → 238 < 2*p →
        ¬(8755 % p < 238 - p ∨ p ∣ 8755 / p) := by decide +kernel
  rintro ⟨p,hp,h1,h2,h3⟩
  exact c p (List.mem_range.mpr (by omega)) hp h1 ((lucas_iff hp h1 h2).mp h3)

theorem adjacent : Hit 239 8755 := by
  have hp : Nat.Prime 167 := by norm_num
  exact ⟨167, hp, by decide, by decide, units hp (by decide) (by decide) (by decide)⟩

/-- A counterexample forces the error between n and the next multiple to be tiny. -/
theorem strip {k n p : ℕ} (bad : ¬Hit k n) (hp : p.Prime)
    (lo : k < 2*p) (hi : p ≤ k) :
    0 < (p : ℤ) * ((n / p : ℕ) + 1 : ℤ) - n ∧
    (p : ℤ) * ((n / p : ℕ) + 1 : ℤ) - n ≤ 2*p-k := by
  have s : k - p ≤ n % p := by
    by_contra! h
    exact bad ⟨p,hp,lo,hi,units hp lo hi h⟩
  have hh := Nat.mod_add_div n p
  have hm := Nat.mod_lt n hp.pos
  rw [mul_add, mul_one, ← Nat.cast_mul]
  omega

end IIS

#print axioms IIS.sharp
#print axioms IIS.units
