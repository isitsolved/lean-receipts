import MorseCert
namespace Morse785
theorem recover (n r : ℕ) (e : lookup (row (2*n)) 0 = r) (hr : r<modulus) :
    link n % modulus = r := by
  have c : walks (2*n) 0 % modulus = lookup (row (2*n)) 0 % modulus :=
    (correct (2*n) 0 (by decide)).symm
  exact c.trans ((congrArg (fun x => x % modulus) e).trans (Nat.mod_eq_of_lt hr))

theorem residue : link 785 % modulus = 7812500 :=
  recover 785 7812500 finite_calculation (by decide)

def exactFive (v n : ℕ) : Prop := 5^v ∣ n ∧ ¬5^(v+1) ∣ n

/-- The 5-adic formula, with the printed center scaled by its unit denominator 4. -/
def conjecture : Prop := ∀ n : ℕ, 4 ≤ n →
  (Even n → exactFive 2 (link n)) ∧
  (Odd n → ∀ v : ℕ, exactFive v (4*n-15) → exactFive (v+3) (link n))

theorem actual_valuation : exactFive 9 (link 785) := by
  have c : link 785 ≡ 7812500 [MOD modulus] := residue
  constructor
  · apply Nat.modEq_zero_iff_dvd.mp
    exact (c.of_dvd (by decide : 5^9 ∣ modulus)).trans (by decide)
  · intro h
    have h0 := Nat.modEq_zero_iff_dvd.mpr h
    have bad := c.symm.trans h0
    exact (by decide : ¬ 7812500 ≡ 0 [MOD modulus]) bad

theorem not_conjecture : ¬conjecture := by
  intro h
  have got := (h 785 (by decide)).2 (by decide) 5 (by unfold exactFive; decide)
  exact got.2 actual_valuation.1

end Morse785
#print axioms Morse785.not_conjecture



