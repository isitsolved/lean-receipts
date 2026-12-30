import RCount

/-!
# Witnesses for both extremes of the counting discrepancy

The last index before a power of five consists solely of digits 4.
The midpoint before rounding up consists solely of digits 2.
-/
namespace FiveHan

private lemma upper_next (n : ℕ) :
    upperCount (n+1) = upperCount n + extra n := by
  rw [upperCount, upperCount, Finset.sum_range_succ]

private lemma companion_next (n : ℕ) :
    companionCount (n+1) = companionCount n + companion n := by
  rw [companionCount, companionCount, Finset.sum_range_succ]

private lemma last_index (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 5^k = n+1 ∧ 1 ≤ n ∧ bit n = 1 ∧ extra n = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨4, rfl, by decide, bit_five_four 0, count_initial.2.2.2.2.1⟩
  | succ k _ ih =>
    obtain ⟨n, hpow, hn, he, hf⟩ := ih
    have hfour := (count_row_one n hn he).2.2.2.2.1
    refine ⟨5*n+4, ?_, by omega, bit_five_four n, hfour.trans hf⟩
    rw [pow_succ]
    omega

/-- At the all-four index, omitting the last summand leaves the count unchanged. -/
theorem sharp_lower (k : ℕ) (hk : 2 ≤ k) :
    3 * upperCount (5^k-1) + 2^k = 5^k := by
  obtain ⟨n, hpow, _, _, hf⟩ := last_index k (by omega)
  have h := count_pow k
  rw [hpow, upper_next, hf, add_zero] at h
  rw [hpow, Nat.add_sub_cancel]
  exact h

private lemma midpoint (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 5^k = 2*m+1 ∧ 1 ≤ m ∧ bit m = 0 ∧
      extra m = 1 ∧ extra (m+1) = 0 ∧
      companionCount m = upperCount m + 1 ∧
      3 * companionCount m + 1 = m + 2^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨h₀,h₁,h₂,h₃,_,b₀,b₁,_⟩ := count_initial
    refine ⟨2, rfl, by decide, (bit_five_two 0).trans bit_zero, h₂, h₃, ?_, ?_⟩
    · simp [upperCount, companionCount, Finset.sum_range_succ, h₀, h₁, b₀, b₁]
    · simp [companionCount, Finset.sum_range_succ, b₀, b₁]
  | succ k _ ih =>
    obtain ⟨m, hpow, hm, he, hf, hg, hdiff, hs⟩ := ih
    obtain ⟨f₀, f₁, f₂, f₃, _, b₀, b₁, _⟩ := count_row_zero m hm he
    obtain ⟨ht', hs'⟩ := count_five m
    refine ⟨5*m+2, ?_, by omega, (bit_five_two m).trans he, f₂.trans hf,
      f₃.trans hg, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · rw [companion_next, companion_next, upper_next, upper_next]
      omega
    · rw [companion_next, companion_next, pow_succ]
      omega

/-- Moving one step past the all-two index adds one to the count. -/
theorem sharp_upper (k : ℕ) (hk : 2 ≤ k) :
    3 * upperCount ((5^k+1)/2) + 2 = (5^k+1)/2 + 2^k := by
  obtain ⟨m, hpow, _, _, hf, _, hdiff, hs⟩ := midpoint k (by omega)
  rw [show (5^k+1)/2 = m+1 by omega, upper_next]
  omega

end FiveHan
