import RCountDefs

/-!
The two statistics have a common substitution matrix after adjoining the
constant statistic. The five entries starting at zero are handled separately.
-/
namespace FiveHan

theorem count_initial :
    extra 0 = 0 ∧ extra 1 = 0 ∧ extra 2 = 1 ∧ extra 3 = 0 ∧ extra 4 = 0 ∧
    companion 0 = 0 ∧ companion 1 = 1 ∧ companion 2 = 0 ∧
    companion 3 = 0 ∧ companion 4 = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, _⟩ := D_base
  have e₁ : bit 1 = 0 := bit_five_one 0
  have e₂ : bit 2 = 0 := (bit_five_two 0).trans bit_zero
  have e₃ : bit 3 = 1 := bit_five_three 0
  have e₄ : bit 4 = 1 := bit_five_four 0
  norm_num [companion, extra, e₁, e₂, e₃, e₄, h₀, h₁, h₂, h₃, h₄]

private lemma parity_pair (n : ℕ) (hn : 1 ≤ n) :
    ¬ (2 ∣ D n ∧ 2 ∣ D (n+1)) := by
  obtain ⟨hx, hy, hz, ho⟩ := D_pair n hn
  unfold Int.ModEq at hx hy hz ho
  rcases bit_cases n with he | he
  · specialize hz he
    omega
  · specialize ho he
    omega

private lemma parity_table (n : ℕ) (hn : 1 ≤ n) :
    extra n + extra (n+1) ≤ 1 ∧
    (if 2 ∣ D n - D (n+1) then 1 else 0 : ℕ) = 1 - extra n - extra (n+1) ∧
    (if 2 ∣ D (n+1) + D n then 1 else 0 : ℕ) = 1 - extra n - extra (n+1) := by
  have h := parity_pair n hn
  unfold extra
  split_ifs <;> omega

/-- The first row of the two five-letter tables, for a zero parent bit. -/
theorem count_row_zero (n : ℕ) (hn : 1 ≤ n) (he : bit n = 0) :
    extra (5*n) = extra n ∧ extra (5*n+1) = extra (n+1) ∧
    extra (5*n+2) = extra n ∧ extra (5*n+3) = extra (n+1) ∧
    extra (5*n+4) = 1 - extra n - extra (n+1) ∧
    companion (5*n) = extra (n+1) ∧ companion (5*n+1) = extra n ∧
    companion (5*n+2) = extra (n+1) ∧ companion (5*n+3) = extra (n+1) ∧
    companion (5*n+4) = 1 - extra n - extra (n+1) := by
  have h₁ : extra (5*n+1) = extra (n+1) := by
    simp only [extra, D_five_one n hn, he, zero_mul, add_zero]
  have h₃ : extra (5*n+3) = extra (n+1) := by rw [extra, D_five_three]; rfl
  have h₄ : extra (5*n+4) = 1 - extra n - extra (n+1) := by
    rw [extra, D_five_four n hn, he, zero_sub, neg_one_mul, ← sub_eq_add_neg]
    exact (parity_table n hn).2.1
  have h₂ := extra_five_two n hn
  have b₀ : companion (5*n) = extra (n+1) := by rw [companion, bit_five, if_pos rfl, h₁]
  have b₁ : companion (5*n+1) = extra n := by rw [companion, bit_five_one, if_pos rfl]; exact h₂
  have b₂ : companion (5*n+2) = extra (n+1) := by
    rw [companion, bit_five_two, he, if_pos rfl]
    exact h₃
  have b₃ : companion (5*n+3) = extra (n+1) := by
    rw [companion, bit_five_three, if_neg one_ne_zero, h₃]
  have b₄ : companion (5*n+4) = 1 - extra n - extra (n+1) := by
    rw [companion, bit_five_four, if_neg one_ne_zero, h₄]
  exact ⟨extra_five n,h₁,h₂,h₃,h₄,b₀,b₁,b₂,b₃,b₄⟩

/-- The second row, for a one parent bit. -/
theorem count_row_one (n : ℕ) (hn : 1 ≤ n) (he : bit n = 1) :
    extra (5*n) = extra n ∧ extra (5*n+1) = 1 - extra n - extra (n+1) ∧
    extra (5*n+2) = extra n ∧ extra (5*n+3) = extra (n+1) ∧
    extra (5*n+4) = extra n ∧
    companion (5*n) = 1 - extra n - extra (n+1) ∧ companion (5*n+1) = extra n ∧
    companion (5*n+2) = extra n ∧ companion (5*n+3) = extra (n+1) ∧
    companion (5*n+4) = extra n := by
  have h₁ : extra (5*n+1) = 1 - extra n - extra (n+1) := by
    rw [extra, D_five_one n hn, he, one_mul]
    exact (parity_table n hn).2.2
  have h₃ : extra (5*n+3) = extra (n+1) := by rw [extra, D_five_three]; rfl
  have h₄ : extra (5*n+4) = extra n := by
    simp only [extra, D_five_four n hn, he, sub_self, zero_mul, add_zero]
  have h₂ := extra_five_two n hn
  have b₀ : companion (5*n) = 1 - extra n - extra (n+1) := by
    rw [companion, bit_five, if_pos rfl, h₁]
  have b₁ : companion (5*n+1) = extra n := by rw [companion, bit_five_one, if_pos rfl]; exact h₂
  have b₂ : companion (5*n+2) = extra n := by
    rw [companion, bit_five_two, he, if_neg one_ne_zero, h₂]
  have b₃ : companion (5*n+3) = extra (n+1) := by
    rw [companion, bit_five_three, if_neg one_ne_zero, h₃]
  have b₄ : companion (5*n+4) = extra n := by
    rw [companion, bit_five_four, if_neg one_ne_zero, h₄]
  exact ⟨extra_five n,h₁,h₂,h₃,h₄,b₀,b₁,b₂,b₃,b₄⟩

theorem count_block (n : ℕ) :
    extra (5*n) + extra (5*n+1) + extra (5*n+2) + extra (5*n+3) + extra (5*n+4)
      = 1 + extra n + companion n ∧
    companion (5*n) + companion (5*n+1) + companion (5*n+2) +
      companion (5*n+3) + companion (5*n+4) = 1 + 2 * companion n := by
  by_cases h : n = 0
  · subst n
    obtain ⟨t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,b₄⟩ := count_initial
    simp [t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,b₄]
  have hn : 1 ≤ n := by omega
  have hp := (parity_table n hn).1
  rcases bit_cases n with he | he
  · obtain ⟨t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,b₄⟩ := count_row_zero n hn he
    have hb : companion n = extra (n+1) := by rw [companion, he, if_pos rfl]
    omega
  · obtain ⟨t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,b₄⟩ := count_row_one n hn he
    have hb : companion n = extra n := by rw [companion, he, if_neg one_ne_zero]
    omega

theorem count_five (N : ℕ) :
    upperCount (5*N) = N + upperCount N + companionCount N ∧
    companionCount (5*N) = N + 2 * companionCount N := by
  induction N with
  | zero => simp [upperCount, companionCount]
  | succ N ih =>
    obtain ⟨h₁,h₂⟩ := count_block N
    unfold upperCount companionCount at ih ⊢
    rw [Nat.mul_succ]
    simp only [Finset.sum_range_succ]
    omega

theorem count_pow_pair (k : ℕ) :
    3 * upperCount (5^k) + 2^k = 5^k ∧
    3 * companionCount (5^k) + 2^k = 5^k := by
  induction k with
  | zero =>
    have h₀ := count_initial.1
    have b₀ := count_initial.2.2.2.2.2.1
    simp [upperCount, companionCount, h₀, b₀]
  | succ k ih =>
    rw [pow_succ', pow_succ']
    obtain ⟨h₁,h₂⟩ := count_five (5^k)
    omega

theorem count_pow (k : ℕ) : 3 * upperCount (5^k) + 2^k = 5^k :=
  (count_pow_pair k).1

theorem extra_pow (k : ℕ) : extra (5^k) = 0 := by
  induction k with
  | zero => rw [pow_zero]; exact count_initial.2.1
  | succ k ih => rw [pow_succ', extra_five, ih]

end FiveHan
