import RBits

/-!
Continuants of the five-step model. The decimation identities hold over
the integers. Reduction modulo four is used only for the nonzero test.
-/
namespace FiveHan

lemma D_step (k : ℕ) :
    D (k+3) = a (k+2) * D (k+2) + D (k+1) := by
  change D ((k+1)+2) = _
  rw [D, c_next]
  ring

private lemma step_two (n : ℕ) (hn : 1 ≤ n) : D (5*n+2) = D (5*n) := by
  have hc : c (5*n) = -1 := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 5*n ≠ 0)
    rw [hi,c_next]
  rw [D, hc, a_five_one]
  ring

private lemma step_three (n : ℕ) (hn : 1 ≤ n) :
    D (5*n+3) = -bit n * D (5*n) + D (5*n+1) := by
  rw [D_step, a_five_two, step_two n hn]

private lemma step_four (n : ℕ) (hn : 1 ≤ n) :
    D (5*n+4) = (bit n - 1) * D (5*n+3) + D (5*n) := by
  rw [D_step (5*n+1), a_five_three, step_two n hn]

private lemma step_five (n : ℕ) : D (5*(n+1)) = D (5*n+3) := by
  rw [show 5*(n+1) = 5*n+2+3 by omega, D_step, a_five_four, zero_mul, zero_add]

private lemma step_six (n : ℕ) :
    D (5*(n+1)+1) = D (5*(n+1)) + D (5*n+4) := by
  rw [show 5*(n+1)+1 = 5*n+3+3 by omega, D_step]
  rw [show 5*n+3+2 = 5*(n+1) by omega, a_five _ (by omega), one_mul]

lemma D_base :
    D 0 = 1 ∧ D 1 = -3 ∧ D 2 = 2 ∧ D 3 = -3 ∧
    D 4 = 5 ∧ D 5 = -3 ∧ D 6 = 2 := by
  have h₁ : bit 1 = 0 := bit_five_one 0
  have h₂ : bit 2 = 0 := (bit_five_two 0).trans bit_zero
  have h₃ : bit 3 = 1 := bit_five_three 0
  have h₄ : bit 4 = 1 := bit_five_four 0
  have h₅ : bit 5 = 0 := bit_five 1
  simp only [D, a_next, c_head, c_next, bit_zero, h₁,h₂,h₃,h₄,h₅]
  decide

private lemma D_block_start (n : ℕ) (hn : 1 ≤ n) :
    D (5*n) = D n ∧ D (5*n+1) = D (n+1) + bit n * D n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨_, h₁, h₂, _, _, h₅, h₆⟩ := D_base
    change D 5 = D 1 ∧ D 6 = D 2 + bit 1 * D 1
    rw [h₅, h₆, h₁, h₂, show bit 1 = 0 from bit_five_one 0]
    decide
  | succ n hn ih =>
    have he : D (5*n+3) = D (n+1) := by
      rw [step_three n hn, ih.1, ih.2]
      ring
    have hw : D (5*(n+1)) = D (n+1) := (step_five n).trans he
    refine ⟨hw, ?_⟩
    rw [step_six, hw, step_four n hn, he, ih.1]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [D_step m, a_next]
    ring

theorem D_five (n : ℕ) : D (5*n) = D n := by
  by_cases h : n = 0
  · simp [h]
  exact (D_block_start n (by omega)).1

theorem D_five_one (n : ℕ) (hn : 1 ≤ n) :
    D (5*n+1) = D (n+1) + bit n * D n := (D_block_start n hn).2

theorem D_five_two (n : ℕ) (hn : 1 ≤ n) : D (5*n+2) = D n :=
  (step_two n hn).trans (D_five n)

theorem D_five_three (n : ℕ) : D (5*n+3) = D (n+1) :=
  (step_five n).symm.trans (D_five (n+1))

theorem D_five_four (n : ℕ) (hn : 1 ≤ n) :
    D (5*n+4) = D n + (bit n - 1) * D (n+1) := by
  rw [step_four n hn, D_five_three, D_five, add_comm]

end FiveHan
