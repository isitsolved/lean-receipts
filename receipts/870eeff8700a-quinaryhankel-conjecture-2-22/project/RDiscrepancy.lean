import RCountDefs

/-!
# Simultaneous bounds for the two counting functions

A suffix of length at most four contributes between −4 and 8 to three
times either count minus the length. All inequalities below are in ℕ.
-/
namespace FiveHan

private lemma prefix_bounds (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1)
    (m n : ℕ) (hmn : m ≤ n) :
    (∑ i ∈ Finset.range m, f i) ≤ ∑ i ∈ Finset.range n, f i ∧
    (∑ i ∈ Finset.range n, f i) + m ≤ (∑ i ∈ Finset.range m, f i) + n := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ n _ ih =>
    rw [Finset.sum_range_succ]
    have := hf n
    omega

private lemma discrepancies (h : ∀ N : ℕ,
    upperCount (5*N) = N + upperCount N + companionCount N ∧
    companionCount (5*N) = N + 2 * companionCount N)
    (N k : ℕ) (hN : N < 5^k) :
    (3 * upperCount N + 8 ≤ N + 8 * 2^k ∧
     N + 8 ≤ 3 * upperCount N + 8 * 2^k) ∧
    (3 * companionCount N + 8 ≤ N + 8 * 2^k ∧
     N + 8 ≤ 3 * companionCount N + 8 * 2^k) := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero] at hN
    obtain rfl : N = 0 := by omega
    simp [upperCount, companionCount]
  | succ k ih =>
    rw [pow_succ] at hN
    have hq := ih (N/5) (by omega)
    have hblock := h (N/5)
    have hu : ∀ i, extra i ≤ 1 := by
      intro i
      unfold extra
      split <;> omega
    have hb : ∀ i, companion i ≤ 1 := by
      intro i
      unfold companion
      split <;> apply hu
    have hm : 5*(N/5) ≤ N := by omega
    have htop := prefix_bounds extra hu _ _ hm
    have hcomp := prefix_bounds companion hb _ _ hm
    change upperCount _ ≤ upperCount _ ∧ upperCount _ + _ ≤ upperCount _ + _ at htop
    change companionCount _ ≤ companionCount _ ∧
      companionCount _ + _ ≤ companionCount _ + _ at hcomp
    rw [pow_succ]
    omega

/-- A uniform discrepancy bound for every prefix shorter than 5^k. -/
theorem discrepancy_of (h : ∀ N : ℕ,
    upperCount (5*N) = N + upperCount N + companionCount N ∧
    companionCount (5*N) = N + 2 * companionCount N)
    (N k : ℕ) (hN : N < 5^k) :
    3 * upperCount N + 8 ≤ N + 8 * 2^k ∧
    N + 8 ≤ 3 * upperCount N + 8 * 2^k :=
  (discrepancies h N k hN).1

end FiveHan
