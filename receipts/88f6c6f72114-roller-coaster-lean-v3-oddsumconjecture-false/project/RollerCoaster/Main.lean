import RollerCoaster.Bound
import RollerCoaster.Formula
import RollerCoaster.Value

/-!
# The Odd Sum conjecture for Roller Coaster permutations is false at n = 17

Ahmed and Snevily made the conjecture in 2013.

Let `π` be a permutation of `{1, …, n}`. `t π` is the sum of `i(τ) + d(τ)` over all
subsequences `τ` of `π` of length at least 3. `i(τ)` is the number of increasing runs of `τ`.
`d(τ)` is the number of decreasing runs. `π` is a Roller Coaster permutation if `t π` is the
maximum.

Odd Sum conjecture, odd case: if `n = 2k + 1` and `π` is a Roller Coaster permutation, then
`π_j + π_{n-j+1}` is odd for `1 ≤ j ≤ k`.
-/

namespace RC

/-- The sequence `π_1, …, π_n` of a permutation. The values are in `{1, …, n}`. -/
def seqOf {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℤ :=
  List.ofFn (fun i => (((π i : ℕ) : ℤ) + 1))

/-- The statistic `t` of a permutation. -/
def t {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := tDef (seqOf π)

/-- `π ∈ RC(n)`. This means that `t π` is the maximum. -/
def IsRollerCoaster {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), t σ ≤ t π

/-- Odd Sum conjecture, odd case. Here the positions start at 0. Position `j` makes a pair
with position `n - 1 - j = Fin.rev j`. The value at position `j` is `π j + 1`. -/
def OddSumConjectureOdd : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin (2 * k + 1))), IsRollerCoaster π →
    ∀ j : Fin (2 * k + 1), (j : ℕ) < k →
      Odd (((π j : ℕ) + 1) + ((π (Fin.rev j) : ℕ) + 1))

/-- Odd Sum conjecture, even case. -/
def OddSumConjectureEven : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin (2 * k))), IsRollerCoaster π →
    ∀ j : Fin (2 * k), ((π j : ℕ) + 1) + ((π (Fin.rev j) : ℕ) + 1) = 2 * k + 1

/-- The Odd Sum conjecture of Ahmed and Snevily. This statement has no condition `n ≥ 3`.
For `n < 3` the statement is true, thus this has no effect. -/
def OddSumConjecture : Prop := OddSumConjectureOdd ∧ OddSumConjectureEven

theorem seqOf_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (seqOf π).length = n := by
  simp [seqOf]

theorem seqOf_getD {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    (seqOf π).getD i 0 = (((π ⟨i, hi⟩ : ℕ) : ℤ) + 1) := by
  simp [seqOf, List.getD, hi]

/-- `t π ≤ 798783` for each permutation of length 17. -/
theorem t_le_17 (π : Equiv.Perm (Fin 17)) : t π ≤ 798783 := by
  have h1 := tDef_eq (seqOf π)
  rw [seqOf_length] at h1
  have h2 : W (fun i => (seqOf π).getD i 0) 0 0 17 ≤ 667865 := by
    apply W_le_17
    intro i hi j hj e
    simp only [] at e
    rw [seqOf_getD π i hi, seqOf_getD π j hj] at e
    have e2 : π ⟨i, hi⟩ = π ⟨j, hj⟩ := by
      apply Fin.ext
      omega
    have e3 := π.injective e2
    simpa using e3
  have h3 : Nat.choose 17 2 = 136 := by decide
  unfold t
  omega

/-- The counterexample `8 14 3 15 6 10 2 17 7 12 1 16 5 11 4 13 9`. The values here start
at 0. -/
def pi0 : Equiv.Perm (Fin 17) where
  toFun := ![7, 13, 2, 14, 5, 9, 1, 16, 6, 11, 0, 15, 4, 10, 3, 12, 8]
  invFun := ![10, 6, 2, 14, 12, 4, 8, 0, 16, 5, 13, 9, 15, 1, 3, 11, 7]
  left_inv := by decide
  right_inv := by decide

theorem seqOf_pi0 :
    seqOf pi0 = [8, 14, 3, 15, 6, 10, 2, 17, 7, 12, 1, 16, 5, 11, 4, 13, 9] := by
  decide

theorem t_pi0 : t pi0 = 798783 := by
  unfold t
  rw [seqOf_pi0]
  have h := tDef_eq ([8, 14, 3, 15, 6, 10, 2, 17, 7, 12, 1, 16, 5, 11, 4, 13, 9] : List ℤ)
  have hW : W (fun i => ([8, 14, 3, 15, 6, 10, 2, 17, 7, 12, 1, 16, 5, 11, 4, 13, 9] :
      List ℤ).getD i 0) 0 0 17 = 667865 := by
    rw [← Wn_pi0, ← W_eq_Wn]
    apply W_congr
    intro i hi
    interval_cases i <;> rfl
  have h3 : Nat.choose 17 2 = 136 := by decide
  have hlen : ([8, 14, 3, 15, 6, 10, 2, 17, 7, 12, 1, 16, 5, 11, 4, 13, 9] : List ℤ).length = 17 :=
    rfl
  rw [hlen, hW, h3] at h
  omega

/-- `pi0` is a Roller Coaster permutation, because `t_max(17) = 798783`. -/
theorem pi0_isRollerCoaster : IsRollerCoaster pi0 := by
  intro σ
  rw [t_pi0]
  exact t_le_17 σ

/-- The odd case of the Odd Sum conjecture is false at `n = 17`.
`π_4 + π_14 = 15 + 11 = 26` is even. -/
theorem oddSumConjectureOdd_false : ¬ OddSumConjectureOdd := by
  intro h
  have h1 := h 8 pi0 pi0_isRollerCoaster ⟨3, by decide⟩ (by decide)
  revert h1
  decide

/-- **The Odd Sum conjecture is false.** -/
theorem oddSumConjecture_false : ¬ OddSumConjecture := fun h => oddSumConjectureOdd_false h.1

end RC
