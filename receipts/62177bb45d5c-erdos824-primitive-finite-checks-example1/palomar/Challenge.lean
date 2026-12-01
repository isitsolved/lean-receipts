module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 62177bb45d5c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos824Witnesses.pairAt
--   Erdos824Witnesses.left1.prod
--   Erdos824Witnesses.right1.prod
--   Erdos824Witnesses.left2.prod
--   Erdos824Witnesses.right2.prod
--   Erdos824Witnesses.values
--   Erdos824Witnesses.left1
--   Erdos824Witnesses.right1
--   Erdos824Witnesses.left2
--   Erdos824Witnesses.right2
--   Erdos824Greedy.assignments
--   Erdos824Grading.grade
--   Erdos824Witnesses.shiftProduct
--   Erdos824Grading.gradeTest

theorem Erdos824Witnesses.example1 :
    Erdos824Witnesses.pairAt Erdos824Witnesses.left1.prod Erdos824Witnesses.right1.prod := by
  sorry

theorem Erdos824Witnesses.example2 :
    Erdos824Witnesses.pairAt Erdos824Witnesses.left2.prod Erdos824Witnesses.right2.prod := by
  sorry

theorem Erdos824Witnesses.example1_sum :
    (ArithmeticFunction.sigma 1) Erdos824Witnesses.left1.prod =
      1615120665430338480476646904320 := by
  sorry

theorem Erdos824Witnesses.example_sizes :
    (Erdos824Witnesses.values Erdos824Witnesses.left1).length = 32 ∧
      (Erdos824Witnesses.values Erdos824Witnesses.right1).length = 32 ∧
        (Erdos824Witnesses.values Erdos824Witnesses.left2).length = 8192 ∧
          (Erdos824Witnesses.values Erdos824Witnesses.right2).length = 8192 ∧
            10 ^ 30 ≤ max Erdos824Witnesses.left1.prod Erdos824Witnesses.right1.prod ∧
              max Erdos824Witnesses.left1.prod Erdos824Witnesses.right1.prod < 10 ^ 31 ∧
                10 ^ 96 ≤ max Erdos824Witnesses.left2.prod Erdos824Witnesses.right2.prod ∧
                  max Erdos824Witnesses.left2.prod Erdos824Witnesses.right2.prod < 10 ^ 97 := by
  sorry

theorem Erdos824CommonExtensions.dependent_choice :
    ∀ {α : Type u_1} {β : Type u_2} [DecidableEq α] [inst : DecidableEq β]
      (U : Finset α) (V : Finset β) (N : α → Finset β) (t b w : ℕ),
      (∀ x ∈ U, N x ⊆ V) →
        V.card ^ t * w + U.card ^ 3 * b ^ t < ∑ x ∈ U, (N x).card ^ t →
          ∃ W ⊆ U, w < W.card ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, b ≤ (N x ∩ N y ∩ N z).card := by
  sorry

theorem Erdos824Greedy.many_assignments :
    ∀ {α : Type u_1} [inst : DecidableEq α] (S : ℕ → Finset α) (b r n : ℕ),
      0 < b → (∀ i < n, r + i / b ≤ (S i).card) → r ^ n ≤ (Erdos824Greedy.assignments S b n).card := by
  sorry

theorem Erdos824Greedy.assignment_counts :
    ∀ {α : Type u_1} [inst : DecidableEq α] {S : ℕ → Finset α} {b n : ℕ} {xs : List α},
      xs ∈ Erdos824Greedy.assignments S b n → ∀ (x : α), List.count x xs ≤ b := by
  sorry

theorem Erdos824Pairing.multiplicity_bound :
    ∀ {α : Type u_1} [inst : DecidableEq α] {k : ℕ}
      (O : Finset ((Fin k → α) × (Fin k → α))) (r z : ℕ),
      (∀ o ∈ O, ∀ (x : α), {i | o.2 i = x}.card ≤ r) →
        (∀ (π : Equiv.Perm (Fin k)), z ≤ {o ∈ O | ∀ (i : Fin k), o.1 i = o.2 (π i)}.card) → k.factorial * z ≤ O.card * r ^ k := by
  sorry

theorem Erdos824Doubling.empty_or_full :
    ∀ {h : ℕ} (a b c : ℕ → ℕ),
      a 0 ≤ 1 →
        c 0 = a 0 →
          (∀ i < h, b i = a i) →
            (∀ i < h, a (i + 1) = a i + b i) →
              (∀ i < h, c (i + 1) = c i + b i) →
                (∀ i ≤ h, a i = 0 ∧ c i = 0 ∧ (i < h → b i = 0)) ∨
                  ∀ i ≤ h, a i = 2 ^ i ∧ c i = 2 ^ i ∧ (i < h → b i = 2 ^ i) := by
  sorry

theorem Erdos824Grading.grading_excludes_partial :
    ∀ (ms : List (ℕ × ℕ)) {left right : List ℕ},
      (∀ p ∈ left, Erdos824Grading.grade ms (p + 1) ≡ 1 [MOD left.length]) →
        (∀ p ∈ right, Erdos824Grading.grade ms (p + 1) ≡ 0 [MOD left.length]) →
          ∀ {s : ℕ},
            s ∈ Erdos824Witnesses.values left →
              s ∈ Erdos824Witnesses.values right → s = 1 ∨ s = Erdos824Witnesses.shiftProduct left := by
  sorry

theorem Erdos824Grading.gradeTest_sound :
    ∀ {ms : List (ℕ × ℕ)} {k c : ℕ} {ps : List ℕ},
      (ms.all fun q => decide (Nat.Prime q.1)) = true →
        Erdos824Grading.gradeTest ms k c ps = true → ∀ p ∈ ps, Erdos824Grading.grade ms (p + 1) ≡ c [MOD k] := by
  sorry

end