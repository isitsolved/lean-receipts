module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4e02bc894b46; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Marks.Test
--   Marks.Table
--   Marks.MinPair
--   Marks.demand
--   Marks.Three
--   Marks.bit
--   Marks.flux

theorem Marks.hull :
    ∀ {a b i j k l : Nat}, a < i → j < b → a < k → l < b → a < min i k ∧ max j l < b := by
  sorry

theorem Marks.sharp :
    ∀ {P : Marks.Test} {s t c d : Nat},
      Marks.Table P s t c d → ∀ {i j : Nat}, Marks.MinPair P i j → i = Marks.demand s t c d j := by
  sorry

theorem Marks.distinct :
    ∀ (P : Marks.Test) {x y i j : Nat}, Marks.MinPair P x i → Marks.MinPair P y j → i < j → y < x := by
  sorry

theorem Marks.levels :
    ∀ {P : Marks.Test} {s t c d : Nat},
      Marks.Table P s t c d → ∀ {i j : Nat}, Marks.MinPair P i j → i = 1 ∨ i = c ∨ i = d := by
  sorry

theorem Marks.noFour :
    ∀ {P : Marks.Test} {s t c d : Nat},
      Marks.Table P s t c d →
        ∀ {w x y z i j k l : Nat},
          Marks.MinPair P w i →
            Marks.MinPair P x j → Marks.MinPair P y k → Marks.MinPair P z l → i < j → j < k → k < l → False := by
  sorry

theorem Marks.atEnd :
    ∀ {P : Marks.Test} {s t c d : Nat}, Marks.Table P s t c d → Marks.MinPair P 1 t := by
  sorry

theorem Marks.earliest :
    ∀ (P : Marks.Test) {x j : Nat}, P x j → ∃ k, k ≤ j ∧ P x k ∧ ∀ (l : Nat), l < k → ¬P x l := by
  sorry

theorem Marks.second :
    ∀ {P : Marks.Test} {s t c d : Nat}, Marks.Table P s t c d → ∃ j, j < t ∧ Marks.MinPair P c j := by
  sorry

theorem Marks.thirdIff :
    ∀ {P : Marks.Test} {s t c d : Nat},
      Marks.Table P s t c d → (Marks.Three P ↔ c < d ∧ 0 < s ∧ P d (s - 1)) := by
  sorry

theorem Marks.maximal :
    ∀ (l r a b : Prop) [inst : Decidable l] [inst_1 : Decidable r] [inst_2 : Decidable a]
      [inst_3 : Decidable b],
      1 - Marks.bit (l ∧ ¬a) - Marks.bit (r ∧ ¬b) + Marks.bit (l ∧ r ∧ ¬a ∧ ¬b) = Marks.bit ((l → a) ∧ (r → b)) := by
  sorry

theorem Marks.forward :
    ∀ (r x y z w : Rat),
      4 * r * (x + y) - (2 * x + 2 * y + 4 * y + 2 * y + 4 * z + 2 * w) = (4 * r - 2) * x + (4 * r - 8) * y - 4 * z - 2 * w := by
  sorry

theorem Marks.balance :
    ∀ (r x y z w v p A B C D : Rat),
      r * r * p = (4 * r + 2) * A + 4 * r * B - 4 * C - 2 * D →
        Marks.flux (r - 1) y z w v p A B C - Marks.flux r x y z w A B C D =
          p * ((4 * r - 2) * y + (4 * r - 8) * z - 4 * w - 2 * v - r * r * x) := by
  sorry

theorem Marks.boundary :
    ∀ (A B C D : Rat), Marks.flux 0 1 0 0 0 A B C D = 2 * (A - 2 * C - D) := by
  sorry

theorem Marks.conserve :
    ∀ (F p : Nat → Rat),
      (∀ (i : Nat), F i - F (i + 1) = p (i + 1)) →
        ∀ (n : Nat), (List.map (fun i => p (i + 1)) (List.range n)).sum = F 0 - F n := by
  sorry

theorem Marks.rayBound :
    ∀ (v : List (Rat × Rat)) (lo : Rat),
      (∀ (x : Rat × Rat), x ∈ v → lo * x.snd ≤ x.fst) → lo * (List.map Prod.snd v).sum ≤ (List.map Prod.fst v).sum := by
  sorry

end