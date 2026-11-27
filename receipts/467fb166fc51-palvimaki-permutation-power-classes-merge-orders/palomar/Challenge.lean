module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 467fb166fc51; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PowerPacking.Gluing.Entry
--   PowerPacking.Gluing.common
--   PowerPacking.Gluing.leftOrder
--   PowerPacking.Gluing.rightOrder
--   PowerPacking.Swap.Extension
--   PowerPackings.gapTransfer
--   PowerPackings.orbit
--   PackingBlocks.Windows
--   PackingBlocks.Walk
--   PackingBlocks.Supported
--   PackingBlocks.Free
--   PowerClasses.InWindow
--   Packing.Delay.RealizesWindows
--   Packing.Delay.score
--   Packing.Delay.precedes
--   Packing.Delay.UniqueWindowOrder
--   PowerClasses.Transfer.Shared
--   PowerClasses.Transfer.Admissible
--   PowerClasses.Transfer.Rank
--   PowerClasses.Transfer.Path
--   PowerClasses.Transfer.boundary
--   PowerClasses.Transfer.lower
--   PowerClasses.Transfer.upper
--   Packing.Delay.IsPacking
--   Packing.Delay.Position
--   Packing.Delay.SameCount
--   Packing.Delay.IncreasingPacking

theorem PowerPacking.Gluing.merge_orders :
    ∀ {A : Type u_1} {B : Type u_2} {S : Type u_3}
      (xs : List (PowerPacking.Gluing.Entry A S)) (ys : List (PowerPacking.Gluing.Entry B S)),
      PowerPacking.Gluing.common xs = PowerPacking.Gluing.common ys →
        ∃ zs, PowerPacking.Gluing.leftOrder zs = xs ∧ PowerPacking.Gluing.rightOrder zs = ys := by
  sorry

theorem PowerPacking.Swap.projection_injective_iff :
    ∀ {α : Type u_1} {ι : Type u_2} (r : α → α → Prop) (view : ι → α → Bool),
      (∀ {x y z : α}, r x y → r y z → r x z) →
        (∀ (x : α), ¬r x x) →
          ∀ (s : List α),
            PowerPacking.Swap.Extension r s →
              ((∀ (xs ys : List α),
                  PowerPacking.Swap.Extension r xs →
                    PowerPacking.Swap.Extension r ys →
                      (∀ (i : ι), List.filter (view i) xs = List.filter (view i) ys) → xs = ys) ↔
                ∀ (a b : α), a ≠ b → ¬r a b → ¬r b a → ∃ i, view i a = true ∧ view i b = true) := by
  sorry

theorem PowerPackings.rankGapCutoff :
    ∀ (qs : List Nat),
      1 ≤ qs.length →
        ∀ (lower upper : Fin (qs.length + 1) → Nat) (hl : ∀ (i j : Fin (qs.length + 1)), ↑i ≤ ↑j → lower i ≤ lower j)
          (hu : ∀ (i j : Fin (qs.length + 1)), ↑i ≤ ↑j → upper i ≤ upper j) (x y : Nat),
          have D := (PowerPackings.gapTransfer qs 0 lower hl).step;
          have U := (PowerPackings.gapTransfer qs 1 upper hu).step;
          (∀ (t : Nat), 2 ≤ t → y ≤ PowerPackings.orbit D x t ∨ PowerPackings.orbit U x t ≤ y) ↔
            ∀ (t : Nat), 2 ≤ t → t ≤ qs.length + 1 → y ≤ PowerPackings.orbit D x t ∨ PowerPackings.orbit U x t ≤ y := by
  sorry

theorem PackingBlocks.component_same_label :
    ∀ {V : Type u_1} {L : Type u_2} (M : PackingBlocks.Windows V L) {a b : V},
      PackingBlocks.Walk M.fixed a b →
        ∀ {x y : V} {i j : L},
          PackingBlocks.Supported M.fixed M.window i a x → PackingBlocks.Supported M.fixed M.window j b y → i = j := by
  sorry

theorem PackingBlocks.unique_neighbor :
    ∀ {V : Type u_1} {L : Type u_2} (M : PackingBlocks.Windows V L),
      (∀ {i : L} {a b c : V},
          PackingBlocks.Supported M.fixed M.window i a b → PackingBlocks.Supported M.fixed M.window i a c → b = c) →
        ∀ {a b c : V}, PackingBlocks.Free M.fixed a b → PackingBlocks.Free M.fixed a c → b = c := by
  sorry

theorem PowerClasses.sharedWithPast :
    ∀ (d K r x : Nat),
      (∃ i, i ≤ r ∧ PowerClasses.InWindow d K i x) ∧ PowerClasses.InWindow d K (r + 1) x ↔
        PowerClasses.InWindow d K r x ∧ PowerClasses.InWindow d K (r + 1) x := by
  sorry

theorem Packing.Delay.distinct_window_orders :
    ∀ (a l last : Int),
      a = l - 2 →
        5 ≤ l →
          2 * a + 1 ≤ last →
            Packing.Delay.RealizesWindows a l last (Packing.Delay.score a false) ∧
              Packing.Delay.RealizesWindows a l last (Packing.Delay.score a true) ∧
                ∃ s i t h,
                  0 ≤ i ∧
                    i ≤ last ∧
                      0 ≤ h ∧ h ≤ last ∧ Packing.Delay.precedes a false s i t h ∧ Packing.Delay.precedes a true t h s i := by
  sorry

theorem Packing.Delay.uniqueWindowOrder_iff :
    ∀ {L j : Nat}, 5 ≤ L → 1 ≤ j → (Packing.Delay.UniqueWindowOrder L j ↔ j ≤ L - 2) := by
  sorry

theorem PowerClasses.Transfer.path_to_start_iff :
    ∀ {g : PowerClasses.Transfer.Shared},
      PowerClasses.Transfer.Admissible g →
        (∀ (a : PowerClasses.Transfer.Rank × PowerClasses.Transfer.Rank), a ∈ g → 0 < a.fst ∧ 0 < a.snd) →
          ∀ (x t y : Nat),
            0 < y →
              (PowerClasses.Transfer.Path g (t, y) (0, x) ↔
                y ≤ PowerClasses.Transfer.boundary (fun z => PowerClasses.Transfer.lower z g) x t) := by
  sorry

theorem PowerClasses.Transfer.path_from_start_iff :
    ∀ {g : PowerClasses.Transfer.Shared},
      PowerClasses.Transfer.Admissible g →
        ∀ (top : PowerClasses.Transfer.Rank),
          (∀ (a : PowerClasses.Transfer.Rank × PowerClasses.Transfer.Rank), a ∈ g → a.fst < top ∧ a.snd < top) →
            ∀ (x t y : Nat),
              y < top →
                (PowerClasses.Transfer.Path g (0, x) (t, y) ↔
                  PowerClasses.Transfer.boundary (fun z => PowerClasses.Transfer.upper top z g) x t ≤ y) := by
  sorry

theorem Packing.Delay.unique_permutation_iff :
    ∀ {L j : Nat},
      5 ≤ L →
        1 ≤ j →
          ((∃ w,
              Packing.Delay.IsPacking L j w ∧ ∀ (v : List Packing.Delay.Position), Packing.Delay.IsPacking L j v → v = w) ↔
            j ≤ L - 2) := by
  sorry

theorem Packing.Delay.same_count_iff :
    ∀ {L j : Nat},
      5 ≤ L →
        1 ≤ j → (Packing.Delay.SameCount (Packing.Delay.IsPacking L j) (Packing.Delay.IncreasingPacking L j) ↔ j ≤ L - 2) := by
  sorry

theorem Packing.Delay.no_absolute_wilf_cutoff :
    ∀ (C : Nat),
      ∃ L j,
        5 ≤ L ∧
          C < j ∧
            (∀ (i : Nat),
                1 ≤ i →
                  i ≤ C → Packing.Delay.SameCount (Packing.Delay.IsPacking L i) (Packing.Delay.IncreasingPacking L i)) ∧
              ¬Packing.Delay.SameCount (Packing.Delay.IsPacking L j) (Packing.Delay.IncreasingPacking L j) := by
  sorry

end