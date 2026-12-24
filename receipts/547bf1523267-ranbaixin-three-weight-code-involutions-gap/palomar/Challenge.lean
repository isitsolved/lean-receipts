module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 547bf1523267; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FlatPlane.W
--   FlatPlane.eval8
--   FlatPlane.HasPlane

theorem FlatPlane.gap :
    ∀ (c : Fin 48 → FlatPlane.W),
      (∀ (b : FlatPlane.W),
          b ≠ 0 →
            FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) b = 20 ∨
              FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) b = 24 ∨ FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) b = 28) →
        ∀ (t : ℕ), FlatPlane.HasPlane c t → t ≤ 5 ∨ t = 7 := by
  sorry

theorem FlatPlane.both :
    ∃ c,
      (∀ (j : Fin 48), c j ≠ 0) ∧
        (∀ (x : FlatPlane.W),
            x ≠ 0 →
              FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 20 ∨
                FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 24 ∨ FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 28) ∧
          FlatPlane.HasPlane c 7 ∧ FlatPlane.HasPlane c 5 := by
  sorry

theorem FlatGap.doubles :
    ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module (ZMod 2) V] [inst_2 : Fintype V]
      (i : Fin 42 → V →ₗ[ZMod 2] ZMod 2),
      Fintype.card V = 64 →
        (∀ (j : Fin 42), i j ≠ 0) →
          (∀ (v : V), v ≠ 0 → FlatMoments.weight i v = 20 ∨ FlatMoments.weight i v = 24 ∨ FlatMoments.weight i v = 28) →
            ∀ [inst_3 : Fintype (V →ₗ[ZMod 2] ZMod 2)],
              (∀ (a : V →ₗ[ZMod 2] ZMod 2), FlatMoments.multiplicity i a ≤ 2) ∧
                {a | FlatMoments.multiplicity i a = 2}.card = FlatMoments.count i 28 ∧
                  (FlatMoments.count i 28 ≤ 5 ∨ FlatMoments.count i 28 = 7) := by
  sorry

theorem FlatGap.fano :
    ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module (ZMod 2) V] [inst_2 : Fintype V]
      (i : Fin 42 → V →ₗ[ZMod 2] ZMod 2),
      Fintype.card V = 64 →
        (∀ (j : Fin 42), i j ≠ 0) →
          (∀ (v : V), v ≠ 0 → FlatMoments.weight i v = 20 ∨ FlatMoments.weight i v = 24 ∨ FlatMoments.weight i v = 28) →
            FlatMoments.count i 28 = 7 →
              ∃ W, Module.finrank (ZMod 2) ↥W = 3 ∧ ∀ (x : V), FlatMoments.weight i x = 24 ↔ x ∈ W ∧ x ≠ 0 := by
  sorry

theorem FlatGap.all_matched :
    ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module (ZMod 2) V] [inst_2 : Fintype V]
      (i : Fin 42 → V →ₗ[ZMod 2] ZMod 2),
      Fintype.card V = 64 →
        (∀ (j : Fin 42), i j ≠ 0) →
          (∀ (v : V), v ≠ 0 → FlatMoments.weight i v = 20 ∨ FlatMoments.weight i v = 24 ∨ FlatMoments.weight i v = 28) →
            FlatMoments.count i 28 = 7 →
              ∀ (a : V →ₗ[ZMod 2] ZMod 2),
                FlatMoments.multiplicity i a = 2 → FlatMoments.partialCount i a 24 = 3 ∧ FlatMoments.partialCount i a 28 = 1 := by
  sorry

theorem FlatPlane.spectrum :
    ∀ (t : ℕ),
      (∃ c,
          (∀ (j : Fin 48), c j ≠ 0) ∧
            (∀ (x : FlatPlane.W),
                x ≠ 0 →
                  FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 20 ∨
                    FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 24 ∨
                      FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 28) ∧
              FlatPlane.HasPlane c t) ↔
        t ≤ 5 ∨ t = 7 := by
  sorry

end