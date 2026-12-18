module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 781ad8fa9f05; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BinaryCube.Vec
--   BinaryCube.LinearCode
--   Propelinear.Packing
--   BinaryCube.origin
--   Propelinear.freeAt
--   Propelinear.support
--   Propelinear.differences

theorem BinaryCube.improve :
    ∀ (n k d : ℕ),
      4 ≤ n →
        2 ≤ k →
          k ≤ n →
            2 ≤ d →
              d ≤ 2 * k →
                ∀ (F : Set (Set (BinaryCube.Vec (Fin n)))),
                  BinaryCube.LinearCode n k d F →
                    ∃ H,
                      Propelinear.Packing (BinaryCube.origin (Fin n)) (2 ^ k) (2 ^ (k - (d + 1) / 2)) H ∧ F.ncard < H.ncard := by
  sorry

theorem BinaryCube.regular :
    ∀ (n : ℕ),
      4 ≤ n →
        ∃ C D,
          Propelinear.freeAt (BinaryCube.origin (Fin n)) C ∧
            Propelinear.freeAt (BinaryCube.origin (Fin n)) D ∧ Nat.card ↥C = 2 ^ n ∧ Nat.card ↥D = 2 ^ n ∧ C ⊓ D = ⊥ := by
  sorry

theorem Propelinear.support_formula :
    ∀ {G : Type u_1} {X : Type u_2} [inst : Group G] [inst_1 : MulAction G X] [Finite G]
      (o : X) (C D : Subgroup G),
      Propelinear.freeAt o C →
        Propelinear.freeAt o D →
          (Propelinear.support o C ∩ Propelinear.support o D).ncard =
            Nat.card ↥(C ⊓ D) * (Propelinear.differences o C D).ncard := by
  sorry

theorem Propelinear.cross_bound :
    ∀ {G : Type u_1} {X : Type u_2} [inst : Group G] [inst_1 : MulAction G X] [Finite G]
      {P : Type u_3} [inst_3 : Group P] (π : G →* P) (o : X) (C D : Subgroup G),
      Propelinear.freeAt o C →
        Propelinear.freeAt o D →
          Subgroup.map π C ⊓ Subgroup.map π D = ⊥ →
            (Propelinear.support o C ∩ Propelinear.support o D).ncard ≤
              Nat.card ↥(C ⊓ π.ker) * (Propelinear.differences o C D).ncard := by
  sorry

theorem Propelinear.augment :
    ∀ {G : Type u_1} {X : Type u_2} [inst : Group G] [inst_1 : MulAction G X] [Finite G] (o : X)
      (size cap : ℕ),
      cap < size →
        ∀ (F H : Set (Subgroup G)),
          Propelinear.Packing o size cap F →
            Propelinear.Packing o size cap H →
              (∀ C ∈ F,
                  ∀ D ∈ H,
                    (Propelinear.support o C ∩ Propelinear.support o D).ncard ≤
                      cap * (Propelinear.differences o C D).ncard) →
                Propelinear.Packing o size cap (F ∪ H) ∧ (F ∪ H).ncard = F.ncard + H.ncard := by
  sorry

theorem Propelinear.descend :
    ∀ {G : Type u_1} {X : Type u_2} [inst : Group G] [inst_1 : MulAction G X] [Finite G] (o : X)
      (C D : Subgroup G) (n k : ℕ),
      k ≤ n →
        Propelinear.freeAt o C →
          Propelinear.freeAt o D →
            Nat.card ↥C = 2 ^ n →
              Nat.card ↥D = 2 ^ n →
                C ⊓ D = ⊥ →
                  ∃ A B,
                    A ≤ C ∧
                      B ≤ D ∧
                        Propelinear.freeAt o A ∧
                          Propelinear.freeAt o B ∧ Nat.card ↥A = 2 ^ k ∧ Nat.card ↥B = 2 ^ k ∧ A ⊓ B = ⊥ := by
  sorry

end