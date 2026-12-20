module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5c23dfaa7178; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem FermionBounds.sharp_through_fourteen :
    ∀ {ι : Type} [inst : LinearOrder ι] [inst_1 : Fintype ι] {m n K : ℕ},
      Fintype.card ι = 2 * m →
        m ≤ 7 →
          n ≤ m →
            K ≤ 2 * n →
              B26.Fock.DensityBound ι (2 * n) K (B26.catalogue m n K) ∧
                ∃ x z,
                  B26.Fock.Degree K x ∧
                    B26.Fock.Degree (2 * n) z ∧
                      0 < B26.Fock.sq x ∧
                        0 < B26.Fock.sq z ∧ B26.Fock.rayleigh x z = B26.catalogue m n K * B26.Fock.sq x * B26.Fock.sq z := by
  sorry

theorem FermionBounds.all_eight :
    ∀ {ι : Type} [inst : LinearOrder ι] [inst_1 : Fintype ι] {m n K : ℕ},
      Fintype.card ι = 2 * m → n ≤ m → n ≤ 4 → K ≤ 2 * n → B26.Fock.DensityBound ι (2 * n) K (B26.catalogue m n K) := by
  sorry

theorem FermionBounds.sharp_eight :
    ∀ {ι : Type} [inst : LinearOrder ι] [inst_1 : Fintype ι] {m K : ℕ},
      Fintype.card ι = 2 * m →
        4 ≤ m →
          K ≤ 8 →
            B26.Fock.DensityBound ι 8 K (B26.catalogue m 4 K) ∧
              ∃ x z,
                B26.Fock.Degree K x ∧
                  B26.Fock.Degree 8 z ∧
                    0 < B26.Fock.sq x ∧
                      0 < B26.Fock.sq z ∧ B26.Fock.rayleigh x z = B26.catalogue m 4 K * B26.Fock.sq x * B26.Fock.sq z := by
  sorry

theorem FermionBounds.sharp_two_holes :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : LinearOrder ι] {m n K : ℕ},
      Fintype.card ι = 2 * m →
        m = n + 1 →
          K ≤ 2 * n →
            B26.Fock.DensityBound ι (2 * n) K (B26.catalogue m n K) ∧
              ∃ x z,
                B26.Fock.Degree K x ∧
                  B26.Fock.Degree (2 * n) z ∧
                    0 < B26.Fock.sq x ∧
                      0 < B26.Fock.sq z ∧ B26.Fock.rayleigh x z = B26.catalogue m n K * B26.Fock.sq x * B26.Fock.sq z := by
  sorry

end