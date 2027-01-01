module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2307c881e99f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Planar.Target
--   Planar.Stack.pair

theorem Planar.planar_treewidth :
    Planar.Target := by
  sorry

theorem PlanarVerification.width_and_decomposition :
    ∃ M C k,
      1 ≤ C ∧
        1 ≤ k ∧
          (∀ (x : List Bool), (M.atClock C k x).state = none) ∧
            ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
              OMA.S_b2_tcs_0771.IsPlanar G →
                ∃ w L,
                  IsLeast (OMA.S_b2_tcs_0771.widths G) w ∧
                    L.Valid G Finset.univ (w + 1).toNat ∧
                      OMA.S_b2_tcs_0771.Writes (M.atClock C k (OMA.S_b2_tcs_0771.encode G))
                        (Planar.Stack.pair (OMA.S_b2_tcs_0771.signedBinary w) L.code) := by
  sorry

end