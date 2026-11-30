module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7918b5883302; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FenceHomometry.Antichain
--   FenceHomometry.rho
--   FenceHomometry.IsOrbit
--   FenceHomometry.nth
--   FenceHomometry.chiOrbit
--   FenceHomometry.chi
--   FenceHomometry.ground
--   FenceHomometry.orbitA
--   FenceHomometry.orbitB
--   FenceHomometry.Homometric
--   FenceHomometry.Conjecture54a

theorem FenceHomometry.rho_antichain :
    ∀ (a t : ℕ) (A : Finset ℕ), FenceHomometry.Antichain a t (FenceHomometry.rho a t A) := by
  sorry

theorem FenceHomometry.isOrbit_minimalPeriod :
    ∀ (a t : ℕ) (O : List (List ℕ)),
      FenceHomometry.IsOrbit a t O → Function.minimalPeriod (FenceHomometry.rho a t) (FenceHomometry.nth O 0) = O.length := by
  sorry

theorem FenceHomometry.isOrbit_chiOrbit :
    ∀ (a t : ℕ) (O : List (List ℕ)),
      FenceHomometry.IsOrbit a t O →
        FenceHomometry.chiOrbit a t (FenceHomometry.nth O 0) =
          ∑ i ∈ Finset.range O.length, FenceHomometry.chi (FenceHomometry.nth O i) := by
  sorry

theorem FenceHomometry.ground_three_fourteen :
    FenceHomometry.ground 3 14 = Finset.Icc 1 41 := by
  sorry

theorem FenceHomometry.orbitA_isOrbit :
    FenceHomometry.IsOrbit 3 14 FenceHomometry.orbitA := by
  sorry

theorem FenceHomometry.orbitB_isOrbit :
    FenceHomometry.IsOrbit 3 14 FenceHomometry.orbitB := by
  sorry

theorem FenceHomometry.antichain_A :
    FenceHomometry.Antichain 3 14 {12, 24, 35} := by
  sorry

theorem FenceHomometry.antichain_B :
    FenceHomometry.Antichain 3 14 {12, 19, 29, 36} := by
  sorry

theorem FenceHomometry.minimalPeriod_A :
    Function.minimalPeriod (FenceHomometry.rho 3 14) {12, 24, 35} = 90 := by
  sorry

theorem FenceHomometry.minimalPeriod_B :
    Function.minimalPeriod (FenceHomometry.rho 3 14) {12, 19, 29, 36} = 90 := by
  sorry

theorem FenceHomometry.chiOrbit_A :
    FenceHomometry.chiOrbit 3 14 {12, 24, 35} = 792 := by
  sorry

theorem FenceHomometry.chiOrbit_B :
    FenceHomometry.chiOrbit 3 14 {12, 19, 29, 36} = 798 := by
  sorry

theorem FenceHomometry.not_homometric_three_fourteen :
    ¬FenceHomometry.Homometric 3 14 := by
  sorry

theorem FenceHomometry.conjecture54a_false :
    ¬FenceHomometry.Conjecture54a := by
  sorry

end