module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f64ed38b8172; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PalomarMeyniel.twoThirds :
    ∃ e,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
        (∀ (n : ℕ), 0 < e n) ∧
          ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V),
            G.Connected → ↑(MeynielConjecture.copNumber G) ≤ ↑(Fintype.card V) ^ (2 / 3 + e (Fintype.card V)) := by
  sorry

theorem PalomarMeyniel.soft :
    ∃ ε C,
      0 < ε ∧
        0 < C ∧
          ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V),
            G.Connected → ↑(MeynielConjecture.copNumber G) ≤ C * ↑(Fintype.card V) ^ (1 - ε) := by
  sorry

end