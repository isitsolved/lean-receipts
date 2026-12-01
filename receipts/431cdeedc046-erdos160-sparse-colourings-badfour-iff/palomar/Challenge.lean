module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 431cdeedc046; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RowObstructions.badFour
--   RowObstructions.Entry
--   RowObstructions.Row
--   RowObstructions.bad
--   RowObstructions.mass
--   RowObstructions.load
--   RowObstructions.pack
--   RowObstructions.cap
--   RowObstructions.rowWitnesses.all
--   RowObstructions.allRows.all
--   RowObstructions.rowWitnesses
--   RowObstructions.allRows
--   RowObstructions.positionWitnesses.all
--   RowObstructions.holeOK
--   RowObstructions.positionWitnesses
--   RowObstructions.missesSite

theorem RowObstructions.badFour_iff :
    ∀ (a b c d : Fin 7), RowObstructions.badFour a b c d = true ↔ {a, b, c, d}.card ≤ 2 := by
  sorry

theorem RowObstructions.mass_le_of_all_fail :
    ∀ (pack : List RowObstructions.Entry) (S : Finset RowObstructions.Row),
      (∀ e ∈ pack, ∃ r ∈ S, RowObstructions.bad e.1 r = true) →
        RowObstructions.mass pack ≤ ∑ r ∈ S, RowObstructions.load pack r := by
  sorry

theorem RowObstructions.seven_on_subfamily :
    ∀ (pack : List RowObstructions.Entry) (S : Finset RowObstructions.Row) (cap : ℕ),
      (∀ r ∈ S, RowObstructions.load pack r ≤ cap) →
        S.card * cap < RowObstructions.mass pack →
          ∃ f, ∀ r ∈ S, 3 ≤ {f r.1, f (r.1 + r.2), f (r.1 + 2 * r.2), f (r.1 + 3 * r.2)}.card := by
  sorry

theorem RowObstructions.totalMass :
    RowObstructions.mass RowObstructions.pack = 331437227 := by
  sorry

theorem RowObstructions.allRowLoads :
    ∀ (a d : ℕ),
      0 < d → a + 3 * d < 78 → RowObstructions.load RowObstructions.pack (a, d) ≤ RowObstructions.cap := by
  sorry

theorem RowObstructions.sevenColoursForSparseFamilies :
    ∀ (S : Finset RowObstructions.Row),
      (∀ r ∈ S, 0 < r.2 ∧ r.1 + 3 * r.2 < 78) →
        S.card ≤ 331 → ∃ f, ∀ r ∈ S, 3 ≤ {f r.1, f (r.1 + r.2), f (r.1 + 2 * r.2), f (r.1 + 3 * r.2)}.card := by
  sorry

theorem RowObstructions.rowCertificates :
    (RowObstructions.rowWitnesses.all fun rw =>
        RowObstructions.allRows.all fun r => RowObstructions.bad rw.2 r == (r == rw.1)) =
      true := by
  sorry

theorem RowObstructions.colourAfterRowDeletion :
    ∀ {r0 : RowObstructions.Row},
      r0 ∈ List.map Prod.fst RowObstructions.rowWitnesses →
        ∃ f, ∀ r ∈ RowObstructions.allRows, r ≠ r0 → 3 ≤ {f r.1, f (r.1 + r.2), f (r.1 + 2 * r.2), f (r.1 + 3 * r.2)}.card := by
  sorry

theorem RowObstructions.positionCertificates :
    RowObstructions.positionWitnesses.all RowObstructions.holeOK = true := by
  sorry

theorem RowObstructions.colourAfterPositionDeletion :
    ∀ {h : ℕ},
      h ∈ List.map Prod.fst RowObstructions.positionWitnesses →
        ∃ f,
          ∀ r ∈ RowObstructions.allRows,
            RowObstructions.missesSite r h = true → 3 ≤ {f r.1, f (r.1 + r.2), f (r.1 + 2 * r.2), f (r.1 + 3 * r.2)}.card := by
  sorry

theorem RowObstructions.sevenOnSevenIncidentRows :
    ∀ (p : ℕ),
      p = 26 ∨ p = 51 →
        ∀ (S : Finset RowObstructions.Row),
          (∀ r ∈ S, r ∈ RowObstructions.allRows) →
            {r ∈ S | RowObstructions.missesSite r p = false}.card ≤ 7 →
              ∃ f, ∀ r ∈ S, 3 ≤ {f r.1, f (r.1 + r.2), f (r.1 + 2 * r.2), f (r.1 + 3 * r.2)}.card := by
  sorry

end