module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 755b33ec62ab; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   MW.Word
--   MW.RationalWord
--   MW.Board
--   MW.word
--   MW.Path
--   MW.Degree
--   MW.V
--   MW.mu
--   MW.TopFace
--   MW.avoids
--   MW.Counts
--   MW.Cell
--   MW.fTriangle
--   MW.WordF
--   MW.hTriangle
--   MW.WordH
--   MW.excursion
--   MW.gain
--   MW.WFace
--   MW.exactJ
--   MW.bin
--   MW.WFacet
--   MW.F
--   MW.H
--   MW.Good
--   MW.jumps
--   MW.Sub
--   MW.up
--   MW.dn
--   MW.units
--   MW.oriented
--   MW.MaxRow
--   MW.allPaths
--   MW.f
--   MW.h
--   MW.Test

theorem MW.question314 :
    ∀ (a b n i j : Nat),
      0 < a →
        0 < b →
          j ≤ i →
            (∀ (w : MW.Word), MW.RationalWord a b n w ↔ ∃ p, MW.Board a b n p ∧ MW.word p = w) ∧
              (∀ (p : MW.Path),
                  MW.Board a b n p →
                    MW.Degree a b n (MW.V p) (MW.mu p) ∧ (MW.TopFace a b n (MW.V p) ↔ MW.avoids (MW.word p))) ∧
                MW.Counts (MW.Cell a b n i j) (MW.fTriangle a b n i j) ∧
                  MW.Counts (MW.WordF a b n i j) (MW.fTriangle a b n i j) ∧
                    ∃ m, MW.hTriangle a b n i j = ↑m ∧ MW.Counts (MW.WordH a b n i j) m := by
  sorry

theorem MW.profile_counts :
    ∀ (ds : List Int) (n i j : Nat),
      j ≤ i →
        (MW.excursion 0 ds ∧ n = i + 1 + MW.gain ds ∧ ds.length ≤ i + 1 →
            MW.Counts (MW.WFace (MW.exactJ ds) n i j) (MW.bin i j * MW.bin (j + 1) ds.length) ∧
              MW.Counts (MW.WFacet (MW.exactJ ds) n i j) (if ds.length = j ∨ ds.length = j + 1 then MW.bin i j else 0)) ∧
          (¬(MW.excursion 0 ds ∧ n = i + 1 + MW.gain ds ∧ ds.length ≤ i + 1) →
            MW.Counts (MW.WFace (MW.exactJ ds) n i j) 0 ∧ MW.Counts (MW.WFacet (MW.exactJ ds) n i j) 0) := by
  sorry

theorem MW.closedF :
    ∀ (ds : List Int) (n i j : Nat),
      j ≤ i → MW.excursion 0 ds → n = i + 1 + MW.gain ds → MW.F (MW.exactJ ds) n i j = MW.bin i j * MW.bin (j + 1) ds.length := by
  sorry

theorem MW.closedH :
    ∀ (ds : List Int) (n i j : Nat),
      j ≤ i →
        MW.excursion 0 ds →
          n = i + 1 + MW.gain ds → MW.H (MW.exactJ ds) n i j = if ds.length = j ∨ ds.length = j + 1 then MW.bin i j else 0 := by
  sorry

theorem MW.row_only :
    ∀ {p : MW.Path} {n i : Nat} {ds : List Int},
      MW.Good n p → MW.jumps p = ds → MW.mu p = i → MW.excursion 0 ds ∧ n = i + 1 + MW.gain ds ∧ ds.length ≤ i + 1 := by
  sorry

theorem MW.degree_mu :
    ∀ {a b n : Nat} {p : MW.Path}, MW.Board a b n p → MW.Degree a b n (MW.V p) (MW.mu p) := by
  sorry

theorem MW.top_iff :
    ∀ {a b n : Nat} {p : MW.Path}, MW.Board a b n p → (MW.TopFace a b n (MW.V p) ↔ MW.avoids (MW.word p)) := by
  sorry

theorem MW.capacity :
    ∀ {p q : MW.Path}, MW.Sub p q → MW.up p = MW.up q → MW.dn p = MW.dn q → List.length q ≤ MW.units p := by
  sorry

theorem MW.attain :
    ∀ {a b n : Nat} {p : MW.Path},
      MW.Board a b n p → ∃ q, MW.Board a b n q ∧ MW.Sub p q ∧ List.length q = MW.units p := by
  sorry

theorem MW.board_word :
    ∀ (a b n : Nat) (p : MW.Path), MW.RationalWord a b n (MW.word p) ↔ MW.Board a b n p := by
  sorry

theorem MW.parse_rational :
    ∀ {a b n : Nat} {w : MW.Word},
      0 < a → 0 < b → MW.RationalWord a b n w → ∃ p, MW.Board a b n p ∧ MW.word p = w := by
  sorry

theorem MW.cell_words :
    ∀ (a b n i j : Nat),
      MW.Counts (MW.Cell a b n i j) (MW.fTriangle a b n i j) ∧ MW.Counts (MW.WordF a b n i j) (MW.fTriangle a b n i j) := by
  sorry

theorem MW.h_eq :
    ∀ (a b n i j : Nat), j ≤ i → MW.hTriangle a b n i j = ↑(MW.oriented a b n i j) := by
  sorry

theorem MW.max_count :
    ∀ (a b n i j : Nat), MW.Counts (MW.MaxRow a b n i j) (MW.oriented a b n i j) := by
  sorry

theorem MW.corollary :
    ∀ (n i j : Nat),
      j ≤ i →
        (∀ (k : Nat), k ≤ i → MW.Counts (MW.WFace MW.allPaths n i k) (MW.f n i k)) ∧
          (∀ (k : Nat), k ≤ i → MW.Counts (MW.WFacet MW.allPaths n i k) (MW.h n i k)) ∧
            ↑(MW.h n i j) =
                (List.map (fun k => (-1) ^ (j - k) * ↑(MW.bin (i - k) (j - k)) * ↑(MW.f n i k)) (List.range (j + 1))).sum ∧
              MW.f n i j = (List.map (fun k => MW.bin (i - k) (i - j) * MW.h n i k) (List.range (j + 1))).sum := by
  sorry

theorem MW.profiled :
    ∀ (R : MW.Test) (n i j : Nat),
      j ≤ i →
        ↑(MW.H R n i j) =
            (List.map (fun k => (-1) ^ (j - k) * ↑(MW.bin (i - k) (j - k)) * ↑(MW.F R n i k)) (List.range (j + 1))).sum ∧
          MW.F R n i j = (List.map (fun k => MW.bin (i - k) (i - j) * MW.H R n i k) (List.range (j + 1))).sum := by
  sorry

end