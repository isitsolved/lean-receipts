module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 90b1dece598c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.Geometry.Hirsch.Polytope
--   OAI.Geometry.Hirsch.Simple
--   OAI.Geometry.Hirsch.graph
--   OAI.Geometry.Hirsch.Subpolynomial

theorem OAI.Geometry.Hirsch.not_polynomialHirsch :
    ¬∃ coeff power,
        ∀ (poly : OAI.Geometry.Hirsch.Polytope),
          OAI.Geometry.Hirsch.Simple poly.body →
            (OAI.Geometry.Hirsch.graph poly.body 1).Connected →
              ∀ (first last : poly.V), poly.dist 1 first last ≤ coeff * (poly.facetCount + 1) ^ power := by
  sorry

theorem OAI.Geometry.Hirsch.graph_diameter_beats_polynomials :
    ∃ family,
      (∀ᶠ (n : ℕ) in Filter.atTop,
          OAI.Geometry.Hirsch.Simple (family n).body ∧
            (OAI.Geometry.Hirsch.graph (family n).body 1).Connected ∧ (family n).facetCount = n) ∧
        (OAI.Geometry.Hirsch.Subpolynomial fun n => (family n).dimension) ∧
          ∀ (p : Polynomial ℝ),
            ∀ᶠ (n : ℕ) in Filter.atTop, Polynomial.eval (↑n) p < ↑(OAI.Geometry.Hirsch.graph (family n).body 1).diam := by
  sorry

end