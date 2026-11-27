module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 80631d7e117e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.Geometry.Hirsch.Polytope
--   OAI.Geometry.Hirsch.Simple
--   OAI.Geometry.Hirsch.graph
--   OAI.Geometry.Hirsch.Subpolynomial
--   OAI.Geometry.Hirsch.Superpolynomial

theorem OAI.Geometry.Hirsch.not_polynomialHirsch :
    ¬∃ coeff power,
        ∀ (poly : OAI.Geometry.Hirsch.Polytope),
          OAI.Geometry.Hirsch.Simple poly.body →
            (OAI.Geometry.Hirsch.graph poly.body 1).Connected →
              ∀ (first last : poly.V), poly.dist 1 first last ≤ coeff * (poly.facetCount + 1) ^ power := by
  sorry

theorem OAI.Geometry.Hirsch.superpolynomial_graph_diameter :
    ∃ family,
      (∀ᶠ (n : ℕ) in Filter.atTop,
          OAI.Geometry.Hirsch.Simple (family n).body ∧
            (OAI.Geometry.Hirsch.graph (family n).body 1).Connected ∧ (family n).facetCount = n) ∧
        (OAI.Geometry.Hirsch.Subpolynomial fun n => (family n).dimension) ∧
          OAI.Geometry.Hirsch.Superpolynomial fun n => (OAI.Geometry.Hirsch.graph (family n).body 1).diam := by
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

theorem OAI.Geometry.Hirsch.main :
    ∀ (moves : ℕ → ℕ),
      (∀ (n : ℕ), 0 < moves n) →
        OAI.Geometry.Hirsch.Subpolynomial moves →
          ∃ family,
            (∀ᶠ (n : ℕ) in Filter.atTop,
                let poly := (family n).poly;
                OAI.Geometry.Hirsch.Simple poly.body ∧
                  (OAI.Geometry.Hirsch.graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
              (OAI.Geometry.Hirsch.Subpolynomial fun n => (family n).poly.dimension) ∧
                (OAI.Geometry.Hirsch.Superpolynomial fun n =>
                    (family n).poly.dist (moves n) (family n).obj.high (family n).obj.low) ∧
                  ∀ (alpha : ℝ),
                    0 < alpha →
                      alpha < 1 →
                        ∀ (exponent : ℝ),
                          ∀ᶠ (n : ℕ) in Filter.atTop,
                            ∀ (first last : (family n).poly.V),
                              ↑n ^ (-alpha) ≤ (family n).obj.gap first last →
                                ↑n ^ exponent ≤ ↑((family n).poly.dist (moves n) first last) := by
  sorry

theorem OAI.Geometry.Hirsch.theorem_1_1 :
    ∀ (moves : ℕ → ℕ),
      (∀ (n : ℕ), 0 < moves n) →
        OAI.Geometry.Hirsch.Subpolynomial moves →
          ∃ family,
            (∀ᶠ (n : ℕ) in Filter.atTop,
                let poly := (family n).poly;
                OAI.Geometry.Hirsch.Simple poly.body ∧
                  (OAI.Geometry.Hirsch.graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
              (OAI.Geometry.Hirsch.Subpolynomial fun n => (family n).poly.dimension) ∧
                (OAI.Geometry.Hirsch.Superpolynomial fun n =>
                    (OAI.Geometry.Hirsch.graph (family n).poly.body (moves n)).diam) ∧
                  ∀ (alpha : ℝ),
                    0 < alpha →
                      alpha < 1 →
                        ∀ (exponent : ℝ),
                          ∀ᶠ (n : ℕ) in Filter.atTop,
                            ∀ (first last : (family n).poly.V),
                              ↑n ^ (-alpha) ≤ (family n).obj.gap first last →
                                ↑n ^ exponent ≤ ↑((family n).poly.dist (moves n) first last) := by
  sorry

theorem OAI.Geometry.Hirsch.theorem_1_2 :
    ∀ (a b : ℝ),
      0 < a →
        0 < b →
          ∃ c delta,
            0 < c ∧
              0 < delta ∧
                ∃ threshold,
                  ∀ (d excess : ℕ),
                    threshold ≤ min d excess →
                      ∃ poly,
                        OAI.Geometry.Hirsch.Simple poly.body ∧
                          (OAI.Geometry.Hirsch.graph poly.body 1).Connected ∧
                            poly.dimension = d ∧
                              poly.facetCount = d + excess ∧
                                ∃ first last,
                                  c * ↑excess * min (↑excess ^ a) (↑d ^ b) ≤
                                    ↑(poly.dist ⌊↑(min d excess) ^ delta⌋₊ first last) := by
  sorry

end