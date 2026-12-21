module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 238ebc08afaf; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.PhotonStatistics.possible
--   Theory.PhotonStatistics.data
--   Theory.PhotonStatistics.explains
--   Theory.PhotonStatistics.critical
--   Theory.PhotonStatistics.strict
--   Theory.PhotonStatistics.firstThree
--   Theory.PhotonStatistics.reports

theorem Theory.PhotonStatistics.criterion :
    ∀ {m a b : ℕ} {X Y U V : ℝ},
      0 < a →
        a < b →
          b < m →
            0 < X →
              0 < Y →
                0 < U →
                  0 < V →
                    (Theory.PhotonStatistics.possible m a b X Y U V ↔
                      Theory.SymmetricMoments.accepts (↑a) (↑b) (X / Y) (U / V)) := by
  sorry

theorem Theory.PhotonStatistics.optimal :
    ∀ {δ : ℝ} {m a b : ℕ},
      0 < a →
        a < b →
          b < m →
            0 ≤ δ →
              δ < 1 →
                ((∀ (P : ℕ → ℝ),
                    HasSum P 1 →
                      (∀ (n : ℕ), 0 < P n) →
                        Theory.SymmetricMoments.Adjacent (Theory.PhotonStatistics.data P) →
                          Theory.PhotonStatistics.explains P m a b δ) ↔
                  Theory.PhotonStatistics.critical ↑a ↑b ≤ δ) := by
  sorry

theorem Theory.PhotonStatistics.strict_example :
    ∀ {δ : ℝ} {m a b : ℕ},
      0 < a →
        a < b →
          b < m →
            0 ≤ δ →
              δ < 1 →
                δ < Theory.PhotonStatistics.critical ↑a ↑b →
                  ∃ P,
                    HasSum P 1 ∧
                      (∀ (n : ℕ), 0 < P n) ∧ Theory.PhotonStatistics.strict P ∧ ¬Theory.PhotonStatistics.explains P m a b δ := by
  sorry

theorem Theory.PhotonStatistics.any_three :
    ∀ {p r q : ℕ} {P : ℕ → ℝ},
      (∀ (n : ℕ), 0 < P n) →
        Theory.PhotonStatistics.strict P →
          0 < p →
            0 < r →
              0 < q →
                ∀ (m : ℕ),
                  Theory.PhotonStatistics.firstThree m p r q
                    (Theory.PhotonStatistics.data P (m + q) / Theory.PhotonStatistics.data P m)
                    (Theory.PhotonStatistics.data P (m + p + q) / Theory.PhotonStatistics.data P (m + p))
                    (Theory.PhotonStatistics.data P (m + p + r + q) / Theory.PhotonStatistics.data P (m + p + r)) := by
  sorry

theorem Theory.PhotonStatistics.beyond_adjacent :
    ∃ P,
      HasSum P 1 ∧
        (∀ (j : ℕ), 0 < P j) ∧
          Theory.PhotonStatistics.strict P ∧
            (∀ (m p r q : ℕ),
                0 < p →
                  0 < r →
                    0 < q →
                      Theory.PhotonStatistics.firstThree m p r q
                        (Theory.PhotonStatistics.data P (m + q) / Theory.PhotonStatistics.data P m)
                        (Theory.PhotonStatistics.data P (m + p + q) / Theory.PhotonStatistics.data P (m + p))
                        (Theory.PhotonStatistics.data P (m + p + r + q) / Theory.PhotonStatistics.data P (m + p + r))) ∧
              Theory.PhotonStatistics.reports P 4 1 3 (57 / 3641) (3641 / 57) (65 / 32769) (32769 / 65) ∧
                ∀ (X Y U V : ℝ),
                  Theory.Droplet.MomentFit.within (1 / 4) X
                      (Theory.PhotonStatistics.data P 3 / Theory.PhotonStatistics.data P 1) →
                    Theory.Droplet.MomentFit.within (1 / 4) Y
                        (Theory.PhotonStatistics.data P 7 / Theory.PhotonStatistics.data P 5) →
                      Theory.Droplet.MomentFit.within (1 / 4) U
                          (Theory.PhotonStatistics.data P 4 / Theory.PhotonStatistics.data P 1) →
                        Theory.Droplet.MomentFit.within (1 / 4) V
                            (Theory.PhotonStatistics.data P 7 / Theory.PhotonStatistics.data P 4) →
                          ¬Theory.PhotonStatistics.possible 4 1 3 X Y U V := by
  sorry

end