module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 734c92494ff5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.OverlapDimension.possible
--   Theory.OverlapDimension.Allowed
--   Theory.OverlapDimension.binary
--   Theory.OverlapDimension.Bands.Certified
--   Theory.OverlapDimension.Bands.Orders

theorem Theory.OverlapDimension.qutrit_iff :
    ∀ {f u v : ℝ},
      (∃ X Y, X * Y = Y * X ∧ Theory.OverlapDimension.possible X Y f u v) ↔ Theory.OverlapDimension.Allowed f u v := by
  sorry

theorem Theory.OverlapDimension.compress_three :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
      {ρ σ : Matrix ι ι ℂ},
      ρ.PosSemidef →
        σ.PosSemidef →
          ρ.trace = 1 →
            σ.trace = 1 →
              ∃ X Y,
                X * Y = Y * X ∧
                  Theory.OverlapDimension.possible X Y (Theory.RenyiRange.quantumAffinity ρ σ)
                    (Theory.RenyiRange.petz ρ σ (3 / 4)) (Theory.RenyiRange.petz σ ρ (3 / 4)) := by
  sorry

theorem Theory.OverlapDimension.minimal :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (ρ σ : Matrix ι ι ℂ),
      ρ.PosSemidef →
        σ.PosSemidef →
          ρ.trace = 1 →
            σ.trace = 1 →
              (∃ z,
                  Theory.OverlapDimension.binary (Theory.RenyiRange.quantumAffinity ρ σ)
                    (Theory.RenyiRange.petz ρ σ (3 / 4)) z) ∧
                (∃ z,
                    Theory.OverlapDimension.binary (Theory.RenyiRange.quantumAffinity ρ σ) z
                      (Theory.RenyiRange.petz σ ρ (3 / 4))) ∧
                  ∃ z,
                    Theory.OverlapDimension.binary z (Theory.RenyiRange.petz ρ σ (3 / 4))
                      (Theory.RenyiRange.petz σ ρ (3 / 4)) := by
  sorry

theorem Theory.OverlapDimension.half_error :
    ∀ {ρ σ : Matrix (Fin 2) (Fin 2) ℂ},
      ρ.PosSemidef →
        σ.PosSemidef →
          ρ.trace = 1 →
            σ.trace = 1 →
              (1 - 1 / 2) * (1 / 729) ≤ Theory.RenyiRange.quantumAffinity ρ σ →
                Theory.RenyiRange.petz ρ σ (3 / 4) ≤ (1 + 1 / 2) * (1 / 81) →
                  Theory.RenyiRange.petz σ ρ (3 / 4) ≤ (1 + 1 / 2) * (1 / 6561) → False := by
  sorry

theorem Theory.OverlapDimension.relative :
    ∀ {δ : ℝ},
      0 ≤ δ →
        δ < 1 →
          ∃ X Y,
            X.PosSemidef ∧
              Y.PosSemidef ∧
                X.trace = 1 ∧
                  Y.trace = 1 ∧
                    X * Y = Y * X ∧
                      0 < Theory.RenyiRange.quantumAffinity X Y ∧
                        0 < Theory.RenyiRange.petz X Y (3 / 4) ∧
                          0 < Theory.RenyiRange.petz Y X (3 / 4) ∧
                            ∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
                              ρ.PosSemidef →
                                σ.PosSemidef →
                                  ρ.trace = 1 →
                                    σ.trace = 1 →
                                      (1 - δ) * Theory.RenyiRange.quantumAffinity X Y ≤
                                          Theory.RenyiRange.quantumAffinity ρ σ →
                                        Theory.RenyiRange.petz ρ σ (3 / 4) ≤ (1 + δ) * Theory.RenyiRange.petz X Y (3 / 4) →
                                          Theory.RenyiRange.petz σ ρ (3 / 4) ≤
                                              (1 + δ) * Theory.RenyiRange.petz Y X (3 / 4) →
                                            False := by
  sorry

theorem Theory.OverlapDimension.witness :
    ∀ {ρ σ : Matrix (Fin 2) (Fin 2) ℂ},
      ρ.PosSemidef →
        σ.PosSemidef →
          ρ.trace = 1 →
            σ.trace = 1 →
              (1 - 3 / 200) * (1 / 4) ≤ Theory.RenyiRange.quantumAffinity ρ σ →
                Theory.RenyiRange.petz ρ σ (3 / 4) ≤ (1 + 3 / 200) * (1 / 3) →
                  Theory.RenyiRange.petz σ ρ (3 / 4) ≤ (1 + 3 / 200) * (3 / 16) → False := by
  sorry

theorem Theory.OverlapDimension.Bands.dimension :
    ∀ {ι : Type u_1} [inst : Fintype ι] {a t H : ℝ} {κ : Type u_2}
      [inst_1 : Fintype κ] {d : ℕ} {A B : κ → ℝ} [inst_2 : DecidableEq ι] {ρ σ : Matrix ι ι ℂ},
      ρ.PosSemidef →
        σ.PosSemidef →
          ρ.trace = 1 →
            σ.trace = 1 →
              d < Fintype.card κ + 2 →
                0 ≤ a →
                  0 ≤ t →
                    t ≤ H →
                      Theory.RenyiRange.petz ρ σ (1 - a) < t ^ a →
                        ↑d * H < 1 →
                          (∀ (i : κ),
                              Theory.OverlapDimension.Bands.Certified (fun s => Theory.RenyiRange.petz ρ σ (1 - s)) d (A i)
                                (B i)) →
                            (∀ (i l : κ), i ≠ l → B i ≤ A l ∨ B l ≤ A i) →
                              (∀ (i : κ), t ≤ A i) → (∀ (i : κ), B i ≤ H) → d < Fintype.card ι := by
  sorry

theorem Theory.OverlapDimension.Bands.Orders.sharp :
    ∀ {n : ℕ} (R : Theory.OverlapDimension.Bands.Orders n) {δ : ℝ},
      0 < n →
        0 ≤ δ →
          δ < 1 →
            ∃ X Y,
              X.PosDef ∧
                Y.PosDef ∧
                  X.trace = 1 ∧
                    Y.trace = 1 ∧
                      X * Y = Y * X ∧
                        (∀ (s : ℝ), 0 < Theory.RenyiRange.petz X Y (1 - s)) ∧
                          ∀ (ι : Type u_1) [inst : Fintype ι] [inst_1 : DecidableEq ι] (ρ σ : Matrix ι ι ℂ),
                            ρ.PosSemidef →
                              σ.PosSemidef →
                                ρ.trace = 1 →
                                  σ.trace = 1 →
                                    (∀ (s : ℝ),
                                        R.observed s →
                                          (1 - δ) * Theory.RenyiRange.petz X Y (1 - s) ≤
                                              Theory.RenyiRange.petz ρ σ (1 - s) ∧
                                            Theory.RenyiRange.petz ρ σ (1 - s) ≤
                                              (1 + δ) * Theory.RenyiRange.petz X Y (1 - s)) →
                                      n + 2 ≤ Fintype.card ι := by
  sorry

end