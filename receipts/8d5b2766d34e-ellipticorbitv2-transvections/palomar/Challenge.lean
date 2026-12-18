module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8d5b2766d34e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   EllProof.m3
--   EllProof.R
--   EllProof.T
--   EllProof.id3
--   EllProof.U
--   EllProof.Z
--   EllProof.el
--   EllProof.wr
--   EllProof.gword
--   EllProof.ix
--   EllProof.det
--   EllProof.delta

theorem EllProof.transvections :
    EllProof.m3 EllProof.R EllProof.T = EllProof.id3 ∧
      EllProof.m3 [2, 6, 0, 0, 7, 5, 1, 5, 4] EllProof.U = EllProof.id3 ∧
        EllProof.m3 EllProof.Z EllProof.U = EllProof.m3 EllProof.U (EllProof.el 1 4) ∧
          EllProof.m3 (EllProof.wr [EllProof.R, EllProof.Z, EllProof.T]) EllProof.U =
              EllProof.m3 EllProof.U (EllProof.el 5 4) ∧
            EllProof.m3 (EllProof.wr [EllProof.T, EllProof.Z, EllProof.R]) EllProof.U =
                EllProof.m3 EllProof.U (EllProof.el 6 4) ∧
              4 ⊗ 4 ⊗ 4 = 5 := by
  sorry

theorem EllProof.relation :
    EllProof.gword [0, 1, 0, 1, 0, 1] = ([6, 5, 1, 7], EllProof.ix) ∧
      EllProof.det (EllProof.delta [6, 5, 1, 7]) ≠ 0 := by
  sorry

theorem Passport.invariant :
    ∀ {K : Type} [inst : Lean.Grind.CommRing K] (a b c d x y : K),
      2 = 0 →
        a * d - b * c = 1 →
          x ^ 8 = x →
            y ^ 8 = y → (a * x + b * y) ^ 4 * (c * x + d * y) ^ 4 = (a * c) ^ 4 * x + (b * d) ^ 4 * y + x ^ 4 * y ^ 4 := by
  sorry

end