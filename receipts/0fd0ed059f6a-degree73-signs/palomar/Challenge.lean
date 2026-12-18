module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0fd0ed059f6a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Radial99.u.length
--   Radial99.z.length
--   Radial99.xs.length
--   Radial99.ys.length
--   Radial99.pos
--   Radial99.shift
--   Radial99.u
--   Radial99.z
--   Radial99.reverseAt
--   Radial99.p.length
--   Radial99.q.length
--   Radial99.fourier
--   Radial99.p
--   Radial99.q
--   Radial99.p0
--   Radial99.q0

theorem Radial99.signs :
    Radial99.u.length = 51 ∧
      Radial99.z.length = 50 ∧
        Radial99.xs.length = 24 ∧
          Radial99.ys.length = 25 ∧
            Radial99.pos (Radial99.shift 240 Radial99.u) = true ∧
              Radial99.pos (Radial99.shift 256 Radial99.z) = true ∧
                Radial99.pos (Radial99.shift 1 (Radial99.reverseAt Radial99.z 256).reverse) = true := by
  sorry

theorem Radial99.transform :
    Radial99.p.length = 100 ∧ Radial99.q.length = 100 ∧ Radial99.fourier Radial99.p = Radial99.q := by
  sorry

theorem Radial99.ratio :
    0 < Radial99.p0 ∧
      0 < Radial99.q0 ∧ (30 * 106 * 1000) ^ 36 * Radial99.p0 < (333 * 9493) ^ 36 * Radial99.q0 := by
  sorry

end