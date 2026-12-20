module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e1e2a45fe600; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem MagicIntegerTest.integer_criterion :
    UnsolvedTargets.magicStateThreshold ↔
      ∃ m U, UnsolvedTargets.Magic.clifford U ∧ ∃ D, D.agrees U ∧ A40.pass (A40.count D true) (A40.count D false) = true := by
  sorry

theorem MagicIntegerTest.appendix_exclusions :
    ¬A40.HermitianCode.Candidates.Realizable 9 A40.HermitianCode.Candidates.b1 ∧
      ¬A40.HermitianCode.Candidates.Realizable 11 A40.HermitianCode.Candidates.b2 ∧
        ¬A40.HermitianCode.Candidates.Realizable 14 A40.HermitianCode.Candidates.b3 ∧
          ¬A40.HermitianCode.Candidates.Realizable 17 A40.HermitianCode.Candidates.b4 ∧
            ¬A40.HermitianCode.Candidates.Realizable 17 A40.HermitianCode.Candidates.b5 ∧
              ¬A40.HermitianCode.Candidates.Realizable 12 A40.HermitianCode.Candidates.b6 ∧
                ¬A40.HermitianCode.Candidates.Realizable 12 A40.HermitianCode.Candidates.b7 ∧
                  ¬A40.HermitianCode.Candidates.Realizable 15 A40.HermitianCode.Candidates.b8 ∧
                    ¬A40.HermitianCode.Candidates.Realizable 15 A40.HermitianCode.Candidates.b9 ∧
                      ¬A40.HermitianCode.Candidates.Realizable 15 A40.HermitianCode.Candidates.b10 := by
  sorry

end