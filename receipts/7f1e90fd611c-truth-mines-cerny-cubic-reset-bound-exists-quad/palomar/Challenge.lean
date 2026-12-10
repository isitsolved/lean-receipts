module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7f1e90fd611c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CernyCubicResetBound.Automaton
--   CernyCubicResetBound.sourceExtendedCernyFour

theorem CernyCubicResetBound.exists_quad_resetThreshold_le_sub_121_ten_pow_fifteen :
    ∃ quadConst,
      ∀ {Q : Type u_1} {α : Type u_2} [inst : Fintype Q] [inst_1 : DecidableEq Q] [Nonempty Q]
        (A : CernyCubicResetBound.Automaton Q α),
        A.IsSynchronizing →
          ↑A.resetThreshold ≤ (7 / 48 - 121 / 10 ^ 15) * ↑(Fintype.card Q) ^ 3 + ↑quadConst * ↑(Fintype.card Q) ^ 2 := by
  sorry

theorem CernyCubicResetBound.exists_threshold_resetThreshold_le_sub_ten_pow_thirteen :
    ∃ thresholdStates,
      ∀ {Q : Type u_1} {α : Type u_2} [inst : Fintype Q] [inst_1 : DecidableEq Q] [Nonempty Q]
        (A : CernyCubicResetBound.Automaton Q α),
        A.IsSynchronizing →
          thresholdStates ≤ Fintype.card Q → ↑A.resetThreshold ≤ (7 / 48 - 1 / 10 ^ 13) * ↑(Fintype.card Q) ^ 3 := by
  sorry

theorem CernyCubicResetBound.Automaton.stronglyConnected_resetThreshold_le_fortyOne_twoFifty :
    ∀ {Q : Type u_1} {α : Type u_2}
      [inst : Fintype Q] [inst_1 : DecidableEq Q] [Nonempty Q] (A : CernyCubicResetBound.Automaton Q α),
      A.IsStronglyConnected →
        A.IsSynchronizing → ↑A.resetThreshold ≤ 41 / 250 * ↑(Fintype.card Q) ^ 3 + 41 * ↑(Fintype.card Q) ^ 2 := by
  sorry

theorem CernyCubicResetBound.Automaton.resetThreshold_le_fortyOne_twoFifty :
    ∀ {Q : Type u_1} {α : Type u_2} [inst : Fintype Q]
      [inst_1 : DecidableEq Q] [Nonempty Q] (A : CernyCubicResetBound.Automaton Q α),
      A.IsSynchronizing → ↑A.resetThreshold ≤ 41 / 250 * ↑(Fintype.card Q) ^ 3 + 42 * ↑(Fintype.card Q) ^ 2 := by
  sorry

theorem CernyCubicResetBound.Automaton.corankGap_le_minCorankLength_add_sub_sourceDefect :
    ∀ {Q : Type u_1} {α : Type u_2}
      [inst : Fintype Q] [inst_1 : DecidableEq Q] [Nonempty Q] (A : CernyCubicResetBound.Automaton Q α),
      A.IsSynchronizing →
        ∀ {r : ℕ}, 1 ≤ r → r + 1 < Fintype.card Q → A.corankGap r ≤ A.minCorankLength r + (r - A.sourceDefect) + 1 := by
  sorry

theorem CernyCubicResetBound.exists_automaton_strict_sourceDefect_improvement :
    ∀ (d : ℕ),
      1 ≤ d →
        have A := CernyCubicResetBound.sourceExtendedCernyFour d;
        have r := d + 1;
        A.IsSynchronizing ∧
          1 ≤ r ∧
            r + 1 < Fintype.card (Fin (d + 4)) ∧
              A.sourceDefect = d ∧
                A.minCorankLength r = 1 ∧
                  A.corankGap r = 3 ∧
                    A.corankGap r = A.minCorankLength r + (r - A.sourceDefect) + 1 ∧
                      A.minCorankLength r + (r - A.sourceDefect) + 1 + d = A.minCorankLength r + r + 1 ∧
                        A.minCorankLength r + (r - A.sourceDefect) + 1 < A.minCorankLength r + r + 1 := by
  sorry

theorem CernyCubicResetBound.Automaton.corankGap_le_minCorankLength_add_nonSingletonDefect :
    ∀ {Q : Type u_1} {α : Type u_2}
      [inst : Fintype Q] [inst_1 : DecidableEq Q] [Nonempty Q] (A : CernyCubicResetBound.Automaton Q α),
      A.IsSynchronizing →
        ∀ {r tau : ℕ},
          1 ≤ r →
            r + 1 < Fintype.card Q →
              tau + 1 < Fintype.card Q →
                ∀ (targetWord : List α),
                  targetWord.length = A.minCorankLength r →
                    (A.image Finset.univ targetWord).card + r ≤ Fintype.card Q →
                      2 ≤ (A.singletonFibers targetWord).card →
                        Fintype.card Q - (A.singletonFibers targetWord).card < A.corankGap tau →
                          A.corankGap r ≤ A.minCorankLength tau + (Fintype.card Q - (A.singletonFibers targetWord).card) := by
  sorry

end