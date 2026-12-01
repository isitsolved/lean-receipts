module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f373145e72ee; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Beyersdorff2013SemSpaceWHardness.ClauseSet
--   OpenMath.Beyersdorff2013SemSpaceWHardness.extSs
--   OpenMath.Beyersdorff2013SemSpaceWHardness.extRs
--   OpenMath.Beyersdorff2013SemSpaceWHardness.IsSat
--   OpenMath.Beyersdorff2013SemSpaceWHardness.p4G
--   OpenMath.Beyersdorff2013SemSpaceWHardness.p4H
--   OpenMath.Beyersdorff2013SemSpaceWHardness.IsPrimeImplicate
--   OpenMath.Beyersdorff2013SemSpaceWHardness.ResStep
--   OpenMath.Beyersdorff2013SemSpaceWHardness.StrictResStep
--   OpenMath.Beyersdorff2013SemSpaceWHardness.p4C4

theorem OpenMath.Beyersdorff2013SemSpaceWHardness.theorem3_ext_ss3_iff_rs3 :
    ∀ {V : Type u_1} [inst : DecidableEq V]
      (F : OpenMath.Beyersdorff2013SemSpaceWHardness.ClauseSet V),
      OpenMath.Beyersdorff2013SemSpaceWHardness.extSs F = 3 ↔ OpenMath.Beyersdorff2013SemSpaceWHardness.extRs F = 3 := by
  sorry

theorem OpenMath.Beyersdorff2013SemSpaceWHardness.prop4_k4_local_obstruction :
    OpenMath.Beyersdorff2013SemSpaceWHardness.IsSat
        OpenMath.Beyersdorff2013SemSpaceWHardness.p4G ∧
      (∀ D ∈ OpenMath.Beyersdorff2013SemSpaceWHardness.p4H,
          OpenMath.Beyersdorff2013SemSpaceWHardness.IsPrimeImplicate OpenMath.Beyersdorff2013SemSpaceWHardness.p4G D) ∧
        (∀ (seq : List (OpenMath.Beyersdorff2013SemSpaceWHardness.ClauseSet (Fin 6))),
            seq.head? = some OpenMath.Beyersdorff2013SemSpaceWHardness.p4G →
              (∀ M ∈ seq, Finset.card M ≤ 4) →
                List.IsChain (OpenMath.Beyersdorff2013SemSpaceWHardness.ResStep ∅) seq →
                  ∀ (Mend : OpenMath.Beyersdorff2013SemSpaceWHardness.ClauseSet (Fin 6)),
                    seq.getLast? = some Mend → ¬OpenMath.Beyersdorff2013SemSpaceWHardness.p4H ⊆ Mend) ∧
          ∃ seq,
            seq.head? = some OpenMath.Beyersdorff2013SemSpaceWHardness.p4G ∧
              seq.getLast? = some OpenMath.Beyersdorff2013SemSpaceWHardness.p4H ∧
                (∀ M ∈ seq, Finset.card M ≤ 4) ∧
                  List.IsChain
                    (OpenMath.Beyersdorff2013SemSpaceWHardness.StrictResStep
                      {OpenMath.Beyersdorff2013SemSpaceWHardness.p4C4})
                    seq := by
  sorry

end