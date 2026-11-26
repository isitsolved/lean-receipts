module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 82c4f865c974; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OAI.PartitionPilot.Forcing.TransitiveGround.exists_model_partitionPrinciple_without_choice :
    ∀
      (M : OAI.PartitionPilot.Forcing.TransitiveGround),
      OAI.PartitionPilot.Forcing.SetFormula.Realize M.sets OAI.PartitionPilot.Forcing.SetFormula.pairing Fin.elim0 →
        OAI.PartitionPilot.Forcing.SetFormula.Realize M.sets OAI.PartitionPilot.Forcing.SetFormula.union Fin.elim0 →
          OAI.PartitionPilot.Forcing.SetFormula.Realize M.sets OAI.PartitionPilot.Forcing.SetFormula.powerSet Fin.elim0 →
            OAI.PartitionPilot.Forcing.SetFormula.SeparationSchema M.sets →
              OAI.PartitionPilot.Forcing.SetFormula.CollectionSchema M.sets →
                OAI.PartitionPilot.Forcing.SetFormula.Realize M.sets OAI.PartitionPilot.Forcing.SetFormula.infinity
                    Fin.elim0 →
                  OAI.PartitionPilot.Forcing.SetFormula.Realize M.sets OAI.PartitionPilot.Forcing.SetFormula.choice
                      Fin.elim0 →
                    M.sets.Countable →
                      ∀ {K : ZFSet.{u_1}},
                        K ∈ M.sets →
                          OAI.PartitionPilot.Forcing.GroundStandardInaccessible M K →
                            ∃ N,
                              M.sets ⊆ N.sets ∧
                                OAI.PartitionPilot.Forcing.SetFormula.ZFRealization N.sets ∧
                                  OAI.PartitionPilot.Forcing.SetFormula.Realize N.sets
                                      OAI.PartitionPilot.Forcing.SetFormula.partitionPrinciple Fin.elim0 ∧
                                    ¬OAI.PartitionPilot.Forcing.SetFormula.Realize N.sets
                                        OAI.PartitionPilot.Forcing.SetFormula.choice Fin.elim0 := by
  sorry

end