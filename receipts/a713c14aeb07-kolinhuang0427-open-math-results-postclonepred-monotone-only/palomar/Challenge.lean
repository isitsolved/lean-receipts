module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a713c14aeb07; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily
--   OpenMath.Bulatov2012MaxCoCloneGalois.postClonePred
--   OpenMath.Bulatov2012MaxCoCloneGalois.IsMonotoneBool
--   OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily.I2
--   OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily.M2
--   OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos
--   OpenMath.Bulatov2012MaxCoCloneGalois.IsMaxCoClone
--   OpenMath.Bulatov2012MaxCoCloneGalois.Inv
--   OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos.toPartial
--   OpenMath.Bulatov2012MaxCoCloneGalois.OpClone
--   OpenMath.Bulatov2012MaxCoCloneGalois.Preserves
--   OpenMath.Bulatov2012MaxCoCloneGalois.orRel
--   OpenMath.Bulatov2012MaxCoCloneGalois.nandRel
--   OpenMath.Bulatov2012MaxCoCloneGalois.neqRel
--   OpenMath.Bulatov2012MaxCoCloneGalois.F2

theorem OpenMath.Bulatov2012MaxCoCloneGalois.postClonePred_monotone_only_I2_M2 :
    ∀
      (Λ : OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily),
      (∀ f ∈ OpenMath.Bulatov2012MaxCoCloneGalois.postClonePred Λ,
          OpenMath.Bulatov2012MaxCoCloneGalois.IsMonotoneBool f.eval) →
        Λ = OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily.I2 ∨
          Λ = OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily.M2 := by
  sorry

theorem OpenMath.Bulatov2012MaxCoCloneGalois.boolean_F2_intrinsic_of_post_lattice :
    ∀ (posOnly : Bool),
      (∀ (C : Set (OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos Bool)),
          OpenMath.Bulatov2012MaxCoCloneGalois.IsMaxCoClone posOnly
              (OpenMath.Bulatov2012MaxCoCloneGalois.Inv (OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos.toPartial '' C)) ↔
            ∃ Λ,
              {g | OpenMath.Bulatov2012MaxCoCloneGalois.OpClone C g} =
                OpenMath.Bulatov2012MaxCoCloneGalois.postClonePred Λ) →
        (∀ (f : OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos Bool),
            ¬OpenMath.Bulatov2012MaxCoCloneGalois.IsMonotoneBool f.eval →
              (∃ Λ,
                  {g | OpenMath.Bulatov2012MaxCoCloneGalois.OpClone {f} g} =
                    OpenMath.Bulatov2012MaxCoCloneGalois.postClonePred Λ) ∨
                (∀ (x : Fin f.arity → Bool), f.eval x = false) ∨
                  (∀ (x : Fin f.arity → Bool), f.eval x = true) ∨
                    ∃ i, (∀ (x : Fin f.arity → Bool), f.eval x = x i) ∨ ∀ (x : Fin f.arity → Bool), f.eval x = !x i) →
          (∀ (f : OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos Bool),
              OpenMath.Bulatov2012MaxCoCloneGalois.IsMonotoneBool f.eval →
                ({g | OpenMath.Bulatov2012MaxCoCloneGalois.OpClone {f} g} =
                    OpenMath.Bulatov2012MaxCoCloneGalois.postClonePred
                      OpenMath.Bulatov2012MaxCoCloneGalois.BoolMaxPostFamily.M2 ↔
                  (f.eval fun x => false) = false ∧
                    (f.eval fun x => true) = true ∧
                      ¬OpenMath.Bulatov2012MaxCoCloneGalois.Preserves f.toPartial
                            (OpenMath.Bulatov2012MaxCoCloneGalois.orRel 2 ⋯) ∧
                        ¬OpenMath.Bulatov2012MaxCoCloneGalois.Preserves f.toPartial
                              (OpenMath.Bulatov2012MaxCoCloneGalois.nandRel 2 ⋯) ∧
                          ¬OpenMath.Bulatov2012MaxCoCloneGalois.Preserves f.toPartial
                              OpenMath.Bulatov2012MaxCoCloneGalois.neqRel)) →
            ∀ (f : OpenMath.Bulatov2012MaxCoCloneGalois.TotalOpPos Bool),
              f ∈ OpenMath.Bulatov2012MaxCoCloneGalois.F2 posOnly ↔
                (∃ i, ∀ (x : Fin f.arity → Bool), f.eval x = x i) ∨
                  ¬OpenMath.Bulatov2012MaxCoCloneGalois.IsMonotoneBool f.eval ∨
                    OpenMath.Bulatov2012MaxCoCloneGalois.IsMonotoneBool f.eval ∧
                      (f.eval fun x => false) = false ∧
                        (f.eval fun x => true) = true ∧
                          ¬OpenMath.Bulatov2012MaxCoCloneGalois.Preserves f.toPartial
                                (OpenMath.Bulatov2012MaxCoCloneGalois.orRel 2 ⋯) ∧
                            ¬OpenMath.Bulatov2012MaxCoCloneGalois.Preserves f.toPartial
                                  (OpenMath.Bulatov2012MaxCoCloneGalois.nandRel 2 ⋯) ∧
                              ¬OpenMath.Bulatov2012MaxCoCloneGalois.Preserves f.toPartial
                                  OpenMath.Bulatov2012MaxCoCloneGalois.neqRel := by
  sorry

end