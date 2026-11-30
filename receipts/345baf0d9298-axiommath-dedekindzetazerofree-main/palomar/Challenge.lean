module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 345baf0d9298; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DedekindZetaZeroFree.RayClassCharacter

theorem DedekindZetaZeroFree.main :
    ∀ (K : Type) [inst : Field K] [inst_1 : NumberField K],
      ∃ f,
        DifferentiableOn ℂ f {1}ᶜ ∧
          (∀ (s : ℂ), 1 < s.re → f s = NumberField.dedekindZeta K s) ∧ ∀ (s : ℂ), 31 / 32 < s.re → s ≠ 1 → f s ≠ 0 := by
  sorry

theorem DedekindZetaZeroFree.heckeCorollary :
    ∀ (K : Type) [inst : Field K] [inst_1 : NumberField K]
      (m : Ideal (NumberField.RingOfIntegers K)),
      m ≠ ⊥ →
        ∀ (χ : DedekindZetaZeroFree.RayClassCharacter K m),
          ∃ f,
            DifferentiableOn ℂ f {1}ᶜ ∧
              (¬χ.IsPrincipal → Differentiable ℂ f) ∧
                (∀ (s : ℂ), 1 < s.re → HasSum (fun I => χ.toFun I * ↑(Ideal.absNorm I) ^ (-s)) (f s)) ∧
                  ∀ (s : ℂ), 31 / 32 < s.re → s ≠ 1 ∨ ¬χ.IsPrincipal → f s ≠ 0 := by
  sorry

end