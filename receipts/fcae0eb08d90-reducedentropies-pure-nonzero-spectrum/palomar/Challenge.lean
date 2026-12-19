module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fcae0eb08d90; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem ReducedEntropies.pure_nonzero_spectrum :
    ∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : DecidableEq A]
      [inst_2 : Fintype B] [inst_3 : DecidableEq B] (ψ : A × B → ℂ),
      Theory.Entanglement.nonzeroSpectrum (Theory.Composite.ptraceB (Theory.Universal.ketbra ψ ψ)) =
        Theory.Entanglement.nonzeroSpectrum (Theory.Composite.ptraceA (Theory.Universal.ketbra ψ ψ)) := by
  sorry

theorem ReducedEntropies.pure_reduced_entropy :
    ∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : DecidableEq A]
      [inst_2 : Fintype B] [inst_3 : DecidableEq B] (k : ℝ) (ψ : A × B → ℂ),
      Theory.Shannon.vonNeumann k (Theory.Composite.ptraceB (Theory.Universal.ketbra ψ ψ)) =
        Theory.Shannon.vonNeumann k (Theory.Composite.ptraceA (Theory.Universal.ketbra ψ ψ)) := by
  sorry

theorem ReducedEntropies.triangle_gap :
    ∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} [inst : Fintype A]
      [inst_1 : DecidableEq A] [inst_2 : Fintype B] [inst_3 : DecidableEq B] [inst_4 : Fintype C] [inst_5 : DecidableEq C]
      (ψ : (A × B) × C → ℂ) {ρ : Matrix (A × B) (A × B) ℂ} (k : ℝ),
      Theory.Composite.ptraceB (Theory.Universal.ketbra ψ ψ) = ρ →
        Theory.Shannon.vonNeumann k ρ -
            |Theory.Shannon.vonNeumann k (Theory.Composite.ptraceB ρ) -
                Theory.Shannon.vonNeumann k (Theory.Composite.ptraceA ρ)| =
          min (Theory.ConditionalInformation.mutualInformation k (Theory.Entanglement.withEnvironment ψ))
            (Theory.ConditionalInformation.mutualInformation k
              (Theory.Entanglement.withEnvironment (Theory.Entanglement.swapInput ψ))) := by
  sorry

theorem ReducedEntropies.araki_lieb :
    ∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : DecidableEq A]
      [inst_2 : Fintype B] [inst_3 : DecidableEq B] {ρ : Matrix (A × B) (A × B) ℂ} (k : ℝ),
      0 < k →
        ρ.PosSemidef →
          ρ.trace = 1 →
            |Theory.Shannon.vonNeumann k (Theory.Composite.ptraceB ρ) -
                  Theory.Shannon.vonNeumann k (Theory.Composite.ptraceA ρ)| ≤
              Theory.Shannon.vonNeumann k ρ := by
  sorry

end