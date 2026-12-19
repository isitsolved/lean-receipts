module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ad6f74698575; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem EntropyInequality.strong_subadditivity :
    ∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} [inst : Fintype A]
      [inst_1 : DecidableEq A] [inst_2 : Fintype B] [inst_3 : DecidableEq B] [inst_4 : Fintype C] [inst_5 : DecidableEq C]
      (k : ℝ),
      0 ≤ k →
        ∀ {ρ : Matrix (A × B × C) (A × B × C) ℂ},
          ρ.PosSemidef →
            Theory.Shannon.vonNeumann k ρ +
                Theory.Shannon.vonNeumann k (Theory.Composite.ptraceB (Theory.Composite.ptraceA ρ)) ≤
              Theory.Shannon.vonNeumann k (Theory.StrongSubadditivity.discardC ρ) +
                Theory.Shannon.vonNeumann k (Theory.Composite.ptraceA ρ) := by
  sorry

theorem EntropyInequality.conditional_entropy_variational :
    ∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A]
      [inst_1 : DecidableEq A] [inst_2 : Fintype B] [inst_3 : DecidableEq B] (k : ℝ) {ρ : Matrix (A × B) (A × B) ℂ},
      ρ.PosSemidef →
        ∃ f,
          IntervalIntegrable f MeasureTheory.volume 0 1 ∧
            Theory.Shannon.vonNeumann k (Theory.Composite.ptraceA ρ) - Theory.Shannon.vonNeumann k ρ =
                k * ∫ (t : ℝ) in 0..1, f t ∧
              ∀ t ∈ Set.Ioo 0 1,
                IsGreatest
                  (Set.range
                    (Theory.StrongSubadditivity.quadraticTest ρ
                      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (Theory.Composite.ptraceA ρ)) t))
                  (t * f t) := by
  sorry

end