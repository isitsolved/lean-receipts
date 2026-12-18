module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7ca132db817c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   URec.WRec
--   URec.Recurs
--   URec.Obstruction
--   URec.Detects
--   URec.Elim.Signs
--   URec.box
--   URec.level
--   URec.Annulus.visits
--   URec.Annulus.factors
--   URec.Annulus.thick
--   URec.pin
--   URec.Weighted
--   URec.Returned
--   URec.shift
--   URec.Space

theorem URec.hausdorff_criterion :
    ∀ (w : ℕ → ℂ),
      (∀ (X : Type) [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X] [inst_3 : Module ℂ X]
          [ContinuousSMul ℂ X] [T2Space X] (T : X →L[ℂ] X) (x : X), URec.WRec w (⇑T) x → URec.Recurs (⇑T) x) ↔
        ¬URec.Obstruction w := by
  sorry

theorem URec.Ratio.classification :
    ∀ (w : ℕ → ℂ) (c : ℂ),
      (∀ᶠ (n : ℕ) in Filter.atTop, w n ≠ 0) →
        Filter.Tendsto (fun n => w (n + 1) / w n) Filter.atTop (nhds c) →
          ((¬∀ (Y : Type) [inst : TopologicalSpace Y] [inst_1 : AddCommGroup Y] [IsTopologicalAddGroup Y]
                [inst_3 : Module ℂ Y] [ContinuousSMul ℂ Y] [T2Space Y] (T : Y →L[ℂ] Y) (x : Y),
                URec.WRec w (⇑T) x → URec.Recurs (⇑T) x) ↔
            c ≠ 0 ∧ ‖c‖ ≠ 1 ∧ Filter.Tendsto (fun n => ‖w n‖ / ‖c‖ ^ n) Filter.atTop (nhds 1)) := by
  sorry

theorem URec.hausdorff_detector :
    ∀ {X : Type} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X]
      [inst_3 : Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (x : X), x ≠ 0 → URec.Detects x := by
  sorry

theorem URec.Elim.endpoints :
    ∀ {ι : Type} [Finite ι] (a b : ι → ℝ),
      (∃ t, ∀ (i : ι), a i * t + b i ≤ 0) ↔
        (∀ (i : ι), a i = 0 → b i ≤ 0) ∧ ∀ (i j : ι), a i < 0 → 0 < a j → a j * b i ≤ a i * b j := by
  sorry

theorem URec.Elim.level_signs :
    ∀ (p : ℕ) (B g h : ℕ → ℕ) (N : ℕ),
      URec.Elim.Signs fun w => ∃ z ∈ URec.box B, URec.level w p g h N z := by
  sorry

theorem URec.Elim.removal_signs :
    ∃ test,
      (∀ (p : ℕ) (B g h : ℕ → ℕ) (N : ℕ), URec.Elim.Signs (test p B g h N)) ∧
        ∀ (w : ℕ → ℂ),
          (∀ (X : Type) [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X]
              [inst_3 : Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (T : X →L[ℂ] X) (x : X),
              URec.WRec w (⇑T) x → URec.Recurs (⇑T) x) ↔
            ¬∃ p B g h, ∀ (N : ℕ), test p B g h N w := by
  sorry

theorem URec.Annulus.group :
    ∀ {X : Type} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X]
      [inst_3 : Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (T : X →L[ℂ] X) (x : X),
      x ≠ 0 →
        ∀ {K : Set ℂ},
          IsCompact K →
            0 ∉ K →
              URec.Annulus.visits K T x →
                IsCompact (URec.Annulus.factors T x) ∧
                  1 ∈ URec.Annulus.factors T x ∧
                    (∀ s ∈ URec.Annulus.factors T x, ‖s‖ = 1 ∧ s⁻¹ ∈ URec.Annulus.factors T x) ∧
                      ∀ s ∈ URec.Annulus.factors T x, ∀ t ∈ URec.Annulus.factors T x, s * t ∈ URec.Annulus.factors T x := by
  sorry

theorem URec.Annulus.remove :
    ∀ {X : Type} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X]
      [inst_3 : Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (T : X →L[ℂ] X) (x : X),
      x ≠ 0 → ∀ {K : Set ℂ}, IsCompact K → 0 ∉ K → URec.Annulus.visits K T x → URec.Recurs (⇑T) x := by
  sorry

theorem URec.Annulus.thick_removal :
    ∀ {X : Type} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X]
      [IsTopologicalAddGroup X] [inst_3 : Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (w : ℕ → ℂ) (a b : ℝ),
      0 < a →
        a ≤ b →
          URec.Annulus.thick {n | w n = 0 ∨ a ≤ ‖w n‖ ∧ ‖w n‖ ≤ b} →
            ∀ (T : X →L[ℂ] X) (x : X), URec.WRec w (⇑T) x → URec.Recurs (⇑T) x := by
  sorry

theorem URec.Ratio.transfer :
    ∀ {X : Type} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X]
      [inst_3 : Module ℂ X] [inst_4 : ContinuousSMul ℂ X] [T2Space X] (w : ℕ → ℂ) (c : ℂ),
      (∀ᶠ (n : ℕ) in Filter.atTop, w n ≠ 0) →
        Filter.Tendsto (fun n => w (n + 1) / w n) Filter.atTop (nhds c) →
          ∀ (T : X →L[ℂ] X) (x : X), URec.WRec w (⇑T) x → URec.Recurs (⇑(c • T)) x := by
  sorry

theorem URec.Ratio.necessary :
    ∀ {X : Type} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X] [IsTopologicalAddGroup X]
      [inst_3 : Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (w : ℕ → ℂ) (c : ℂ),
      (∀ᶠ (n : ℕ) in Filter.atTop, w n ≠ 0) →
        Filter.Tendsto (fun n => w (n + 1) / w n) Filter.atTop (nhds c) →
          ∀ (T : X →L[ℂ] X) (x : X),
            x ≠ 0 → URec.WRec w (⇑T) x → c ≠ 0 ∧ Filter.Tendsto (fun n => ‖w n‖ / ‖c‖ ^ n) Filter.atTop (nhds 1) := by
  sorry

theorem URec.Ratio.witness :
    ∀ (w : ℕ → ℂ) (c : ℂ),
      (∀ᶠ (n : ℕ) in Filter.atTop, w n ≠ 0) →
        Filter.Tendsto (fun n => w (n + 1) / w n) Filter.atTop (nhds c) →
          c ≠ 0 →
            Filter.Tendsto (fun n => ‖w n‖ / ‖c‖ ^ n) Filter.atTop (nhds 1) →
              ∃ T, URec.WRec w (⇑T) 1 ∧ (‖c‖ ≠ 1 → ¬URec.Recurs (⇑T) 1) := by
  sorry

theorem URec.profile_iff :
    ∀ (w : ℕ → ℂ), URec.Obstruction w ↔ ∃ z, z 0 = URec.pin ∧ URec.Weighted w z ∧ ¬URec.Returned z := by
  sorry

theorem URec.shift_witness :
    ∀ (w : ℕ → ℂ),
      URec.Obstruction w →
        Continuous URec.shift ∧
          (∀ (x y : URec.Space), URec.shift (x + y) = URec.shift x + URec.shift y) ∧
            (∀ (c : ℂ) (x : URec.Space), URec.shift (c • x) = c • URec.shift x) ∧
              ∃ x, URec.WRec w URec.shift x ∧ ¬URec.Recurs URec.shift x := by
  sorry

theorem URec.normed_removal :
    ∀ {X : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] (w : ℕ → ℂ),
      ¬URec.Obstruction w → ∀ (T : X →L[ℂ] X) (x : X), URec.WRec w (⇑T) x → URec.Recurs (⇑T) x := by
  sorry

theorem URec.shift_criterion :
    ∀ (w : ℕ → ℂ),
      (∀ (x : URec.Space), URec.WRec w URec.shift x → URec.Recurs URec.shift x) ↔ ¬URec.Obstruction w := by
  sorry

end