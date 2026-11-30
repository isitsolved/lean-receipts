import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped BigOperators

namespace Huber

/-- Planar measurable pieces in left-to-right closed slabs can meet only
on vertical lines. Their union therefore has the sum of their areas. -/
theorem volume_iUnion_of_separated_fst {k : ℕ}
    (pieces : Fin k → Set (ℝ × ℝ)) (a b : Fin k → ℝ)
    (meas : ∀ i, MeasurableSet (pieces i))
    (bounds : ∀ i, ∀ p ∈ pieces i, a i ≤ p.1 ∧ p.1 ≤ b i)
    (separated : ∀ i j, i < j → b i ≤ a j) :
    volume (⋃ i, pieces i) = ∑ i, volume (pieces i) := by
  have ordered (i j : Fin k) (hij : i < j) : AEDisjoint volume (pieces i) (pieces j) := by
    have strip : pieces i ∩ pieces j ⊆ ({b i} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      intro p hp
      exact ⟨le_antisymm (bounds i p hp.1).2 ((separated i j hij).trans (bounds j p hp.2).1),
        Set.mem_univ _⟩
    apply measure_mono_null strip
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [measure_iUnion₀ _ (fun i => (meas i).nullMeasurableSet), tsum_fintype]
  intro i j h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ordered i j hlt
  · exact (ordered j i hgt).symm

#print axioms volume_iUnion_of_separated_fst
end Huber
