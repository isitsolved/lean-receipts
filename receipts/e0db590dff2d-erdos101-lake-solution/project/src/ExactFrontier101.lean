import Erdos101Original
import CapPlacedFrontier101

/-! The exact Erdős statement with the three outstanding frontier inputs. -/
open Filter Asymptotics

namespace Erdos101Adapter

theorem real_roots : CapRank101.PositiveRoots ℝ := by
  intro x hx
  exact ⟨Real.sqrt x,Real.sqrt_nonneg x,Real.mul_self_sqrt hx⟩

theorem real_accumulates : CapWide101.Accumulates ℝ := by
  intro a ha
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  have hc (k : ℕ) : CapWide101.cnt ℝ k = (k : ℝ) := by
    induction k with
    | zero => simpa only [Nat.cast_zero] using (CapWide101.cnt_zero (R:=ℝ))
    | succ k ih => rw [CapWide101.cnt_succ, ih, Nat.cast_succ]
  refine ⟨n,?_⟩
  rw [← CapWide101.mul_cnt, hc]
  rw [mul_comm]
  exact ((div_lt_iff₀ ha).mp hn).le

/-- Exact original conclusion with exactly the three remaining hypotheses.
This declaration does not use the upstream placeholder theorem. -/
theorem exact_frontier (curves : CapFieldSupply101.Curves) (affine : CapFieldSupply101.Affine)
    (sparse : CapAbsPlaces101.Sparse) :
    (fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  classical
  by_contra h
  obtain ⟨δ,hδ,hδ',large⟩ := of_not_littleO h
  exact CapPlacedFrontier101.from_large real_roots real_accumulates CapGermField101.complete_real
    hδ hδ' large curves affine sparse

#print axioms Erdos101Adapter.exact_frontier
end Erdos101Adapter
