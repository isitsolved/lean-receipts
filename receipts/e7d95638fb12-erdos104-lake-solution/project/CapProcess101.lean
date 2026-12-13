import CapOccurrence101
import CapWindowCount101

namespace CapProcess101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapTrunc101 CapCanvas101 CapSupply101 CapWide101 CapRank101 CapOrder101
variable {V I : Type}

theorem from_series (F : Series V I ℝ) (tests : ℕ → Tests I) :
    ∃ μ, Process F.B tests F.K μ := by
  have hg : Tendsto F.S atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun j => (Nat.le_succ j).trans (F.grows j)) tendsto_id
  obtain ⟨N,hN⟩ := CapWindowCount101.lower F
  exact process (N:=N) (fun j => (F.finite j).pos) hg F.B tests
    (CapWindowCount101.upper F) hN

theorem from_large (hn : PositiveRoots ℝ) (ha : Accumulates ℝ) (hc : Complete ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length) :
    ∃ F : Series V I ℝ, ∀ tests : ℕ → Tests I, ∃ μ, Process F.B tests F.K μ := by
  obtain ⟨F⟩ := series hn ha hc hδ hδ' large
  exact ⟨F,from_series F⟩

end
end CapProcess101

#print axioms CapProcess101.from_series
#print axioms CapProcess101.from_large
