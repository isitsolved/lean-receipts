import CapProcess101
import CapRef101
import CapSignal101

namespace CapFootLimit101
open MeasureTheory Filter CapBits101 CapSquare101 CapRef101 CapCanvas101
  CapTrunc101 CapOccurrence101 CapFoot101 CapSignal101 CapWide101
noncomputable section
variable {V I:Type} {F:Series V I ℝ} {tests:ℕ→Tests I} {μ:ProbabilityMeasure Code} {ν:Code}

theorem stops (hf : FiniteAtAll ν) : Stops ν := by
  intro z
  obtain ⟨n,hn⟩ := hf 0 (by decide) z
  exact ⟨n,fun hh => (Nat.lt_irrefl n) ((hn n).mp hh)⟩

theorem fits {seq:ℕ→Code} (hw:Witnessed seq ν) : Fits seq ν := by
  classical
  intro l
  obtain ⟨n,_,s,hs⟩ := hw.base l.toFinset 0
  exact ⟨n,s,fun q hq => hs q (List.mem_toFinset.mpr hq)⟩

theorem witnessed (ha:Accumulates ℝ) {d:ℕ} (hd:Rate F.η d) (hf:FiniteAtAll ν)
    (hw:Witnessed (fun n => encode (F.B n) (tests n)) ν) : Beam d ν := by
  apply transfer (stops hf) (fits hw)
  intro n s
  exact ⟨legal _ _ _, finite_beam ha F.pos hd (F.finite n).valid (F.realized n) _ _⟩

theorem beam_ae (ha:Accumulates ℝ) (F:Series V I ℝ) :
    ∃ d:ℕ,1024≤d ∧ ∀ {tests:ℕ→Tests I} {μ:ProbabilityMeasure Code},
      Process F.B tests F.K μ → ∀ᵐ ν ∂(μ:Measure Code), Beam d ν := by
  obtain ⟨d,hd⟩ := CapFoot101.choose_rate ha F.pos
  refine ⟨d,hd.1,?_⟩
  intro ts ξ hξ
  filter_upwards [hξ.2.1] with ω hω
  exact witnessed ha hd hω.2.2 hω.1

end
end CapFootLimit101

