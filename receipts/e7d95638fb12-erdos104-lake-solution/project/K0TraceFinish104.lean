import K0TracePairs104
import K0TraceEnd104

/-! Draft endpoint: a uniform positive gap on the selected actual stages
is impossible. No external LocalStep premise remains. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

theorem local_step (U : Ultrafilter ℕ) (n : ℕ → Trace a) : LocalStep U n :=
  fun free z tr _ live => one_window z free tr live

theorem no_sequence {n : ℕ → Trace a} (hc : 0 < c) (r : Reached n) : False :=
  excludes hc r (fun U => local_step U n)

theorem no_supply (sl : RealSlice ℂ) :
    ¬ (∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ τ : ℕ → ℕ, (∀ i, 0 < τ i) ∧
        ∃ c : ℝ, 0 < c ∧ ∃ (a : Schedule sl γ c τ) (n : ℕ → Trace a), Reached n) := by
  rintro ⟨_,_,_,_,_,_,hc,_,_,r⟩
  exact no_sequence hc r

end
end Erdos104C4.Bridge.Dial.Final

