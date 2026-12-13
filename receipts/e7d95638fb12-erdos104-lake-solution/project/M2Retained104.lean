import M2Link104
import PacketChord104

/-! Source-checked adapter; not yet elaborated with the recovered Mathlib chain. -/
namespace Erdos104.M2
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open scoped Classical

theorem retained_chord_price : RetainedBound := by
  classical
  intro d D hD
  have sl : T4.QE.Grid.Split slice := ⟨closed,nonreal⟩
  obtain ⟨s,M,hs,price⟩ := T4.QE.Packets.chordPrice sl large d
  refine ⟨(D*M)^s,?_⟩
  intro n hn P cp H J tb G e inc rel
  let H' : (↥P) → (↥P) → (↥P) → Prop := fun x y z => (x,y,z) ∈ e
  have sub : ∀ x y z, H' x y z → H x y z := by
    intro x y z h
    exact (Finset.mem_filter.mp (inc h)).2
  have tab : T4.QE.Table (T4.QE.thinR J sub) slice n := tb.sub sub
  have same : ∀ x y z, H' x y z →
      T4.QE.ChordLink.rel G ((T4.QE.thinR J sub).p x)
        ((T4.QE.thinR J sub).q y) ((T4.QE.thinR J sub).r z) :=
    fun x y z h => rel (x,y,z) h
  obtain ⟨L,cardL,small⟩ := price G tab same
  have len := cardL.list e.toList (Finset.nodup_toList e)
    (fun t ht => show t ∈ e from Finset.mem_toList.mp ht)
  have leL : e.card ≤ L := by simpa only [Finset.length_toList] using len
  exact (Nat.mul_le_mul_left D leL).trans
    (Erdos104M0.ChordBudgetArithmetic.power hs tb.pos hn small)

theorem geometric_single_bound : SingleBound :=
  single_of_retained retained_chord_price

end Erdos104.M2
