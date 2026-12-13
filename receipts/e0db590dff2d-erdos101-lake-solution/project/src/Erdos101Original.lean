import Erdos101Density
import Erdos101Raw

/-! Faithful input bridge from the exact Erdős #101 statement to the verified finite configuration. -/

namespace Erdos101Adapter

open EuclideanGeometry Filter Asymptotics CapSupply101 CapWide101

private theorem realCount (n : ℕ) : cnt ℝ n = (n : ℝ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using (cnt_zero (R:=ℝ))
  | succ n ih => rw [cnt_succ, ih, Nat.cast_succ]

theorem of_not_littleO
    (h : ¬ ((fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ m : ℕ, ∃ o : Original ℝ² (AffineSubspace ℝ ℝ²) ℝ,
        m ≤ o.s.length ∧
        δ * (cnt ℝ o.s.length * cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length) := by
  obtain ⟨δ,hδ,hδ',h⟩ := finiteWitnesses h
  refine ⟨δ,hδ,hδ',?_⟩
  intro m
  obtain ⟨n,S,hm,hs,hfin,hcap,hline⟩ := h m
  obtain ⟨o,hos,hol⟩ := originalOfSet S hfin hcap
  refine ⟨o, by rw [hos, hs]; exact hm, ?_⟩
  simpa only [realCount, hos, hs, hol, pow_two] using hline.le

end Erdos101Adapter

#print axioms Erdos101Adapter.finiteWitnesses
#print axioms Erdos101Adapter.originalOfSet
#print axioms Erdos101Adapter.of_not_littleO
