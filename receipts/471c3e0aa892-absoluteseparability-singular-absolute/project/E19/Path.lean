import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
A continuous cyclic shift of three quantities forces two largest values to
agree somewhere along the path. Relabel so that f is maximal at the start.
-/
namespace E19.Balanced

theorem tie {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (h₀ : max (g 0) (h 0) ≤ f 0)
    (h₁ : f 1 ≤ max (g 1) (h 1)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, (f u = g u ∧ h u ≤ f u) ∨ (f u = h u ∧ g u ≤ f u) := by
  have hc := (hf.sub (hg.max hh)).continuousOn (s := Set.Icc (0 : ℝ) 1)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ Set.Icc (f 1 - max (g 1) (h 1)) (f 0 - max (g 0) (h 0)) from
      ⟨sub_nonpos.mpr h₁, sub_nonneg.mpr h₀⟩)
  have heq : f u = max (g u) (h u) := sub_eq_zero.mp he
  refine ⟨u, hu, ?_⟩
  rcases le_total (g u) (h u) with hgh | hhg
  · rw [max_eq_right hgh] at heq
    exact Or.inr ⟨heq, heq.symm ▸ hgh⟩
  · rw [max_eq_left hhg] at heq
    exact Or.inl ⟨heq, heq.symm ▸ hhg⟩

end E19.Balanced
