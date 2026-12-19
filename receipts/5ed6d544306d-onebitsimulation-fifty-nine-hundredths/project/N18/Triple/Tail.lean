import N18.Triple.CapPoint
import N18.Triple.Corners
import N18.Extension.Tail

/-! # Integration of the two caps, including the cut of mass one -/
namespace N18.Triple
open Radial MeasureTheory
noncomputable section

theorem tail {p : ℝ} {v : R3} (hp : 1/2 < p) (hq : p < 1)
    (hc : 0.18 ≤ bias p) (hu : bias p ≤ 0.2)
    (hv : Box v) (ha : 0.998 ≤ mass v) (u : Direction) : Sufficient p u v := by
  let s := 1-bias p^2
  let e := 1-mass v
  let b : R3 := fun _ => 1-1.8*e
  have he : 0 ≤ e := sub_nonneg.mpr (mass_box hv).2
  have he' : e ≤ 0.002 := by unfold e; linarith only [ha]
  have hsq : 0.96 ≤ s := by unfold s; nlinarith
  have hs : 0 < s := by linarith
  have hB : budget v b = 1.8*e^2 := by
    rw [budget,dotProduct_comm,dot_const,mass_sub,mass_W]
    unfold e
    ring
  intro t
  refine ⟨v,b,le_rfl,?_⟩
  obtain ⟨w,hw⟩ := Extension.polygon_gap hp hq u
  obtain ⟨i₁,h₁⟩ := Extension.cap_integral w (k := 1.61*e) hs (by positivity) (by linarith)
  obtain ⟨i₂,h₂⟩ := Extension.cap_integral w (k := 0.9*e) hs (by positivity) (by linarith)
  have hi : ∫ x, price p u v b x ≤
      ∫ x, max (s*(|charge w x|-lengthMass x)+1.61*e*lengthMass x) 0 +
           max (s*(|charge w x|-lengthMass x)+0.9*e*lengthMass x) 0 := by
    apply integral_mono (price_int p u v b) (i₁.add i₂)
    intro x
    exact cap_point hc hu (abs_nonneg _) (abs_charge_le pole x) (hw x) (caps_at x) hv ha
  rw [integral_add i₁ i₂,h₁,h₂] at hi
  rw [average,hB,div_le_iff₀ (mul_pos (by norm_num) (total_pos pole))]
  apply hi.trans
  rw [← add_mul,← add_div,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (total_pos pole).le
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg e),sq_nonneg e]

#print axioms tail
end
end N18.Triple
