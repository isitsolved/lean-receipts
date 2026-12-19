import N18.Restriction.Rays

/-!
# A probability bound using only three Alice settings and two Bob settings

If the two messages at the inner and outer settings differ, the message
used on the opposite side must coincide with one of them. The pole then
detects a mismatch. An equatorial component of the second test produces
a first-order change while the pole mismatches have second-order cost.
-/
namespace N18.Restriction
open Real MeasureTheory
noncomputable section

def look (k : ℕ) (V : ℝ) (hv : V^2 ≤ 1) : Direction where
  x := height V * (az k).x
  y := -height V * (az k).y
  z := -V
  unit := by
    simp only [mul_pow,neg_sq,height_sq hv]
    linear_combination (1-V^2)*az_xy k

variable {p t R V : ℝ}

theorem born_look (k : ℕ) (h : t^2 ≤ 1) (hv : V^2 ≤ 1) :
    born p (ray k t h) (look k V hv) false true =
      (1 - bias p*height t - bias p*V + height t*V - scale p*t*height V)/4 := by
  rw [born_formula]
  norm_num [sign,ray,look]
  linear_combination -scale p * t * height V * az_xy k

theorem born_pole (k : ℕ) (h : t^2 ≤ 1) (a : Bool) :
    born p (ray k t h) pole a (!a) =
      (1 - sign a * bias p)*(1-height t)/4 := by
  rw [born_formula]
  cases a <;> norm_num [sign,pole,ray] <;> ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Strategy Ω}

theorem union_five (s a b c d e : Set Ω) (h : s ⊆ a ∪ (b ∪ (c ∪ (d ∪ e)))) :
    μ.real s ≤ μ.real a + μ.real b + μ.real c + μ.real d + μ.real e := by
  linarith only [measureReal_mono (μ := μ) h, measureReal_union_le (μ := μ) a (b ∪ (c ∪ (d ∪ e))),
    measureReal_union_le (μ := μ) b (c ∪ (d ∪ e)),measureReal_union_le (μ := μ) c (d ∪ e),
    measureReal_union_le (μ := μ) d e]

theorem comparison (sim : Simulates p μ f) (h : Pair t R) (k : ℕ) (v : Direction) :
    born p (innerSetting h k) v false true ≤
    born p (outerSetting h k) v false true + μ.real (anomaly f h k) +
    born p (innerSetting h k) pole false true +
    born p (outerSetting h k) pole false true +
    born p (opposite h k) pole true false := by
  simp only [← sim.2.2.2]
  apply union_five
  intro ω hw
  let u := innerSetting h k
  let w := outerSetting h k
  let o := opposite h k
  change (f.alice ω u, f.bob ω (f.message ω u) v) = (false,true) at hw
  obtain ⟨ha,hb⟩ := Prod.mk.inj hw
  by_cases he : ω ∈ anomaly f h k
  · exact Or.inr (Or.inl he)
  have hw' : f.alice ω w = false :=
    Bool.eq_false_of_not_eq_true (fun e => he ⟨ha,Or.inl e⟩)
  have ho : f.alice ω o = true :=
    Bool.eq_true_of_not_eq_false (fun e => he ⟨ha,Or.inr e⟩)
  by_cases hm : f.message ω u = f.message ω w
  · left
    change (f.alice ω w, f.bob ω (f.message ω w) v) = _
    rw [hw',← hm,hb]
  right
  right
  by_cases hc : f.bob ω (f.message ω o) pole = false
  · exact Or.inr (Or.inr (Prod.ext ho hc))
  have hc' := Bool.eq_true_of_not_eq_false hc
  by_cases hm' : f.message ω w = f.message ω o
  · rw [← hm'] at hc'
    exact Or.inr (Or.inl (Prod.ext hw' hc'))
  · rw [← two_values _ _ _ hm hm'] at hc'
    exact Or.inl (Prod.ext ha hc')

/-- The excess required by the two observed correlations over the pole errors. -/
def cost (p t R V : ℝ) :=
  (scale p * (R-t) * height V + (V-bias p)*(height t-height R) -
    2*(1-height t) - (1+bias p)*(1-height R))/4

theorem anomaly_cost (sim : Simulates p μ f) (h : Pair t R)
    (k : ℕ) (hv : V^2 ≤ 1) :
    cost p t R V ≤ μ.real (anomaly f h k) := by
  have hh := comparison sim h k (look k V hv)
  unfold innerSetting outerSetting opposite at hh
  have i := born_pole (p := p) k h.near false
  have j := born_pole (p := p) k h.cap false
  have l := born_pole (p := p) k h.other true
  simp only [Bool.not_false,Bool.not_true,sign, Bool.false_eq_true,if_false,if_true] at i j l
  rw [born_look,born_look,i,j,l,show height (-t) = height t by simp [height]] at hh
  unfold cost
  linarith only [hh]

end
end N18.Restriction


