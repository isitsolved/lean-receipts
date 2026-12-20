import E19.Sharp
import Mathlib.Analysis.Real.Sqrt

/-!
Concrete constants and the scalar certificate in Unequal.md.
The final pair needs nonnegative diagonal weights and squared
off-diagonal norm at most their product.
-/

noncomputable section
namespace E19.Certificate

def K : ℝ := (2 * Real.sqrt 2 - 1) / 7
def slope : ℝ := 1 - Real.sqrt 2 / 2

private theorem sqrt_two : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

theorem constant : 0 < K ∧ 7*K^2 + 2*K = 1 := by
  unfold K
  constructor
  · nlinarith only [sqrt_two, Real.sqrt_nonneg 2]
  · linarith only [sqrt_two]

theorem improvement : K < 1/2 ∧ 0 < slope ∧ slope < 1/3 := by
  unfold K slope
  have h := sqrt_two
  have hn := Real.sqrt_nonneg 2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem tangent (s t : ℝ) :
    s^2+t^2+K*(s-t)^2-(s+slope*t)^2 =
      K*(s-(3*Real.sqrt 2/2)*t)^2 := by
  unfold K slope
  linear_combination (norm := ring) ((6*s*t)/7 + (1/14 - 9*Real.sqrt 2/14)*t^2) * sqrt_two

theorem split {s t : ℝ} (ht : 0 ≤ t) (h : 3*t ≤ Real.sqrt 2*s) :
    let a := 3*Real.sqrt 2/2*t
    t ≤ a ∧ a ≤ s ∧ a^2+t^2+K*(a-t)^2 = (a+slope*t)^2 ∧
    (s-a)/2 + (a+slope*t)/2 = (s+slope*t)/2 := by
  dsimp
  have hv : 1 ≤ 3*Real.sqrt 2/2 := by nlinarith [sqrt_two, Real.sqrt_nonneg 2]
  have he := tangent (3*Real.sqrt 2/2*t) t
  rw [sub_self] at he
  refine ⟨by nlinarith, ?_, by linarith only [he], by ring⟩
  have hu := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  rw [← mul_assoc (Real.sqrt 2) (Real.sqrt 2) s, ← sq, sqrt_two] at hu
  linarith only [hu]

theorem diagonal {s t p b d c : ℝ}
    (hs : p+b+d ≤ s) (hp : 0 ≤ p) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : 0 < c) (hc2 : 4*c^2 = s^2+t^2+K*(s-t)^2) :
    0 < c-p*b/c ∧ 0 < c-p*d/c := by
  have hs0 : 0 < s^2+t^2 := by
    by_contra! bad
    have h₁ : s = 0 := by nlinarith [sq_nonneg t]
    have h₂ : t = 0 := by nlinarith [sq_nonneg s]
    rw [h₁,h₂] at hc2
    nlinarith
  have hgap : s^2 < 4*c^2 := by
    by_contra! bad
    have ht : t = 0 := by nlinarith [mul_nonneg constant.1.le (sq_nonneg (s-t))]
    have hne : 0 < (s-t)^2 := by rw [ht] at hs0 ⊢; nlinarith
    nlinarith [mul_pos constant.1 hne, sq_nonneg t]
  have hsq : (p+b+d)^2 ≤ s^2 := by nlinarith
  constructor
  · apply sub_pos.mpr
    apply (div_lt_iff₀ hc).mpr
    nlinarith only [hsq, hgap, mul_nonneg hp hd, sq_nonneg (p-b-d)]
  · apply sub_pos.mpr
    apply (div_lt_iff₀ hc).mpr
    nlinarith only [hsq, hgap, mul_nonneg hp hb, sq_nonneg (p-b-d)]

theorem last_pair {s t p b d r w T c : ℝ}
    (h₁ : p+r+w = s+t)
    (h₂ : s^2+t^2 = p^2+2*p*(b+d)+r^2+w^2)
    (hdim : p+b+d ≤ s) (hp : 0 ≤ p) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 < c)
    (ht : t ≤ r) (hs : r ≤ s)
    (ho : 4*T^2 ≤ r^2) (hf : 4*T^2 ≤ r^2+w^2-(b-d)^2)
    (hc2 : 4*c^2 = s^2+t^2+K*(s-t)^2) :
    0 < c-p*b/c ∧ 0 < c-p*d/c ∧ T^2 ≤ (c-p*b/c)*(c-p*d/c) := by
  obtain ⟨h₃, h₄⟩ := diagonal hdim hp hb hd hc hc2
  exact ⟨h₃, h₄, Sharp.bound constant.1 constant.2.ge h₁ h₂ hb hd hc ht hs ho hf hc2⟩

end E19.Certificate
