import E19.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Unequal leading eigenvalues for two qutrits

s,t are the nonzero eigenvalues of X. After isolating the first
row, p is the mass on that row and r,w are the eigenvalues of the
remaining compression. b,d are the other row masses of the vector
contributing the first row. The assumptions on traces are matrix
identities, which are derived in Unequal.md.
-/
namespace E19.Unequal

theorem compression {s t p b d r w : ℝ} (h₁ : p+r+w = s+t)
    (h₂ : p^2 + 2*p*(b+d) + r^2 + w^2 = s^2+t^2) :
    r^2 + 4*p*(b+d) ≤ s^2+t^2+(s-t)^2/2 := by
  have hsq : (p+r+w)^2 = (s+t)^2 := by rw [h₁]
  linarith only [h₂, hsq, sq_nonneg (p-w), sq_nonneg (r-p-w)]

theorem allocate {p b d r c : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hc : 0 < c)
    (h : r^2 + 4*p*(b+d) ≤ 4*c^2) :
    0 ≤ c-p*b/c ∧ 0 ≤ c-p*d/c ∧ (r/2)^2 ≤ (c-p*b/c)*(c-p*d/c) := by
  have h₁ : 0 ≤ p*b/c := by positivity
  have h₂ : 0 ≤ p*d/c := by positivity
  have he : c*(p*b/c + p*d/c) = p*(b+d) := by
    rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
    ring
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hc).mpr ?_), sub_nonneg.mpr ((div_le_iff₀ hc).mpr ?_), ?_⟩
  · nlinarith only [h, sq_nonneg r, mul_nonneg hp hd]
  · nlinarith only [h, sq_nonneg r, mul_nonneg hp hb]
  · nlinarith only [he, h, mul_nonneg h₁ h₂]

theorem curve {s t p b d r w c : ℝ}
    (h₁ : p+r+w = s+t)
    (h₂ : p^2 + 2*p*(b+d) + r^2 + w^2 = s^2+t^2)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 < c)
    (h : s^2+t^2+(s-t)^2/2 ≤ 4*c^2) :
    0 ≤ c-p*b/c ∧ 0 ≤ c-p*d/c ∧ (r/2)^2 ≤ (c-p*b/c)*(c-p*d/c) :=
  allocate hp hb hd hc ((compression h₁ h₂).trans h)

theorem tangent (s t : ℝ) :
    s^2+t^2+(s-t)^2/2 - (s+t/3)^2 = (3*s-5*t)^2/18 := by ring

theorem split {s t : ℝ} (h : 5*t ≤ 3*s) :
    0 ≤ s-5*t/3 ∧ (5*t/3)^2+t^2+(5*t/3-t)^2/2 = 4*t^2 ∧
    (s-5*t/3)/2 + t = (s+t/3)/2 := by
  refine ⟨by linarith, ?_, ?_⟩ <;> ring

end E19.Unequal
