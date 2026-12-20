import B26.Eight

/-!
For a three-particle cut we can restrict the comparison to two families.
The hypotheses below make no assumption about any cut of size seven or more
except when its complement is itself a cut of size three or five.
-/
namespace B26.Color
open B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y : State ι} {D : ℝ}

/-- All triples containing the given degree, in a single orientation. -/
def CutControl (ι : Type) [LinearOrder ι] [Fintype ι] (D : ℝ) (k : ℕ) : Prop :=
  ∀ i j, Fintype.card ι = k+i+j → Scaled ι D k i j

/-- The only two cut sizes needed in the three-form argument. -/
structure ThreeTest (p q r : ℕ) (x y : State ι) (D : ℝ) : Prop extends Maximizes p q x y where
  dim : Fintype.card ι = p+q+r
  large : 1 < D
  three : CutControl ι D 3
  five : CutControl ι D 5
  sharp : Fock.sq (wedge x y) = D * factor p q r

theorem Worst.threeTest (h : Worst p q r x y D) : ThreeTest p q r x y D :=
  ⟨h.toMaximizes,h.dim,h.large,h.controls 3,h.controls 5,h.sharp⟩

namespace ThreeTest
lemma positive (h : ThreeTest p q r x y D) : 0 < Fock.sq (wedge x y) := by
  rw [h.sharp]
  exact mul_pos (zero_lt_one.trans h.large) (factor_pos ..)

lemma flip (h : ThreeTest p q r x y D) : ThreeTest q p r y x D where
  toMaximizes := h.toMaximizes.swap
  dim := by have := h.dim; omega
  large := h.large
  three := h.three
  five := h.five
  sharp := by rw [h.toMaximizes.swapped_sq,h.sharp,factor,factor,yang_swap]

lemma rotate (h : ThreeTest p q r x y D) : ThreeTest q r p y (third x y) D where
  toMaximizes := h.toMaximizes.rotate h.dim h.positive
  dim := by have := h.dim; omega
  large := h.large
  three := h.three
  five := h.five
  sharp := by rw [h.toMaximizes.third_sq h.dim,h.sharp,factor,factor,yang_cycle]

lemma orthogonal (h : ThreeTest p q r x y D) (hp : p%2=1) : rightCut x y = 0 :=
  h.toMaximizes.orthogonal h.positive hp

lemma shift (h : ThreeTest 3 p r y x D) (hp : 2 ≤ p) :
    Scaled ι D (p-2) r 5 := by
  have hd := h.dim
  exact (h.five r (p-2) (by omega)).swap.cycle (by omega)
    (zero_le_one.trans h.large.le)

lemma two_cut (h : ThreeTest 3 p r y x D) {v : State ι}
    (hv : Degree 2 v) (hp : 2 ≤ p) :
    factor p 3 r * Fock.sq (rightCut v x) ≤
      factor (p-2) r 5 * Fock.sq (wedge y v) := by
  have hD := zero_lt_one.trans h.large
  have g := h.toMaximizes.local_cut h.dim h.positive hv hp
    (mul_pos hD (factor_pos ..)).le (h.shift hp)
  rw [h.sharp,show factor 3 p r = factor p 3 r from yang_swap ..] at g
  rwa [mul_assoc,mul_assoc, mul_le_mul_iff_right₀ hD] at g

theorem small {b c : ℕ} (h : ThreeTest 3 (2*b+1) (2*c) y x D)
    (hb : 1 ≤ b) (hle : b ≤ 3*c+2) : False := by
  have hd := h.dim
  have g := h.toMaximizes.three_local hd hb hle h.positive
    (zero_lt_one.trans h.large) h.sharp (h.shift (by omega)) (h.three _ _ (by omega))
  rw [h.sharp] at g
  exact (not_lt_of_ge g) (lt_mul_of_one_lt_left (factor_pos ..) h.large)
end ThreeTest
end
end B26.Color
