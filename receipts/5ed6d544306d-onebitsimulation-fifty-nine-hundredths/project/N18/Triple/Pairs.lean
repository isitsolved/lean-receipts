import N18.Triple.Laws
import N18.Coupled.Angular
import N18.HingeChord
import N18.DoubleBound

/-!
# Opposite longitudes

The two bias-adjusted thresholds are affine in each of the variables
interpolated in the certificate. The positive parts are jointly convex
in the thresholds, the bias floor and the two projection coordinates.
-/
namespace N18.Triple
open Quadrature Coupled Radial
noncomputable section

def north (c : ℝ) (v b : R3) (z : ℝ) :=
  v ⬝ᵥ ordinateAt Node.north z + b ⬝ᵥ ordinateAt Node.q z + mass v*(c-0.18)*z-c*z

def south (c : ℝ) (v : R3) (z : ℝ) :=
  v ⬝ᵥ ordinateAt Node.south z - mass v*(c-0.18)*z+c*z

def both (c : ℝ) (v b : R3) (z X Y : ℝ) :=
  pairPart (c*z) (north c v b z) X Y + pairPart (c*z) (south c v z) X Y

theorem both_even_right (c : ℝ) (v b : R3) (z X Y : ℝ) :
    both c v b z X (-Y) = both c v b z X Y := by
  simp only [both,pairPart,← sub_eq_add_neg,sub_neg_eq_add]
  ring

theorem both_even_left (c : ℝ) (v b : R3) (z X Y : ℝ) :
    both c v b z (-X) Y = both c v b z X Y := by
  simp only [both,pairPart,Coupled.part,show -X+Y = -(X-Y) by ring,
    show -X-Y = -(X+Y) by ring,abs_neg]
  ring

variable {a b : ℝ}

theorem part_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (H V X H' V' X' : ℝ) :
    Coupled.part (a*H+b*H') (a*V+b*V') (a*X+b*X') ≤
      a*Coupled.part H V X + b*Coupled.part H' V' X' := by
  have h : max |a*X+b*X'| (a*H+b*H') ≤ a*max |X| H+b*max |X'| H' := by
    apply max_le
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  apply le_trans _ (max_interp ha hb (max |X| H - V) (max |X'| H' - V'))
  exact max_le_max (by linarith only [h]) le_rfl

theorem pair_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (H V X Y H' V' X' Y' : ℝ) :
    pairPart (a*H+b*H') (a*V+b*V') (a*X+b*X') (a*Y+b*Y') ≤
      a*pairPart H V X Y + b*pairPart H' V' X' Y' := by
  unfold pairPart
  rw [show a*X+b*X'+(a*Y+b*Y')=a*(X+Y)+b*(X'+Y') by ring,
      show a*X+b*X'-(a*Y+b*Y')=a*(X-Y)+b*(X'-Y') by ring]
  linarith only [part_mix ha hb H V (X+Y) H' V' (X'+Y'),
    part_mix ha hb H V (X-Y) H' V' (X'-Y')]

theorem both_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (v : R3)
    {c c₁ c₂ : ℝ} {d d₁ d₂ : R3} {z z₁ z₂ : ℝ} (X Y X' Y' : ℝ)
    (hc : c*z = a*(c₁*z₁)+b*(c₂*z₂))
    (hn : north c v d z = a*north c₁ v d₁ z₁ + b*north c₂ v d₂ z₂)
    (hs : south c v z = a*south c₁ v z₁ + b*south c₂ v z₂) :
    both c v d z (a*X+b*X') (a*Y+b*Y') ≤
      a*both c₁ v d₁ z₁ X Y + b*both c₂ v d₂ z₂ X' Y' := by
  simp only [both,hc,hn,hs,mul_add]
  rw [add_add_add_comm]
  exact add_le_add (pair_mix ha hb _ _ _ _ _ _ _ _) (pair_mix ha hb _ _ _ _ _ _ _ _)

theorem both_plane (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (c : ℝ) (v d : R3) (z X Y X' Y' : ℝ) :
    both c v d z (a*X+b*X') (a*Y+b*Y') ≤
      a*both c v d z X Y + b*both c v d z X' Y' :=
  both_mix ha hb _ _ _ _ _ (by rw [← add_mul,he,one_mul])
    (by rw [← add_mul,he,one_mul]) (by rw [← add_mul,he,one_mul])

theorem both_along (c : ℝ) (v d : R3) (z X k : ℝ) :
    Along (fun t => both c v d z X (k*t)) := by
  intro x y a b ha hb he
  have H := both_plane ha hb he c v d z X (k*x) X (k*y)
  rwa [show a*X+b*X=X by rw [← add_mul,he,one_mul],
    show a*(k*x)+b*(k*y)=k*(a*x+b*y) by ring] at H

theorem both_mono (c : ℝ) (v d : R3) (z X : ℝ) {Y Y' : ℝ} (hy : 0 ≤ Y) (hy' : Y ≤ Y') :
    both c v d z X Y ≤ both c v d z X Y' := by
  have ho := both_along c v d z X 1
  simp only [one_mul] at ho
  exact along_mono ho (both_even_right c v d z X) hy hy'

#print axioms both_mono
end
end N18.Triple
