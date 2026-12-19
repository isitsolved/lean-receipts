import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Controlling the height of either unit-circle center from two labelled endpoints. -/

namespace Erdos104C4

structure Height (F : Type) [Field F] where
  h : F → ℝ
  nn : ∀ x, 0 ≤ h x
  add : ∀ x y, h (x+y) ≤ h x + h y
  sub : ∀ x y, h (x-y) ≤ h x + h y
  mul : ∀ x y, h (x*y) ≤ h x + h y
  div : ∀ x y, h (x/y) ≤ h x + h y
  inv : ∀ x, h x⁻¹ = h x
  sq : ∀ x, h (x*x) = 2*h x
  one : h 1 = 0

variable {F : Type} [Field F] [CharZero F]

theorem Height.center (H : Height F) (a b c : F × F) (ne : a ≠ b)
    (ha : (a.1-c.1)*(a.2-c.2)=1) (hb : (b.1-c.1)*(b.2-c.2)=1) :
    H.h c.1 + H.h c.2 ≤ 100*(H.h a.1 + H.h a.2 + H.h b.1 + H.h b.2) := by
  let z := a.1 + b.1 - 2*c.1
  have nt : a.2 - b.2 ≠ 0 := by
    intro bad
    have e := sub_eq_zero.mp bad
    rw [e] at ha
    have nz : b.2 - c.2 ≠ 0 := by
      intro eq
      rw [eq, mul_zero] at hb
      exact zero_ne_one hb
    exact ne (Prod.ext (sub_left_inj.mp (mul_right_cancel₀ nz (ha.trans hb.symm))) e)
  have eq : z*z = (a.1-b.1)*(a.1-b.1) - (2*2)*(a.1-b.1)/(a.2-b.2) := by
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, div_eq_iff nt]
    dsimp [z]
    linear_combination 4*(b.1-c.1)*ha - 4*(a.1-c.1)*hb
  have two : H.h 2 = 0 := by
    have h := H.add 1 1
    rw [one_add_one_eq_two, H.one] at h
    exact le_antisymm (by simpa using h) (H.nn _)
  have hz := H.sub ((a.1-b.1)*(a.1-b.1)) ((2*2)*(a.1-b.1)/(a.2-b.2))
  rw [←eq, H.sq, H.sq] at hz
  have hz' : 2*H.h z ≤ 3*(H.h a.1 + H.h b.1) + (H.h a.2 + H.h b.2) := by
    have hm := H.mul (2*2) (a.1-b.1)
    rw [H.sq,two] at hm
    have hd := H.div ((2*2)*(a.1-b.1)) (a.2-b.2)
    refine hz.trans ((add_le_add
      (mul_le_mul_of_nonneg_left (H.sub a.1 b.1) (by norm_num : (0:ℝ) ≤ 2))
      (hd.trans (add_le_add (hm.trans (add_le_add le_rfl (H.sub a.1 b.1))) (H.sub a.2 b.2)))).trans ?_)
    apply le_of_eq
    ring
  have eq₁ : (a.1 + b.1 - z)/2 = c.1 := by dsimp [z]; ring
  have eq₂ : a.2 - (a.1-c.1)⁻¹ = c.2 := by
    have ea : a.2 - c.2 = (a.1-c.1)⁻¹ := (eq_inv_of_mul_eq_one_right ha)
    rw [←ea]
    ring
  have h₁ := H.div (a.1+b.1-z) 2
  rw [eq₁,two] at h₁
  have h₂ := H.sub a.2 (a.1-c.1)⁻¹
  rw [eq₂,H.inv] at h₂
  linarith only [hz', h₁, h₂, H.sub (a.1+b.1) z, H.add a.1 b.1, H.sub a.1 c.1,
    H.nn a.1, H.nn a.2, H.nn b.1, H.nn b.2]

end Erdos104C4
