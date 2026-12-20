import B26.ColorMerge

/-! A second evaluation of the very same three-color polynomial is the
squared norm of the eigenvalue equation, hence the square of the value
at a maximizing pair. -/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def both : Mat ℂ := mm (adj s12) (mm (adj link) (mm s12 link))

lemma sum_rotate {α : Type} [Fintype α] (f : α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  simp_rw [show ∀ a, (∑ b, ∑ c, f a b c) = ∑ c, ∑ b, f a b c from fun _ => sum_comm]
  rw [sum_comm]

lemma dot_transposed_merge {p : ℕ} {x : State ι} (hx : Degree p x) (y : State ι) :
    dot (merged x x y) (act s12 (merged x x y)) =
      (-1 : ℂ) ^ (p*p) * Fock.sq (rightCut x (wedge x y)) := by
  rw [← innerC_self]
  simp only [dot, Fintype.sum_prod_type, act12, merged, innerC, rightCut, map_sum]
  rw [sum_rotate]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : a.card = p
  · by_cases hb : b.card = p
    · have hs := sign_swap a b
      rw [ha, hb] at hs
      simp only [map_mul, conj_sign, starRingEnd_self_apply, shuffle]
      calc
        _ = (sign a b * sign b a * shared a b) * (sign a c * sign a c) *
            (sign b c * sign b c) * (x b * conj (cut (wedge x y) b c) *
            (conj (x a) * cut (wedge x y) a c)) := by ring
        _ = _ := by rw [hs, sign_sq, sign_sq]; ring
    · simp [hx _ hb]
  · simp [hx _ ha]

theorem evaluate_both {p : ℕ} {x : State ι} (hx : Degree p x) (y : State ι) :
    evaluate both (orbit x x y) = Fock.sq (rightCut x (wedge x y)) := by
  rw [evaluate_orbit, both, act_mul, dot_adjoint, act12_amp hx hx,
    dot_smul_left, act_mul, dot_adjoint, act_mul, act_link, dot_transposed_merge hx]
  simp [← mul_assoc, ← mul_pow]

theorem Maximizes.evaluate_both {p q : ℕ} {x y : State ι} (h : Maximizes p q x y) :
    evaluate both (orbit x x y) = (Fock.sq (wedge x y) : ℂ)^2 := by
  rw [Color.evaluate_both h.dx, h.right, sq_scale, h.ny, mul_one, Complex.ofReal_pow]

end
end B26.Color
