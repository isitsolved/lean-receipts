import B26.Derivative
import B26.ColorMix

/-!
Schur complement inequalities for contractions of arbitrary order.
The degree and coefficients of the tested contraction can be chosen
independently of the test vectors on the two input forms.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q k : ℕ} {x y : State ι}

theorem Maximizes.contract_first (h : Maximizes p q x y)
    (u : State ι) {v : State ι} (hv : Degree k v) :
    innerC (wedge (rightCut u x) y) (rightCut v (wedge x y)) =
      (Fock.sq (wedge x y) : ℂ) * innerC (rightCut u x) (rightCut v x) := by
  rw [inner_rightCut, ← wedge_assoc hv, ← inner_leftCut, h.left,
    ← Complex.coe_smul, innerC_smul', inner_rightCut]

def jointCut (p q : ℕ) (x y u t : State ι) : State ι :=
  wedge (rightCut u x) y + ((-1 : ℝ)^(q*p)) • wedge (rightCut t y) x

theorem Maximizes.contract_joint (h : Maximizes p q x y)
    (u t : State ι) {v : State ι} (hv : Degree k v) :
    innerC (jointCut p q x y u t) (rightCut v (wedge x y)) =
      (Fock.sq (wedge x y) : ℂ) *
      (innerC (rightCut u x) (rightCut v x) + innerC (rightCut t y) (rightCut v y)) := by
  have h' := h.swap.contract_first t hv
  rw [h.swapped_sq, inner_rightCut, wedge_swap h.dy h.dx, ← Complex.coe_smul,
    innerC_smul'] at h'
  rw [jointCut, innerC_add, h.contract_first u hv, ← Complex.coe_smul, innerC_smul,
    Complex.conj_ofReal, inner_rightCut v (wedge (rightCut t y) x), mul_add, h']

theorem Maximizes.contract_square (h : Maximizes p q x y)
    (u t : State ι) {v : State ι} (hv : Degree k v) :
    Fock.sq (jointCut p q x y u t) + Fock.sq (rightCut v (wedge x y)) =
      2 * Fock.sq (wedge x y) *
        (ip (rightCut u x) (rightCut v x) + ip (rightCut t y) (rightCut v y)) +
      Fock.sq ((-1 : ℝ) • jointCut p q x y u t + rightCut v (wedge x y)) := by
  have he : ip (jointCut p q x y u t) (rightCut v (wedge x y)) =
      Fock.sq (wedge x y) *
        (ip (rightCut u x) (rightCut v x) + ip (rightCut t y) (rightCut v y)) := by
    simpa only [innerC, Complex.re_sum, ip, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re (h.contract_joint u t hv)
  rw [sq_expand, he]
  ring

theorem Maximizes.contract_le (h : Maximizes p q x y)
    (u t : State ι) {v : State ι} (hv : Degree k v) :
    2 * Fock.sq (wedge x y) *
      (ip (rightCut u x) (rightCut v x) + ip (rightCut t y) (rightCut v y)) ≤
      Fock.sq (jointCut p q x y u t) + Fock.sq (rightCut v (wedge x y)) := by
  rw [h.contract_square u t hv]
  exact le_add_of_nonneg_right (sq_nn _)

end
end B26.Color
