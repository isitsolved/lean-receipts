import RBridgeAlgebra

noncomputable section
namespace BinaryHan.Two

set_option maxHeartbeats 1100000

theorem WU (y : ℝ) : W (U y) = 2*(1+y^2)/((y-1)^2+4) := by
  have h : 1+U y = ((y-1)^2+4)/(1+y^2) := by
    unfold U
    field_simp
    ring
  unfold W
  rw [h]
  field_simp

theorem WV (z : ℝ) (hz : 0 < z+2) : W (V z) = 4*(z+2)/((z+1)^2+4) := by
  have h : 1+V z = ((z+1)^2+4)/(2*(z+2)) := by
    unfold V
    field_simp
    ring
  unfold W
  rw [h]
  field_simp
  ring

theorem jac_odd (y z t : ℝ) (hz : 0 < z+2) (ht : 0 < 1+t) (hyz : 0 < y+z) :
    W (V z)*(1-BO z t) = 2 + (1 + B y z - W t) - (2-W (V z))*(1+BE y z) ∧
    (2-W (V z))*W (U y)*((BE y z)^2+(2-1)) = (B y z)^2+(2-1) := by
  rw [WV z hz, WU]
  unfold BO BE B W
  constructor <;> field_simp <;> ring

theorem jac_even (z t x z' : ℝ) (hz : 0 < z+2) (ht : 0 < 1+t)
    (hsum : 0 < x+z') (hx : x=2+t*(z+2)) :
    W (U x)*(1-BE x z') = 2 + (W t - 1 - B x z') - (2-W (U x))*(1 + BO z t) ∧
    (2-W (U x))*W (V z)*((BO z t)^2+(2-1)) = -(W t*(2-W t)) := by
  rw [WU, WV z hz]
  unfold BO BE B W
  constructor <;> field_simp <;> rw [hx] <;> ring

end BinaryHan.Two
