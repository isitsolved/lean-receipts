import RBridgeDefs
import Mathlib.Tactic.Positivity

noncomputable section
namespace BinaryHan.Two

set_option maxHeartbeats 1200000

def W (u : ℝ) : ℝ := 2/(1+u)
def BE (y z : ℝ) : ℝ := (y*z+y-z-5)/(2*(y+z))
def BO (z t : ℝ) : ℝ := (3-z-t*((z+1)^2+4)/(1+t))/(2*(z+2))

theorem denY (y p : ℝ) (hp : 3 < p) (hyp : 0 < y+p) :
    0 < (3-B y p)*(-y)+3*B y p+1 := by
  have h : (3-B y p)*(-y)+3*B y p+1 = (p-3)*(1+y^2)/(y+p) := by
    unfold B
    field_simp
    ring
  rw [h]
  have h₀ : 0 < p-3 := by linarith
  positivity

theorem denZ (m z : ℝ) (hm : 0 < m+z) (hq : B m z < 3) :
    0 < (3-m)*z + 3*m + 1 := by
  have h : (3-m)*z + 3*m + 1 = (m+z)*(3-B m z) := by
    unfold B
    field_simp
    ring
  rw [h]; exact mul_pos hm (sub_pos.mpr hq)

theorem evenY (y p : ℝ) (hp : 3 < p) (hyp : 0 < y+p) :
    -E (B y p) (-y) - 2 =
      5*((y-1)^2+4-(y-1)*(p-3))/((1+y^2)*(p-3)) := by
  have h := denY y p hp hyp
  have h₀ : 0 < p-3 := by linarith
  unfold E
  generalize e : (3-B y p)*(-y)+3*B y p+1 = d at h ⊢
  field_simp
  rw [← e]
  unfold B
  field_simp
  ring

theorem evenY_next (x p r : ℝ) (hp : 3 < p) (hxp : 0 < x+p)
    (he : p = 8+(x-2)*r) :
    -E (B x p) (-x) =
      2 + U x * ((-2 + (5/2)*(4+(x-1)*(r-1))/(5+(x-2)*r))+2) := by
  have hp' : 0 < p-3 := sub_pos.mpr hp
  have h := evenY x p hp hxp
  rw [show 5+(x-2)*r = p-3 by linarith [he]]
  rw [eq_add_of_sub_eq h]
  unfold U
  field_simp
  rw [he]
  ring

theorem evenB (y z m : ℝ) (hyz : 0 < y+z)
    (hy : 0 < (3-m)*(-y)+3*m+1) (hz : 0 < (3-m)*z+3*m+1)
    (hsum : 0 < -E m (-y)+E m z) :
    B (-E m (-y)) (E m z) = BE y z := by
  unfold B
  rw [div_eq_iff hsum.ne']
  unfold E BE
  generalize e : (3-m)*(-y)+3*m+1 = d at hy ⊢
  generalize f : (3-m)*z+3*m+1 = v at hz ⊢
  field_simp
  rw [← e, ← f]
  ring

theorem oddY (z m : ℝ) (hz : 0 < z+2) (hm : 0 < m+z) (hq : B m z < 3) :
    2+V z*(E m z+2) =
      (5*((z+1)^2+4)/(3-B m z)+3-z)/(2*(z+2)) := by
  have hd := denZ m z hm hq
  have h : 0 < 3-B m z := sub_pos.mpr hq
  unfold V E
  generalize e : (3-m)*z+3*m+1 = d at hd ⊢
  generalize f : 3-B m z = v at h ⊢
  field_simp
  rw [← e, ← f]
  unfold B
  field_simp
  ring

theorem oddB_aux (z t q y z' : ℝ) (hz : 0 < z+2) (ht : 0 < 1+t) (hq : q < 3)
    (hr : 0 < 5+(2+t*(z+2)-2)*((8-q)/(z+2)))
    (hy : y = (5*((z+1)^2+4)/(3-q)+3-z)/(2*(z+2)))
    (hz' : z' = -2 + (5/2)*(4+(2+t*(z+2)-1)*((8-q)/(z+2)-1))/
      (5+(2+t*(z+2)-2)*((8-q)/(z+2))))
    (hsum : 0 < y+z') : B y z' = BO z t := by
  have hq' : 0 < 3-q := sub_pos.mpr hq
  have h : 5+(2+t*(z+2)-2)*((8-q)/(z+2)) = 5+t*(8-q) := by
    field_simp
    ring
  rw [h] at hr hz'
  unfold B BO
  rw [div_eq_iff hsum.ne', hy, hz']
  field_simp
  ring

end BinaryHan.Two
