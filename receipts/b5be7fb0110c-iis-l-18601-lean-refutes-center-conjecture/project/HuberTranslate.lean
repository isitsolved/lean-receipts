import HuberCommon
import Mathlib.MeasureTheory.Group.Prod

namespace HuberDisk
open MeasureTheory Set
open scoped Pointwise

theorem grid_translate (a b : ℤ) (R : ℝ) :
    latticeDisk ((a:ℝ),(b:ℝ)) R = ((a:ℝ),(b:ℝ)) +ᵥ latticeDisk (0,0) R := by
  ext p
  constructor
  · rintro ⟨x,y,rfl,hd⟩
    refine ⟨(((x-a:ℤ):ℝ),((y-b:ℤ):ℝ)), ⟨x-a,y-b,rfl,?_⟩,?_⟩
    · simpa using hd
    · ext <;> simp [vadd_eq_add]
  · rintro ⟨_,⟨x,y,rfl,hd⟩,rfl⟩
    refine ⟨a+x,b+y,?_,?_⟩
    · ext <;> simp [vadd_eq_add]
    · simpa [vadd_eq_add] using hd

theorem integer_center_area (a b : ℤ) (R : ℝ) :
    hullArea ((a:ℝ),(b:ℝ)) R = hullArea (0,0) R := by
  unfold hullArea
  rw [grid_translate, convexHull_vadd]
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact measure_vadd _ _ _

end HuberDisk
