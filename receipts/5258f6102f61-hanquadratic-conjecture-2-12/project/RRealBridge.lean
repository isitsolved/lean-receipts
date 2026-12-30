import RRealTest
import RBridgeAlgebra

/-! Converting the polynomial inequalities in the finite certificate back to the scalar recursions. -/
namespace BinaryHan.Two.Cert

theorem realA {i e : Row} {y p : ℝ} (h : RealA i e y p) : GoodA i e y p := by
  obtain ⟨hp, hyp, hm, he⟩ := h
  have hp' : 3 < p := sub_pos.mp hp
  refine ⟨hp', hyp, hm, ?_⟩
  have hu : U y = 2*(2-y)*(p-3)/((1+y*y)*(p-3)) := by
    unfold U
    rw [← pow_two]
    field_simp
  have hy : -E (B y p) (-y) =
      ((2*y*y-5*y+7)*(p-3)+5*((y-1)^2+4))/((1+y*y)*(p-3)) := by
    rw [eq_add_of_sub_eq (evenY y p hp' hyp), ← pow_two y]
    have hd : 0 < 1+y*y := by nlinarith [sq_nonneg y]
    field_simp
    ring
  rw [hu,hy]
  exact he

private theorem simpleZ (z n d : ℝ) (hd : 0 < d) (hz : 0 < z+2) :
    (1+z*z)*d/(2*(z+2)*d) = V z ∧
    2*(z+2)*n/(2*(z+2)*d) = n/d ∧
    (2*(2*(z+2))*d+(1+z*z)*(n+2*d))/(2*(z+2)*d) = 2+V z*(n/d+2) := by
  unfold V
  rw [pow_two]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem realZ {e o : Row} {z m : ℝ} (h : RealZ e o z m) : GoodZ e o z m := by
  obtain ⟨hd,hz,he,ho⟩ := h
  obtain ⟨hv,hn,hy⟩ := simpleZ z ((2*m-1)*z+4*m-7) _ hd hz
  rw [hv,hn] at he
  rw [hv,hy] at ho
  exact ⟨hd,he,ho⟩

private theorem simpleB {o : Row} (x k j : ℝ) (hj : 0 < j)
    (hw : 0 < 5*j+(x-2)*k)
    (hb : InB o
      ((2*(2-x))*(2*(5*j+(x-2)*k))/((1+x*x)*(2*(5*j+(x-2)*k))))
      (((5*(4*j+(x-1)*(k-j))-4*(5*j+(x-2)*k))*(1+x*x))/
      ((1+x*x)*(2*(5*j+(x-2)*k))))) : GoodB o x (k/j) := by
  have h : 5+(x-2)*(k/j) = (5*j+(x-2)*k)/j := by
    field_simp
  have hd : 0 < 1+x*x := by nlinarith [sq_nonneg x]
  have hw' : 0 < 5+(x-2)*(k/j) := h.symm ▸ div_pos hw hj
  refine ⟨hw',?_⟩
  have hu : (2*(2-x))*(2*(5*j+(x-2)*k))/((1+x*x)*(2*(5*j+(x-2)*k))) = U x := by
    unfold U
    rw [pow_two]
    generalize e : 5*j+(x-2)*k = w at hw ⊢
    field_simp
  have hz : ((5*(4*j+(x-1)*(k-j))-4*(5*j+(x-2)*k))*(1+x*x))/
      ((1+x*x)*(2*(5*j+(x-2)*k))) = Zodd x (k/j) := by
    unfold Zodd
    rw [h]
    generalize e : 5*j+(x-2)*k = w at hw ⊢
    field_simp
    ring
  rw [hu,hz] at hb
  exact hb

theorem realB {o : Row} {z t m : ℝ} (h : RealB o z t m) :
    GoodB o (2+t*(z+2)) ((8-B m z)/(z+2)) := by
  obtain ⟨hz,hi,hw,hb⟩ := h
  have eq : (8-B m z)/(z+2) = (8*(m+z)-z*m+1)/((z+2)*(m+z)) := by
    unfold B
    field_simp
    ring
  rw [eq]
  exact simpleB _ _ _ (mul_pos hz hi) hw hb

end BinaryHan.Two.Cert
