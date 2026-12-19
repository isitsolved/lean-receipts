import N18.Triple.Test
import N18.HingeChord

/-! # Interpolation with a squared reserve -/
namespace N18.Triple
open Radial MeasureTheory Coupled
noncomputable section

theorem price_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (v b w d : R3) (x : E) :
    price p u (s • v + t • w) (s • b + t • d) x ≤
      s*price p u v b x + t*price p u w d x := by
  simp only [price,mul_add]
  rw [add_add_add_comm]
  have hf : lower p u (s • v + t • w) x = s*lower p u v x + t*lower p u w x := by
    simp only [lower,lift,add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination -remainder p u x * he
  have hg : upper p u (s • v + t • w) (s • b + t • d) x =
      s*upper p u v b x + t*upper p u w d x := by
    simp only [upper,lift,add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination -topFee p u x * he
  rw [hf,hg]
  exact add_le_add (max_interp hs ht _ _) (max_interp hs ht _ _)

theorem average_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (v b w d : R3) :
    average p u (s • v+t • w) (s • b+t • d) ≤
      s*average p u v b + t*average p u w d := by
  have hi := integral_mono (price_int p u (s • v+t • w) (s • b+t • d))
    (((price_int p u v b).const_mul s).add ((price_int p u w d).const_mul t))
    (price_chord hs ht he p u v b w d)
  erw [integral_add ((price_int p u v b).const_mul s) ((price_int p u w d).const_mul t),
    integral_const_mul,integral_const_mul] at hi
  unfold average
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi (mul_nonneg (by norm_num) (total_pos pole).le)

theorem budget_chord (v b w d : R3) (t : ℝ) :
    budget ((1-t) • v + t • w) ((1-t) • b + t • d) =
      (1-t)*budget v b + t*budget w d - t*(1-t)*((d-b) ⬝ᵥ (w-v)) := by
  simp only [budget,mass_add,mass_scale,add_dotProduct,sub_dotProduct,
    dotProduct_sub,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem along {p m n t : ℝ} {u : Direction} {v b w d : R3}
    (h : average p u v b + m^2 ≤ budget v b)
    (h' : average p u w d + n^2 ≤ budget w d)
    (hh : (d-b) ⬝ᵥ (w-v) ≤ (m+n)^2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    average p u ((1-t) • v + t • w) ((1-t) • b + t • d) ≤
      budget ((1-t) • v + t • w) ((1-t) • b + t • d) := by
  have hs := sub_nonneg.mpr ht'
  rw [budget_chord]
  have hb := average_chord hs ht (by ring) p u v b w d
  linarith only [hb,mul_le_mul_of_nonneg_left h hs,mul_le_mul_of_nonneg_left h' ht,
    mul_le_mul_of_nonneg_left hh (mul_nonneg ht hs),sq_nonneg ((1-t)*m-t*n)]

#print axioms along
end
end N18.Triple
