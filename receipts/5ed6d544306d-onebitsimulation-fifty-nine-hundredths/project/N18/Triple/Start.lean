import N18.Triple.Corners
import N18.Budget

/-! # The cut of mass zero -/
namespace N18.Triple
open Radial Coupled MeasureTheory
noncomputable section

def Starts (c : ℝ) (b : R3) : Prop :=
  ∀ x ∈ law.first :: law.rest, b ⬝ᵥ ordin x.q ≤ 2*c*x.loc

theorem start_bound {c : ℝ} {b : R3} (h : Starts c b) (x : E) :
    lift (fun L Z => b ⬝ᵥ Q L Z) x ≤ 2*c*|charge pole x| := by
  obtain ⟨y,hy,z,hz,s,t,hs,ht,_,he,hf⟩ := vector_pair (abs_nonneg _) (height_bound x)
  have hb : b ⬝ᵥ ordinateAt Node.q |height x| ≤ 2*c*|height x| := by
    rw [hf,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,he]
    linarith only [mul_le_mul_of_nonneg_left (h y hy) hs,
      mul_le_mul_of_nonneg_left (h z hz) ht]
  rw [lift,Q,vector_at,dotProduct_smul,smul_eq_mul,pole_eq,abs_mul,abs_of_nonneg (length_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_left hb (length_nonneg x)]

theorem corner_zero (o : Order) : corner o 0 = 0 := by
  have hx : 0 ≤ W (seq o 0) := val_pos _
  have hy : 0 ≤ W (seq o 1) := val_pos _
  funext i
  simp only [corner,min_eq_right hx,max_eq_right (sub_nonpos.mpr hx),min_eq_right hy,
    max_eq_right (sub_nonpos.mpr (add_nonneg hx hy)),place,ite_self,Pi.zero_apply]

theorem zero_pass {p : ℝ} {b : R3} (hp : 1/2 < p) (hq : p < 1)
    (h : Starts (bias p) b) (u : Direction) : Pass p u 0 b 0 := by
  intro o
  rw [corner_zero]
  have hw (x : E) :
      price p u 0 b x = 2*remainder p u x + (2*bias p)*|charge pole x| -
        lift (fun L Z => b ⬝ᵥ Q L Z) x := by
    have hr : 0 ≤ remainder p u x := le_max_right _ _
    have ht : 0 ≤ topFee p u x - lift (fun L Z => b ⬝ᵥ Q L Z) x := by
      rw [topFee]
      linarith only [start_bound h x,hr]
    simp only [price,lower,upper,lift,zero_dotProduct,sub_zero]
    unfold lift at ht
    rw [max_eq_left hr,max_eq_left ht,topFee]
    ring
  have ha := (remainder_int p u).const_mul (2:ℝ)
  have he := (int_charge pole).abs.const_mul (2*bias p)
  have hb := dot_mean (f := Q) first_mean b
  unfold average
  simp_rw [hw]
  erw [integral_sub (ha.add he) hb.int,integral_add ha he,integral_const_mul,
    integral_const_mul,remainder_total hp hq,hb.totalEq]
  change (2*((1-bias p)*total pole) + 2*bias p*total pole - 2*total pole*(b ⬝ᵥ W))
    / (2*total pole)+0^2 ≤ _
  have hz := total_pos pole
  simp only [budget,sub_zero,mass,Pi.zero_apply,Finset.sum_const_zero]
  field_simp
  linarith

#print axioms zero_pass
end
end N18.Triple

