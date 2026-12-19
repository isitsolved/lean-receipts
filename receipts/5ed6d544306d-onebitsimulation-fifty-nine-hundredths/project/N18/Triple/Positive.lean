import N18.Triple.Laws

/-! # Positivity throughout the bias interval -/
namespace N18.Triple
open Radial Coupled Quadrature
noncomputable section

theorem ordinate_pos (f : Node → Vec) {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) (i : Idx) :
    0 ≤ ordinateAt f z i := by
  obtain ⟨x,_,y,_,a,b,ha,hb,_,_,hf⟩ := vector_pair hl hu
  rw [hf]
  exact add_nonneg (mul_nonneg ha (Exact.read_nneg _ _)) (mul_nonneg hb (Exact.read_nneg _ _))

theorem south_floor {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) (i : Idx) :
    z/50 ≤ ordinateAt Node.south z i := by
  have checks : (law.first::law.rest).all
      (fun x => decide (∀ i : Idx, 2*x.z ≤ coords x.south i)) = true := by decide +kernel
  have bound (x : Node) (hx : x ∈ law.first::law.rest) :
      x.loc/50 ≤ ordin x.south i := by
    have h := (of_decide_eq_true (List.all_eq_true.mp checks x hx)) i
    have h' : 2*(x.z:ℝ) ≤ coords x.south i := by exact_mod_cast h
    norm_num [Node.loc,val,Exact.read,dim,ordin,heightAt,ordinates]
    linarith only [h']
  obtain ⟨x,hx,y,hy,a,b,ha,hb,_,he,hf⟩ := vector_pair hl hu
  rw [hf,he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (bound x hx) ha,
    mul_le_mul_of_nonneg_left (bound y hy) hb]

theorem Q_pos (x : E) (i : Idx) :
    0 ≤ Q (lengthMass x) |charge pole x| i := by
  rw [Q,vector_at]
  exact mul_nonneg (length_nonneg x) (ordinate_pos _ (abs_nonneg _) (height_bound _) _)

theorem N_pos {c : ℝ} (hc : 0.18 ≤ c) (x : E) (i : Idx) :
    0 ≤ N c (lengthMass x) |charge pole x| i := by
  rw [N,vector_at]
  exact add_nonneg (mul_nonneg (length_nonneg x)
    (ordinate_pos _ (abs_nonneg _) (height_bound _) _))
    (mul_nonneg (sub_nonneg.mpr hc) (abs_nonneg _))

theorem S_pos {c : ℝ} (hc : c ≤ 0.2) (x : E) (i : Idx) :
    0 ≤ S c (lengthMass x) |charge pole x| i := by
  rw [S,vector_at,pole_eq,abs_mul,abs_of_nonneg (length_nonneg x)]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have h := south_floor (abs_nonneg _) (height_bound x) i
  have h' := mul_le_mul_of_nonneg_right (show c-0.18 ≤ 1/50 by linarith)
    (mul_nonneg (length_nonneg x) (abs_nonneg (height x)))
  linarith only [h',mul_le_mul_of_nonneg_left h (length_nonneg x)]

#print axioms S_pos
end
end N18.Triple
