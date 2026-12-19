import N18.Triple.Levels

/-! # Propagate the cap inequalities to the sphere -/
namespace N18.Triple
open Radial
noncomputable section
set_option maxHeartbeats 900000

def roof (L Z : ℝ) : ℝ := L-0.0162*Extension.gap L Z

theorem roof_eq (L Z : ℝ) : ∃ k, roof L Z = capLine k L Z := by
  rcases le_total (2*Z) L with h|h
  · refine ⟨true,?_⟩
    rw [roof,Extension.gap,max_eq_right (sub_nonpos.mpr h),capLine,if_pos rfl]
    ring
  · refine ⟨false,?_⟩
    rw [roof,Extension.gap,max_eq_left (sub_nonneg.mpr h),capLine,if_neg (by decide)]
    ring

def Caps (L Z : ℝ) (q n s : R3) : Prop :=
  ∀ i, Levels L Z (roof L Z) (mass q) (W ⬝ᵥ n) (W ⬝ᵥ s) (n i) (s i)

theorem levels_at {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (k : Bool) (i : Idx) :
    Levels (1:ℝ) z (capLine k 1 z) (mass (ordinateAt Node.q z))
      (W ⬝ᵥ ordinateAt Node.north z) (W ⬝ᵥ ordinateAt Node.south z)
      (ordinateAt Node.north z i) (ordinateAt Node.south z i) := by
  obtain ⟨x,hx,y,hy,u,v,ha,hb,hc,he,hf⟩ := vector_pair hz hu
  have h := levels_mix (levels_node hx k i) (levels_node hy k i) ha hb
  have hline : u*capLine k 1 x.loc + v*capLine k 1 y.loc = capLine k 1 (u*x.loc+v*y.loc) := by
    cases k <;> simp [capLine] <;> linarith only [hc]
  rw [mul_one,mul_one,hc,hline] at h
  simp only [hf]
  simp only [he,mass_add,mass_scale,dotProduct_add,dotProduct_smul,smul_eq_mul,
    Pi.add_apply,Pi.smul_apply]
  exact h

theorem caps_at (x : E) :
    Caps (lengthMass x) |charge pole x|
      (vectorAt Node.q (lengthMass x) |charge pole x|)
      (vectorAt Node.north (lengthMass x) |charge pole x|)
      (vectorAt Node.south (lengthMass x) |charge pole x|) := by
  intro i
  let L := lengthMass x
  let z := |height x|
  obtain ⟨k,hk⟩ := roof_eq L (L*z)
  have h := levels_at (abs_nonneg _) (height_bound x) k i
  have h' := levels_mix h h (length_nonneg x) (le_refl (0:ℝ))
  have hline : L*capLine k 1 z = capLine k L (L*z) := by cases k <;> simp [capLine] <;> ring
  simp only [zero_mul,add_zero,mul_one] at h'
  rw [hline] at h'
  rw [vector_at,vector_at,vector_at,pole_eq,abs_mul,abs_of_nonneg (length_nonneg x),hk]
  simp only [mass_scale,dotProduct_smul,Pi.smul_apply,smul_eq_mul]
  exact h'

theorem dot_bound {f v : R3} {c : ℝ} (hv : ∀ i, 0 ≤ v i) (hf : ∀ i, f i ≤ c) :
    v ⬝ᵥ f ≤ mass v*c := by
  rw [← dot_const]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hv i))

theorem dot_plus (v f : R3) (a : ℝ) :
    v ⬝ᵥ (fun i => f i + a) = v ⬝ᵥ f + mass v*a := by
  change v ⬝ᵥ (f + fun _ => a) = _
  rw [dotProduct_add,dot_const]

/-- Multiplying by the missing masses directly avoids division by their
sum. The inequalities still hold at the cut of mass one. -/
theorem missing {L Z : ℝ} {q n s d : R3} (h : Caps L Z q n s)
    (hd : ∀ i, 0 ≤ d i) (he : mass d ≤ 1/500) :
    let U := d ⬝ᵥ n + mass d*(Z/50 + 9/5*mass q) -
      (mass q + W ⬝ᵥ n - 9/50*Z - roof L Z)
    let V := d ⬝ᵥ s - (W ⬝ᵥ s + 9/50*Z - roof L Z)
    U ≤ 1.61*mass d*L ∧ V ≤ 1.61*mass d*L ∧ U+V ≤ 2.51*mass d*L := by
  let R := mass q + W ⬝ᵥ n - 9/50*Z - roof L Z
  let T := W ⬝ᵥ s + 9/50*Z - roof L Z
  have hr : 0 ≤ R := (h 0).1
  have ht : 0 ≤ T := (h 0).2.1
  have h₁ := dot_bound (f := fun i => n i+(Z/50+9/5*mass q-500*R))
    (c := 161/100*L) hd (fun i => by
      have x := (h i).2.2.1
      unfold R
      linarith only [x])
  have h₂ := dot_bound (f := fun i => s i+(-500*T))
    (c := 161/100*L) hd (fun i => by
      have x := (h i).2.2.2.1
      unfold T
      linarith only [x])
  have h₃ := dot_bound (f := fun i => (n+s) i+(Z/50+9/5*mass q-500*R-500*T))
    (c := 251/100*L) hd (fun i => by
      have x := (h i).2.2.2.2
      rw [Pi.add_apply]
      unfold R T
      linarith only [x])
  rw [dot_plus] at h₁ h₂ h₃
  rw [dotProduct_add] at h₃
  have a := mul_nonneg (show 0 ≤ 1-500*mass d by linarith) hr
  have b := mul_nonneg (show 0 ≤ 1-500*mass d by linarith) ht
  dsimp only
  unfold R T at *
  exact ⟨by linarith only [h₁,a],by linarith only [h₂,b],by linarith only [h₃,a,b]⟩

#print axioms missing
end
end N18.Triple

