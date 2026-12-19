import N18.Triple.Laws
import N18.Extension.Projection

/-! # Exact upper bounds for cuts of mass at least 499/500 -/
namespace N18.Triple
open Quadrature
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The two slack variables and the two increments of the thresholds. -/
def Levels {α : Type} [Field α] [LinearOrder α] (L Z H q m n a b : α) : Prop :=
  let R := q+m-9/50*Z-H
  let T := n+9/50*Z-H
  let U := a+Z/50+9/5*q-500*R
  let V := b-500*T
  0 ≤ R ∧ 0 ≤ T ∧ U ≤ 161/100*L ∧ V ≤ 161/100*L ∧ U+V ≤ 251/100*L

instance (L Z H q m n a b : ℚ) : Decidable (Levels L Z H q m n a b) := by
  unfold Levels
  infer_instance

theorem levels_cast {L Z H q m n a b : ℚ} (h : Levels L Z H q m n a b) :
    Levels (L:ℝ) Z H q m n a b := by
  unfold Levels at h ⊢
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have up {x y : ℚ} (hxy : x ≤ y) : (x:ℝ) ≤ y := by exact_mod_cast hxy
  exact ⟨by simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_zero] using up h₁,
    by simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_zero] using up h₂,
    by simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using up h₃,
    by simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using up h₄,
    by simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using up h₅⟩

def capLine {α : Type} [Field α] (k : Bool) (L Z : α) :=
  if k then 9838/10000*L + 81/10000*Z else 9757/10000*L + 243/10000*Z

def ratLevels (x : Node) (k : Bool) (i : Idx) :=
  let z : ℚ := (x.z:ℚ)/dim
  let D : ℚ := (dim:ℚ)*ordinates
  Levels 1 z (capLine k 1 z) ((x.q.1+x.q.2.1+x.q.2.2:ℕ)/ (ordinates:ℚ))
    (cross weights x.north / D) (cross weights x.south / D)
    (coords x.north i / (ordinates:ℚ)) (coords x.south i / (ordinates:ℚ))

instance (x : Node) (k : Bool) (i : Idx) : Decidable (ratLevels x k i) := by
  unfold ratLevels
  infer_instance

private theorem lawLevels : (law.first::law.rest).all
    (fun x => decide (∀ k i, ratLevels x k i)) = true := by decide +kernel

theorem sum_ordinates (x : Vec) :
    mass (ordin x) = ((x.1+x.2.1+x.2.2:ℕ):ℝ)/ordinates := by
  simp [mass,Fin.sum_univ_succ,ordin,coords,heightAt,Exact.read,add_div]
  ring

theorem cross_ordinates (v x : Vec) :
    scaled v ⬝ᵥ ordin x = (cross v x:ℝ)/((dim:ℝ)*ordinates) := by
  change _ = ((v.1*x.1+(v.2.1*x.2.1+v.2.2*x.2.2):ℕ):ℝ)/_
  simp [dotProduct,Fin.sum_univ_succ,scaled,ordin,coords,heightAt,val,Exact.read]
  ring

theorem levels_node {x : Node} (hx : x ∈ law.first :: law.rest) (k : Bool) (i : Idx) :
    Levels 1 x.loc (capLine k 1 x.loc) (mass (ordin x.q))
      (W ⬝ᵥ ordin x.north) (W ⬝ᵥ ordin x.south) (ordin x.north i) (ordin x.south i) := by
  have h := (of_decide_eq_true (List.all_eq_true.mp lawLevels x hx)) k i
  unfold ratLevels at h
  have g := levels_cast h
  simp only [capLine,apply_ite Rat.cast,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at g
  rw [sum_ordinates,W,cross_ordinates,cross_ordinates]
  exact g

theorem levels_mix {l z h q m n a b l' z' h' q' m' n' a' b' u v : ℝ}
    (hx : Levels l z h q m n a b) (hy : Levels l' z' h' q' m' n' a' b')
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Levels (u*l+v*l') (u*z+v*z') (u*h+v*h') (u*q+v*q') (u*m+v*m')
      (u*n+v*n') (u*a+v*a') (u*b+v*b') := by
  unfold Levels at hx hy ⊢
  obtain ⟨x₁,x₂,x₃,x₄,x₅⟩ := hx
  obtain ⟨y₁,y₂,y₃,y₄,y₅⟩ := hy
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left x₁ hu,mul_le_mul_of_nonneg_left y₁ hv]
  · linarith only [mul_le_mul_of_nonneg_left x₂ hu,mul_le_mul_of_nonneg_left y₂ hv]
  · linarith only [mul_le_mul_of_nonneg_left x₃ hu,mul_le_mul_of_nonneg_left y₃ hv]
  · linarith only [mul_le_mul_of_nonneg_left x₄ hu,mul_le_mul_of_nonneg_left y₄ hv]
  · linarith only [mul_le_mul_of_nonneg_left x₅ hu,mul_le_mul_of_nonneg_left y₅ hv]

#print axioms levels_node
end
end N18.Triple

