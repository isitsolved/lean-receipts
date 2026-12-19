import N18.Triple.Trapezoid
import N18.Triple.Parameters

/-! # The three components of the joint law -/
namespace N18.Triple
open Coupled Radial Quadrature
noncomputable section

abbrev Idx := Fin 3
abbrev R3 := Idx → ℝ

def coords (x : Vec) : Idx → ℕ := ![x.1,x.2.1,x.2.2]
def scaled (x : Vec) : R3 := fun i => val (coords x i)
def ordin (x : Vec) : R3 := fun i => heightAt (coords x i)
def W : R3 := scaled weights

def mass (v : R3) : ℝ := ∑ i, v i

def Box (v : R3) : Prop := ∀ i, 0 ≤ v i ∧ v i ≤ W i

theorem dot_const (x : R3) (b : ℝ) :
    x ⬝ᵥ (fun _ => b) = mass x * b := by simp [dotProduct,mass,Finset.sum_mul]

theorem mass_add (x y : R3) : mass (x+y) = mass x + mass y := by
  simp [mass,Finset.sum_add_distrib]
theorem mass_sub (x y : R3) : mass (x-y) = mass x - mass y := by
  simp [mass,Finset.sum_sub_distrib]
theorem mass_scale (a : ℝ) (x : R3) : mass (a • x) = a*mass x := by
  simp [mass,Finset.mul_sum]
theorem mass_W : mass W = 1 := by
  norm_num [mass,Fin.sum_univ_succ,W,scaled,coords,weights,val,Exact.read,dim]
theorem mass_box {v : R3} (h : Box v) : 0 ≤ mass v ∧ mass v ≤ 1 :=
  ⟨Finset.sum_nonneg (fun i _ => (h i).1),
    (Finset.sum_le_sum (fun i _ => (h i).2)).trans_eq mass_W⟩

theorem law_valid : law.Valid := by
  unfold Law.Valid
  decide +kernel

def ordinateAt (f : Node → Vec) (z : ℝ) : R3 :=
  fun i => law.atZ (fun x => ordin (f x) i) z

def vectorAt (f : Node → Vec) (L Z : ℝ) : R3 :=
  fun i => law.density (fun x => coords (f x) i) L Z

def Q (L Z : ℝ) := vectorAt Node.q L Z
def N (c L Z : ℝ) := vectorAt Node.north L Z + fun _ : Idx => (c-0.18)*Z
def S (c L Z : ℝ) := vectorAt Node.south L Z - fun _ : Idx => (c-0.18)*Z

theorem vector_scale (f : Node → Vec) {L z : ℝ} (hl : 0 ≤ L) (hz : 0 ≤ z) :
    vectorAt f L (L*z) = L • ordinateAt f z := by
  funext i
  exact Law.scale law_valid _ hl hz

theorem vector_unit (f : Node → Vec) {z : ℝ} (hz : 0 ≤ z) :
    vectorAt f 1 z = ordinateAt f z := by simpa using vector_scale f zero_le_one hz

theorem vector_at (f : Node → Vec) (x : E) :
    vectorAt f (lengthMass x) |charge pole x| = lengthMass x • ordinateAt f |height x| := by
  rw [pole_eq,abs_mul,abs_of_nonneg (length_nonneg x)]
  exact vector_scale _ (length_nonneg x) (abs_nonneg _)

theorem vector_line (f : Node → Vec) {l r u v : ℝ}
    (h : Clear law.rest l r) (hl : 0 ≤ l) (hr : l ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    ordinateAt f (u*l+v*r) = u • ordinateAt f l + v • ordinateAt f r := by
  funext i
  exact profile_line _ law_valid.2 h ((Law.start law_valid).le.trans hl) hr hu hv he

theorem vector_pair {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    ∃ x ∈ law.first::law.rest, ∃ y ∈ law.first::law.rest,
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ z=a*x.loc+b*y.loc ∧
      ∀ f, ordinateAt f z = a • ordin (f x) + b • ordin (f y) := by
  obtain ⟨x,hx,y,hy,a,b,ha,hb,hc,he,hf⟩ :=
    neighboring law_valid.2 ((Law.start law_valid).le.trans hz) hu
  exact ⟨x,hx,y,hy,a,b,ha,hb,hc,he,fun f => funext fun i => hf (fun t => ordin (f t) i)⟩

def integralOf (f : Node → Vec) (i : Idx) := law.mean (fun x => coords (f x) i)

theorem vector_mean (f : Node → Vec) (i : Idx) :
    Mean (fun L Z => vectorAt f L Z i) (integralOf f i) :=
  Law.average law_valid _

private def twiceArea (f : Node → Vec) (i : Idx) :=
  traps (fun x => coords (f x) i) law.first law.rest

theorem first_mean (i : Idx) : Mean (fun L Z => Q L Z i) (W i) := by
  have h : ∀ i : Idx, twiceArea Node.q i = 2*ordinates*coords weights i := by decide +kernel
  refine (vector_mean Node.q i).changeValue ?_
  change integralScale (twiceArea Node.q i) = val (coords weights i)
  rw [h]
  norm_num [integralScale,val,dim,ordinates,Exact.read]
  ring

theorem second_mean (i : Idx) : integralOf Node.north i + integralOf Node.south i = 1 := by
  have h : ∀ i : Idx, twiceArea Node.north i + twiceArea Node.south i = 2*ordinates*dim :=
    by decide +kernel
  change integralScale (twiceArea Node.north i) + integralScale (twiceArea Node.south i) = 1
  rw [integralScale,integralScale,← add_div,← Nat.cast_add,h]
  norm_num [dim,ordinates]

theorem north_mean (c : ℝ) (i : Idx) :
    Mean (fun L Z => N c L Z i) (integralOf Node.north i + (c-0.18)/2) := by
  exact ((vector_mean Node.north i).add (Mean.z.mul (c-0.18))).changeValue (by ring)

theorem south_mean (c : ℝ) (i : Idx) :
    Mean (fun L Z => S c L Z i) (integralOf Node.south i - (c-0.18)/2) := by
  exact ((vector_mean Node.south i).sub (Mean.z.mul (c-0.18))).changeValue (by ring)

theorem dot_mean {f : ℝ → ℝ → R3} {m : R3} (h : ∀ i, Mean (fun L Z => f L Z i) (m i))
    (v : R3) : Mean (fun L Z => v ⬝ᵥ f L Z) (v ⬝ᵥ m) := by
  simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact ((h 0).mul (v 0)).add (((h 1).mul (v 1)).add ((h 2).mul (v 2)))

#print axioms first_mean
#print axioms second_mean
end
end N18.Triple
