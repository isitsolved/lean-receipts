import N18.Triple.Laws
import N18.AngularArea

/-!
# Piecewise convex quadrature in the latitude coordinate

Only chords contained in a common linear piece of the density require
convexity. The mesh includes every slope change.
-/
namespace N18.Triple
open Quadrature Quadrature.Exact Radial MeasureTheory
noncomputable section

def OnPieces (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y x' y' u v t : ℝ, Clear law.rest x x' → x ≤ x' →
    0 ≤ x → 0 ≤ y → 0 ≤ y' → 0 ≤ u → 0 ≤ v → u+v=1 → 0 ≤ t → t ≤ u*y+v*y' →
    F (u*x+v*x') t ≤ u*F x y+v*F x' y'

def aligned (p : Pt) : List Pt → Prop
  | [] => True
  | q :: qs => Clear law.rest p.z q.z ∧ aligned q qs

def noJump (p : Point) : List Point → Bool
  | [] => true
  | q :: qs => law.rest.all (fun x => Nat.ble x.z p.1 || Nat.ble q.1 x.z) && noJump q qs

def Mesh.Valid (z : Mesh) :=
  z.start.1 = 0 ∧ Exact.check dim z.start z.more = true ∧ noJump z.start z.more = true

def Mesh.p (z : Mesh) := point dim z.start
def Mesh.ps (z : Mesh) := z.more.map (point dim)

theorem Mesh.covered {z : Mesh} (h : z.Valid) : cover z.p z.ps :=
  cover_sound (by decide) h.1 h.2.1

theorem aligned_of {x : Point} {xs : List Point} (h : noJump x xs = true) :
    aligned (point dim x) (xs.map (point dim)) := by
  induction xs generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    rw [noJump,Bool.and_eq_true] at h
    refine ⟨?_,ih h.2⟩
    intro v hv
    have e := List.all_eq_true.mp h.1 v hv
    change val v.z ≤ val x.1 ∨ val y.1 ≤ val v.z
    simpa only [Bool.or_eq_true,Nat.ble_eq, val_le] using e

theorem Mesh.aligned {z : Mesh} (h : z.Valid) : Triple.aligned z.p z.ps :=
  aligned_of h.2.2

theorem chord_segment {F : ℝ → ℝ → ℝ} (hF : OnPieces F)
    {p q : Pt} (h : p.Link q) (ha : Clear law.rest p.z q.z) (hn : 0 ≤ p.z)
    {x y : ℝ} (he : x^2+y^2 ≤ 1) (hy : 0 ≤ y) (hl : p.z ≤ x) (hr : x ≤ q.z) :
    F x y ≤ F p.z p.h + ((x-p.z)/(q.z-p.z))*(F q.z q.h - F p.z p.h) := by
  obtain ⟨u,v,hu,hv,h1,h2,h3⟩ := h.spans he hl hr
  have h4 := hF p.z p.h q.z q.h u v y ha h.1.le hn h.2.1 h.2.2.1 hu hv h1 hy h3
  have hv' : (x-p.z)/(q.z-p.z)=v := by
    rw [div_eq_iff (sub_pos.mpr h.1).ne']
    linarith only [h2,congrArg (· * p.z) h1]
  rw [h2] at h4
  rw [hv']
  linarith only [h4,congrArg (· * F p.z p.h) h1]

theorem changes_upper {F : ℝ → ℝ → ℝ} (hF : OnPieces F)
    {p : Pt} {s : List Pt} (hp : chain p s) (ha : aligned p s)
    {x y : ℝ} (he : x^2+y^2 ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ p.z) (hl : p.z ≤ x) :
    F x y ≤ F p.z p.h + Quadrature.changes F p s x := by
  induction s generalizing p with
  | nil =>
    have hw : p.z = 1 := hp.1
    have hx : x = p.z := by nlinarith [sq_nonneg y]
    have h0 : y = 0 := by rw [hx,hw] at he; nlinarith
    rw [hx,h0,Quadrature.changes,add_zero]
    have hc : Clear law.rest p.z p.z := fun _ _ => le_total _ _
    simpa using hF p.z p.h p.z p.h 1 0 0 hc le_rfl hz hp.2 hp.2 (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by simpa using (show 0 ≤ p.h from hp.2))
  | cons q s ih =>
    rw [Quadrature.changes,part,max_eq_left (sub_nonneg.mpr hl)]
    rcases le_total x q.z with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,changes_zero F hp.2 h,add_zero]
      exact chord_segment hF hp.1 ha.1 hz he hy hl h
    · rw [max_eq_left (sub_nonneg.mpr h),sub_sub_sub_cancel_left,
         div_self (sub_pos.mpr hp.1.1).ne',one_mul]
      linarith only [ih hp.2 ha.2 (hz.trans hp.1.1.le) h]

theorem latitude_upper (F : ℝ → ℝ → ℝ) (hF : OnPieces F)
    {z : Mesh} (hz : z.Valid) (g : E → ℝ) (hg : Integrable g)
    (hb : ∀ x, ∃ y : ℝ, |height x|^2+y^2 ≤ 1 ∧ 0 ≤ y ∧
      g x ≤ lengthMass x * F |height x| y) :
    ∫ x, g x ≤ 2 * total pole * area F z.p z.ps := by
  have hp := Mesh.covered hz
  obtain ⟨hi,he⟩ := changes_mean F hp.1.ge hp.2
  have ht : (∫ x, g x) ≤ ∫ x, lengthMass x * F z.p.z z.p.h +
      lengthMass x * Quadrature.changes F z.p z.ps |height x| := by
    apply integral_mono hg ((lengthMass_int.mul_const _).add hi)
    intro x
    obtain ⟨y,h1,h2,h3⟩ := hb x
    rw [Pi.add_apply,← mul_add]
    exact h3.trans (mul_le_mul_of_nonneg_left (changes_upper hF hp.2 (Mesh.aligned hz)
      h1 h2 hp.1.ge (hp.1.le.trans (abs_nonneg _))) (length_nonneg x))
  rw [integral_add (lengthMass_int.mul_const _) hi,integral_mul_const,meanLength,he,
    hp.1] at ht
  linarith only [ht]

#print axioms latitude_upper
end
end N18.Triple
