import Mathlib.Tactic
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace HuberDisk
open Set MeasureTheory

abbrev Plane := ℝ × ℝ

/-- Grid points in a closed Euclidean disk of radius R. -/
def latticeDisk (c : Plane) (R : ℝ) : Set Plane :=
  {p | ∃ x y : ℤ, p = ((x:ℝ),(y:ℝ)) ∧ (x-c.1)^2+(y-c.2)^2 ≤ R^2}

/-- The convex hull of all candidate vertices maximizes the area. -/
noncomputable def hullArea (c : Plane) (R : ℝ) : ENNReal :=
  volume (convexHull ℝ (latticeDisk c R))

/-- Integer endpoints and upper heights on a vertical strip. Lower heights
are given by reflection through the horizontal line y=h/2. -/
structure Strip where
  a : ℤ
  b : ℤ
  u : ℤ
  v : ℤ
deriving Inhabited, DecidableEq

def centerStrip : Fin 10 → Strip :=
  ![⟨-8,-7,0,3⟩, ⟨-7,-6,3,5⟩, ⟨-6,-5,5,6⟩, ⟨-5,-3,6,7⟩, ⟨-3,0,7,8⟩,
    ⟨0,3,8,7⟩, ⟨3,5,7,6⟩, ⟨5,6,6,5⟩, ⟨6,7,5,3⟩, ⟨7,8,3,0⟩]

def shiftedStrip : Fin 7 → Strip :=
  ![⟨-7,-6,3,5⟩, ⟨-6,-4,5,7⟩, ⟨-4,-2,7,8⟩, ⟨-2,3,8,8⟩,
    ⟨3,5,8,7⟩, ⟨5,7,7,5⟩, ⟨7,8,5,3⟩]

def aboveLine (s : Strip) (x y : ℤ) : Prop :=
  (s.b-s.a)*y ≤ (s.b-x)*s.u+(x-s.a)*s.v

instance (s : Strip) (x y : ℤ) : Decidable (aboveLine s x y) := by
  unfold aboveLine
  infer_instance

def inEnvelope (p : Plane) : Prop :=
  (-8:ℝ) ≤ p.1 ∧ p.1 ≤ 8 ∧ ∀ i : Fin 10,
  let s := centerStrip i
  ((s.b:ℝ)-s.a)*p.2 ≤ (s.b-p.1)*s.u+(p.1-s.a)*s.v ∧
  ((s.b:ℝ)-s.a)*(-p.2) ≤ (s.b-p.1)*s.u+(p.1-s.a)*s.v

private theorem integer_support :
    ∀ i j : Fin 17, ∀ t : Fin 10,
    let x := (i:ℤ)-8
    let y := (j:ℤ)-8
    x^2+y^2 ≤ 64 → aboveLine (centerStrip t) x y ∧ aboveLine (centerStrip t) x (-y) := by
  decide +kernel

theorem disk_envelope : latticeDisk (0,0) 8 ⊆ {p | inEnvelope p} := by
  rintro p ⟨x,y,rfl,hd⟩
  norm_num at hd
  have hxy : x^2 + y^2 ≤ (64:ℤ) := by exact_mod_cast hd
  have hx : -8 ≤ x ∧ x ≤ 8 := by constructor <;> nlinarith [sq_nonneg y]
  have hy : -8 ≤ y ∧ y ≤ 8 := by constructor <;> nlinarith [sq_nonneg x]
  change inEnvelope ((x:ℝ),(y:ℝ))
  unfold inEnvelope
  dsimp only
  refine ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2, fun t => ?_⟩
  let i : Fin 17 := ⟨(x+8).toNat, by omega⟩
  let j : Fin 17 := ⟨(y+8).toNat, by omega⟩
  have h₁ : (i:ℤ)-8 = x := by dsimp [i]; omega
  have h₂ : (j:ℤ)-8 = y := by dsimp [j]; omega
  have h := integer_support i j t
  dsimp only at h
  rw [h₁,h₂] at h
  obtain ⟨ha,hb⟩ := h hxy
  unfold aboveLine at ha hb
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private theorem envelope_convex : Convex ℝ {p | inEnvelope p} := by
  rintro p ⟨hl,hr,hp⟩ q ⟨hl',hr',hq⟩ a b ha hb hab
  change inEnvelope (a • p+b • q)
  refine ⟨?_,?_,?_⟩
  · change -8 ≤ a*p.1+b*q.1
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hl),mul_nonneg hb (sub_nonneg.mpr hl')]
  · change a*p.1+b*q.1 ≤ 8
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hr),mul_nonneg hb (sub_nonneg.mpr hr')]
  · intro t
    have ⟨p₁,p₂⟩ := hp t
    have ⟨q₁,q₂⟩ := hq t
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    constructor
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr p₁),mul_nonneg hb (sub_nonneg.mpr q₁),
        congrArg (fun z : ℝ => z*((centerStrip t).b*(centerStrip t).u-(centerStrip t).a*(centerStrip t).v)) hab]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr p₂),mul_nonneg hb (sub_nonneg.mpr q₂),
        congrArg (fun z : ℝ => z*((centerStrip t).b*(centerStrip t).u-(centerStrip t).a*(centerStrip t).v)) hab]

theorem hull_envelope : convexHull ℝ (latticeDisk (0,0) 8) ⊆ {p | inEnvelope p} :=
  convexHull_min disk_envelope envelope_convex

private theorem shifted_corners :
    ∀ i : Fin 7, ∀ a b : Bool,
      let s := shiftedStrip i
      let x := if a then s.a else s.b
      let t := if a then s.u else s.v
      let y := if b then t else 1-t
      (2*x-1)^2 + (2*y-1)^2 ≤ 256 := by decide +kernel

theorem corners_mem (i : Fin 7) (a b : Bool) :
    let s := shiftedStrip i
    let x := if a then s.a else s.b
    let t := if a then s.u else s.v
    let y := if b then t else 1-t
    ((x:ℝ),(y:ℝ)) ∈ latticeDisk (1/2,1/2) 8 := by
  dsimp only
  let s := shiftedStrip i
  let x := if a then s.a else s.b
  let t := if a then s.u else s.v
  let y := if b then t else 1-t
  refine ⟨x,y,rfl,?_⟩
  have hh : (2*(x:ℝ)-1)^2 + (2*(y:ℝ)-1)^2 ≤ 256 := by exact_mod_cast shifted_corners i a b
  change ((x:ℝ)-1/2)^2 + ((y:ℝ)-1/2)^2 ≤ 8^2
  linarith

end HuberDisk
