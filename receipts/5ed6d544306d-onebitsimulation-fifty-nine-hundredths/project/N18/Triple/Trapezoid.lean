import N18.Triple.Spline

/-! # Exact means of the nine columns in a law -/
namespace N18.Triple
open Coupled Radial Quadrature
noncomputable section

def slope (f : Node → ℝ) (x y : Node) := (f y - f x) / (y.loc - x.loc)

def changes (f : Node → ℝ) (x : Node) : List Node → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | y::ys, L, Z => slope f x y * (kink x.loc L Z - kink y.loc L Z) + changes f y ys L Z

def integralScale (a : ℕ) : ℝ := a / (2*(dim:ℝ)*ordinates)

def traps (f : Node → ℕ) (x : Node) : List Node → ℕ
  | [] => 0
  | y::ys => (y.z-x.z)*(f x+f y) + traps f y ys

def column (f : Node → ℕ) (x : Node) := heightAt (f x)

def Law.mean (j : Law) (f : Node → ℕ) := integralScale (traps f j.first j.rest)

def Law.density (j : Law) (f : Node → ℕ) (L Z : ℝ) :=
  column f j.first * L + changes (column f) j.first j.rest L Z

variable {x : Node} {s : List Node}

theorem changes_flat (f : Node → ℝ) (h : ordered x s = true) {z L : ℝ} (hl : 0 ≤ L)
    (hz : z ≤ x.loc) : changes f x s L (L*z) = 0 := by
  induction s generalizing x with
  | nil => rfl
  | cons y s ih =>
    have hy := hz.trans (order_cons h).1.le
    rw [changes,ih (order_cons h).2 hy,kink,kink,
      max_eq_right (sub_nonpos.mpr (by nlinarith : L*z ≤ x.loc*L)),
      max_eq_right (sub_nonpos.mpr (by nlinarith : L*z ≤ y.loc*L))]
    ring

theorem changes_profile (f : Node → ℝ) (h : ordered x s = true)
    {z L : ℝ} (hl : 0 ≤ L) (hz : x.loc ≤ z) :
    f x * L + changes f x s L (L*z) = L*profile f x s z := by
  induction s generalizing x with
  | nil => simp [changes,profile,mul_comm]
  | cons y s ih =>
    have ht := order_cons h
    have hd := sub_pos.mpr ht.1
    rcases le_total z y.loc with hy|hy
    · rw [changes,changes_flat f ht.2 hl hy,kink,kink,
        max_eq_left (sub_nonneg.mpr (by nlinarith : x.loc*L ≤ L*z)),
        max_eq_right (sub_nonpos.mpr (by nlinarith : L*z ≤ y.loc*L)),
        profile,if_pos hy,slope,segmentValue]
      field_simp
      ring
    · rw [changes,kink,kink,
        max_eq_left (sub_nonneg.mpr (by nlinarith : x.loc*L ≤ L*z)),
        max_eq_left (sub_nonneg.mpr (by nlinarith : y.loc*L ≤ L*z)),
        profile_next f h hy,← ih ht.2 hy,slope]
      field_simp
      ring

theorem Law.start {j : Law} (hj : j.Valid) : j.first.loc = 0 := by
  rw [Node.loc,hj.1,val_zero]

theorem Law.scale {j : Law} (hj : j.Valid) (f : Node → ℕ) {z L : ℝ}
    (hl : 0 ≤ L) (hz : 0 ≤ z) :
    j.density f L (L*z) = L*j.atZ (column f) z :=
  changes_profile _ hj.2 hl ((Law.start hj).le.trans hz)

theorem trap_step (f : Node → ℕ) {y : Node} (h : x.loc < y.loc) :
    integralScale (traps f x (y::s)) = integralScale (traps f y s) +
      (y.loc-x.loc)*(column f x+column f y)/2 := by
  have hz : x.z ≤ y.z := (val_lt.mp h).le
  simp only [traps,integralScale,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hz,
    column,heightAt,Node.loc,val,Exact.read]
  ring

theorem mean_changes (f : Node → ℕ) (h : ordered x s = true) :
    Mean (changes (column f) x s)
      (integralScale (traps f x s) - (1-x.loc)*column f x) := by
  induction s generalizing x with
  | nil =>
    simp only [traps,integralScale,last_node h,sub_self,zero_mul,Nat.cast_zero,zero_div]
    convert Mean.l.mul 0 using 1
    · funext L Z
      simp [changes]
    · ring
  | cons y s ih =>
    have ht := order_cons h
    have hd := sub_pos.mpr ht.1
    have h₁ := Mean.ramp x.loc x.pos (Node.bound h)
    have h₂ := Mean.ramp y.loc y.pos (Node.bound ht.2)
    refine (((h₁.sub h₂).mul (slope (column f) x y)).add (ih ht.2)).changeValue ?_
    rw [trap_step f ht.1,slope]
    field_simp
    ring

theorem Law.average {j : Law} (hj : j.Valid) (f : Node → ℕ) :
    Mean (j.density f) (j.mean f) := by
  refine ((Mean.l.mul (column f j.first)).add (mean_changes f hj.2)).changeValue ?_
  rw [Law.start hj,mean]
  ring

#print axioms Law.average
end
end N18.Triple
