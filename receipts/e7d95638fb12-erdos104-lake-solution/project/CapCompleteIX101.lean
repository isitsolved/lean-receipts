import CapOrder101

/- Completeness supplies the square-root and Archimedean hypotheses. -/
namespace CapProjectionIX101
open Lean.Grind Classical
open CapWide101 (Accumulates)
open CapOrder101 (Complete)
open CapRank101 (PositiveRoots)
open CapLabels101 (slack)
noncomputable section
set_option maxHeartbeats 2000000
variable {R : Type} [Field R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)

private theorem cancel_pos_complete {x y z : R} (hx : 0<x) (h : x*y ≤ x*z) : y ≤ z := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_lt_mul_of_pos_left (by grind : z<y) hx
  grind


theorem complete_accumulates (hc : Complete R) : Accumulates R := by
  intro a ha
  apply Classical.byContradiction; intro h
  let P : R → Prop := fun x => ∃ n, x=slack a n
  have bd : ∀ x, P x → x≤1 := by
    rintro x ⟨n,rfl⟩
    have hh : ¬1≤slack a n := fun ht => h ⟨n,ht⟩
    grind
  obtain ⟨s,upper,least⟩ := hc P ⟨_,0,rfl⟩ ⟨1,bd⟩
  have ub : ∀ x, P x → x≤s-a := by
    rintro x ⟨n,rfl⟩
    have hu := upper _ ⟨n+1,rfl⟩
    change slack a n+a≤s at hu
    grind
  have := least (s-a) ub
  grind

theorem complete_roots (hc : Complete R) : PositiveRoots R := by
  intro x hx
  let P : R → Prop := fun y => 0≤y ∧ y*y≤x
  have zero : P 0 := ⟨by grind,by grind⟩
  have bd : ∀ y, P y → y≤x+1 := by
    rintro y ⟨hy,hy'⟩
    by_cases ht : y≤1
    · grind
    have := mul_le_mul_of_nonneg_left (show 1≤y by grind) hy
    grind
  obtain ⟨s,upper,least⟩ := hc P ⟨0,zero⟩ ⟨x+1,bd⟩
  have hs := upper 0 zero
  refine ⟨s,hs,?_⟩
  have lo : x≤s*s := by
    apply Classical.byContradiction; intro hn
    let m := 2*s+x+1
    have hm : 0<m := by unfold m; grind
    let u := (x-s*s)/m
    have he : m*u=x-s*s := by
      have := Field.div_mul_cancel (x:=x-s*s) (show m≠0 by grind)
      unfold u; grind
    have hu : 0<u := by
      apply Classical.byContradiction; intro h'
      have := mul_le_mul_of_nonneg_left (show u≤0 by grind) (show 0≤m by grind)
      grind
    have hw : u≤1 := by
      apply cancel_pos_complete hm
      have := OrderedRing.sq_nonneg (a:=s)
      rw [he]
      unfold m
      grind
    have ha := mul_le_mul_of_nonneg_left hw (show 0≤u by grind)
    have hx' := mul_nonneg hx (show 0≤u by grind)
    have hu' : (s+u)*(s+u)≤x := by
      unfold m at he
      grind
    have := upper (s+u) ⟨by grind,hu'⟩
    grind
  have hi : s*s≤x := by
    apply Classical.byContradiction; intro hn
    have hp : 0<s := by
      apply Classical.byContradiction; intro hs'
      have h₀ : s=0 := by grind
      rw [h₀] at hn
      grind
    let u := (s*s-x)/(2*s)
    have he : 2*s*u=s*s-x := by
      have := Field.div_mul_cancel (x:=s*s-x) (show 2*s≠0 by grind)
      unfold u; grind
    have hu : 0<u := by
      apply Classical.byContradiction; intro h'
      have := mul_le_mul_of_nonneg_left (show u≤0 by grind) hs
      grind
    have hu' : x<(s-u)*(s-u) := by
      have := mul_pos hu hu
      grind
    have ub : ∀ y, P y → y≤s-u := by
      rintro y ⟨hy,hy'⟩
      have hz : u≤s := by
        apply cancel_pos_complete hp
        have := OrderedRing.sq_nonneg (a:=s)
        grind
      apply Classical.byContradiction; intro hn'
      have := mul_le_mul_of_nonneg_left (show s-u≤y by grind) (show 0≤s-u by grind)
      have := mul_le_mul_of_nonneg_right (show s-u≤y by grind) hy
      grind
    have := least _ ub
    grind
  grind

end
end CapProjectionIX101
#print axioms CapProjectionIX101.complete_accumulates
#print axioms CapProjectionIX101.complete_roots
