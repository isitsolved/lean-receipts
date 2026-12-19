import N18.Triple.Raw
import N18.Coupled.Laws
import N18.ExactMesh

/-! # Linear interpolation along a latitude profile -/
namespace N18.Triple
open Quadrature Quadrature.Exact
noncomputable section

def val (i : ℕ) := Exact.read dim i
def heightAt (i : ℕ) := Exact.read ordinates i
def Node.loc (x : Node) := val x.z

theorem val_le {x y : ℕ} : val x ≤ val y ↔ x ≤ y := by
  rw [val,val,Exact.read,Exact.read,div_le_div_iff_of_pos_right (by norm_num [dim] : 0 < (dim:ℝ))]
  exact Nat.cast_le

theorem val_lt {x y : ℕ} : val x < val y ↔ x < y := by
  rw [← not_le,val_le,not_le]

theorem val_pos (x : ℕ) : 0 ≤ val x := read_nneg _ _
theorem val_dim : val dim = 1 := by norm_num [val,Exact.read,dim]
theorem val_zero : val 0 = 0 := by norm_num [val,Exact.read]
theorem val_add (x y : ℕ) : val (x+y) = val x + val y := by simp [val,Exact.read,add_div]
theorem val_sub (x y : ℕ) : val (x-y) = max (val x - val y) 0 := by
  rw [val,val,val,Exact.read,Exact.read,Exact.read,cast_sub,← sub_div]
  rw [← max_div_div_right (show (0:ℝ) ≤ dim by positivity),zero_div]

def ordered (x : Node) : List Node → Bool
  | [] => x.z == dim
  | y :: ys => decide (x.z < y.z) && ordered y ys

def Law.Valid (j : Law) := j.first.z = 0 ∧ ordered j.first j.rest = true

def segmentValue (f : Node → ℝ) (x y : Node) (z : ℝ) : ℝ :=
  (y.loc-z)/(y.loc-x.loc)*f x + (z-x.loc)/(y.loc-x.loc)*f y

def profile (f : Node → ℝ) (x : Node) : List Node → ℝ → ℝ
  | [], _ => f x
  | y :: ys, z => if z ≤ y.loc then segmentValue f x y z else profile f y ys z

def Law.atZ (j : Law) (f : Node → ℝ) (z : ℝ) := profile f j.first j.rest z

variable {x y : Node} {s : List Node}

theorem Node.pos (x : Node) : 0 ≤ x.loc := val_pos _

theorem order_cons (h : ordered x (y :: s) = true) :
    x.loc < y.loc ∧ ordered y s = true := by
  simpa only [ordered,Bool.and_eq_true,decide_eq_true_eq,Node.loc,val_lt] using h

theorem last_node (h : ordered x [] = true) : x.loc = 1 := by
  have e : x.z = dim := by simpa [ordered] using h
  rw [Node.loc,e,val_dim]

theorem Node.bound (h : ordered x s = true) : x.loc ≤ 1 := by
  induction s generalizing x with
  | nil => exact (last_node h).le
  | cons y s ih => exact (order_cons h).1.le.trans (ih (order_cons h).2)

theorem profile_here (f : Node → ℝ) (h : ordered x s = true) :
    profile f x s x.loc = f x := by
  cases s with
  | nil => rfl
  | cons y s =>
    have ht := (order_cons h).1
    rw [profile,if_pos ht.le,segmentValue,div_self (sub_pos.mpr ht).ne']
    simp

theorem profile_next (f : Node → ℝ) (h : ordered x (y::s) = true) {z : ℝ} (hz : y.loc ≤ z) :
    profile f x (y::s) z = profile f y s z := by
  rcases hz.eq_or_lt with rfl|hz
  · have ht := order_cons h
    rw [profile,if_pos le_rfl,segmentValue,div_self (sub_pos.mpr ht.1).ne',profile_here f ht.2]
    simp
  · rw [profile,if_neg (not_le.mpr hz)]

/-- A point anywhere on the profile is a common mixture of two data
points. The same two weights work for every column of the law. -/
theorem neighboring (h : ordered x s = true) {z : ℝ} (hx : x.loc ≤ z) (hz : z ≤ 1) :
    ∃ a ∈ x::s, ∃ b ∈ x::s, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
      z = u*a.loc+v*b.loc ∧ ∀ f, profile f x s z = u*f a+v*f b := by
  induction s generalizing x with
  | nil =>
    have he : z = x.loc := le_antisymm (hz.trans (last_node h).ge) hx
    exact ⟨x,by simp,x,by simp,1,0,zero_le_one,le_rfl,by norm_num,
      by simpa using he,fun f => by simp [profile]⟩
  | cons y s ih =>
    obtain ⟨hlt,hys⟩ := order_cons h
    rcases le_total z y.loc with hy|hy
    · have hd := sub_pos.mpr hlt
      refine ⟨x,by simp,y,by simp,(y.loc-z)/(y.loc-x.loc),(z-x.loc)/(y.loc-x.loc),
        div_nonneg (sub_nonneg.mpr hy) hd.le,div_nonneg (sub_nonneg.mpr hx) hd.le,?_,?_,?_⟩
      · field_simp
        ring
      · field_simp
        ring
      · intro f
        rw [profile,if_pos hy]
        rfl
    · obtain ⟨a,ha,b,hb,u,v,hu,hv,he,he',hf⟩ := ih hys hy
      exact ⟨a,List.mem_cons_of_mem x ha,b,List.mem_cons_of_mem x hb,u,v,hu,hv,he,he',
        fun f => (profile_next f h hy).trans (hf f)⟩

def Clear (s : List Node) (l r : ℝ) := ∀ x ∈ s, x.loc ≤ l ∨ r ≤ x.loc

theorem profile_line (f : Node → ℝ) (h : ordered x s = true)
    {l r u v : ℝ} (hclear : Clear s l r) (hl : x.loc ≤ l) (hr : l ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    profile f x s (u*l+v*r) = u*profile f x s l + v*profile f x s r := by
  induction s generalizing x with
  | nil =>
    simp only [profile]
    linear_combination -(f x)*he
  | cons y s ih =>
    have ht := order_cons h
    rcases hclear y List.mem_cons_self with hy|hy
    · have hm : y.loc ≤ u*l+v*r := by
        nlinarith only [hy,mul_le_mul_of_nonneg_left hr hv,congrArg (· * l) he]
      rw [profile_next f h hy,profile_next f h (hy.trans hr),profile_next f h hm]
      exact ih ht.2 (fun z hz => hclear z (List.mem_cons_of_mem _ hz)) hy
    · have hm : u*l+v*r ≤ y.loc := by
        nlinarith only [hy,mul_le_mul_of_nonneg_left hr hu,congrArg (· * r) he]
      rw [profile,if_pos hm,profile,if_pos (hr.trans hy),profile,if_pos hy]
      unfold segmentValue
      have hd := sub_pos.mpr ht.1
      field_simp
      linear_combination (x.loc*f y-y.loc*f x)*he

#print axioms profile_line
end
end N18.Triple

