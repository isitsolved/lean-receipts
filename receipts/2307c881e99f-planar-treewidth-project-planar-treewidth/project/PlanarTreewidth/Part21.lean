import PlanarTreewidth.Part20

/-!
# Directed words in a plane map
-/

set_option linter.unusedSectionVars false

-- Planar.FilterSubdivide
section
/-!
# Subdividing each edge once

Both new darts that traverse the old dart d carry its name. The
first leaves the original vertex and the second leaves the midpoint.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

abbrev Half (D : Type) := D × Bool
abbrev site (d : D) : Half D := (d,false)
abbrev mid (d : D) : Half D := (d,true)

def vertex (σ τ : Perm D) : Perm (Half D) where
  toFun p := if p.2 then mid (τ p.1) else site (σ p.1)
  invFun p := if p.2 then mid (τ⁻¹ p.1) else site (σ⁻¹ p.1)
  left_inv := by rintro ⟨d,_|_⟩ <;> simp [site,mid,perm_inv_apply_self]
  right_inv := by rintro ⟨d,_|_⟩ <;> simp [site,mid,perm_apply_inv_self]

def edge (τ : Perm D) : Perm (Half D) where
  toFun p := (τ p.1,!p.2)
  invFun p := (τ⁻¹ p.1,!p.2)
  left_inv := by rintro ⟨d,b⟩; simp [perm_inv_apply_self]
  right_inv := by rintro ⟨d,b⟩; simp [perm_apply_inv_self]

@[simp] theorem vertex_site (σ τ : Perm D) (d : D) : vertex σ τ (site d) = site (σ d) := rfl
@[simp] theorem vertex_mid (σ τ : Perm D) (d : D) : vertex σ τ (mid d) = mid (τ d) := rfl
@[simp] theorem edge_site (τ : Perm D) (d : D) : edge τ (site d) = mid (τ d) := rfl
@[simp] theorem edge_mid (τ : Perm D) (d : D) : edge τ (mid d) = site (τ d) := rfl

theorem edge_inv (hi : Function.Involutive τ) : Function.Involutive (edge τ) := by
  rintro ⟨d,b⟩
  change (τ (τ d), !(!b)) = (d,b)
  rw [hi,Bool.not_not]

variable (σ τ : Perm D)

def oldName (p : Half D) : Quotient (orb σ) ⊕ Quotient (orb τ) :=
  if p.2 then .inr (Quotient.mk _ p.1) else .inl (Quotient.mk _ p.1)

theorem orb_half (a b : Half D) : orb (vertex σ τ) a b ↔ oldName σ τ a = oldName σ τ b := by
  constructor
  · refine orb_const ?_ a b
    rintro ⟨x,_|_⟩
    · exact congrArg Sum.inl (Quotient.sound (orb_apply σ x))
    exact congrArg Sum.inr (Quotient.sound (orb_apply τ x))
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;>
    simp only [oldName,Bool.false_eq_true,if_false,if_true,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,false_implies]
  · exact fun h => orb_le (t := Setoid.comap site (orb (vertex σ τ)))
      (fun x => orb_apply _ (site x)) _ _ (Quotient.exact h)
  exact fun h => orb_le (t := Setoid.comap mid (orb (vertex σ τ)))
    (fun x => orb_apply _ (mid x)) _ _ (Quotient.exact h)

theorem vertex_count [Fintype D] : cyc (vertex σ τ) = cyc σ + cyc τ := by
  have hs : Function.Surjective (oldName σ τ) := by
    rintro (q|q)
    · exact ⟨site q.out,congrArg Sum.inl (Quotient.out_eq q)⟩
    exact ⟨mid q.out,congrArg Sum.inr (Quotient.out_eq q)⟩
  exact (count_labels _ hs (orb_half σ τ)).trans Nat.card_sum

variable {τ}

theorem edge_count [Fintype D] (hi : Function.Involutive τ) :
    cyc (edge τ) = Fintype.card D := by
  let f := fun p : Half D => if p.2 then τ p.1 else p.1
  rw [← Nat.card_eq_fintype_card]
  refine cyc_labels f (fun d => ⟨site d,rfl⟩) ?_ ?_
  · rintro ⟨d,_|_⟩
    · exact hi d
    rfl
  · have hh (p : Half D) : orb (edge τ) (site (f p)) p := by
      rcases p with ⟨x,_|_⟩
      · exact (orb _).refl _
      exact orb_apply _ (mid x)
    intro a b he
    have hc := hh a
    rw [he] at hc
    exact (orb _).trans ((orb _).symm hc) (hh b)

end Planar.Sweep.Strip
end

-- Planar.FilterSubPlane
section
/-!
# A subdivision keeps all faces and components
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable (σ : Perm D) (hi : Function.Involutive τ)
include hi

theorem walk_site (d : D) : (vertex σ τ * edge τ) (site d) = mid d := by
  rw [Perm.mul_apply,edge_site,vertex_mid,hi]

omit hi in
theorem walk_mid (d : D) : (vertex σ τ * edge τ) (mid d) = site ((σ * τ) d) := rfl

theorem orb_projection (a b : Half D) :
    orb (vertex σ τ * edge τ) a b ↔ orb (σ * τ) a.1 b.1 := by
  let R := orb (vertex σ τ * edge τ)
  have link (d) : R (mid d) (site d) := by
    rw [← walk_site σ hi d]
    exact orb_apply _ _
  constructor
  · refine orb_le (t := Setoid.comap Prod.fst (orb (σ * τ)))
      (g := vertex σ τ * edge τ) ?_ a b
    rintro ⟨d,_|_⟩
    · change orb (σ * τ) ((vertex σ τ * edge τ) (site d)).1 d
      rw [walk_site σ hi]
    exact orb_apply _ d
  intro h
  have hh (p : Half D) : R p (site p.1) := by
    rcases p with ⟨x,_|_⟩
    · exact R.refl _
    exact link x
  have he : R (site a.1) (site b.1) :=
    orb_le (t := Setoid.comap site R)
      (fun x => R.trans (orb_apply _ (mid x)) (link x)) _ _ h
  exact R.trans (hh a) (R.trans he (R.symm (hh b)))

theorem face_count : cyc (vertex σ τ * edge τ) = cyc (σ * τ) :=
  count_labels (fun p : Half D => Quotient.mk (orb (σ * τ)) p.1)
    (fun q => ⟨site q.out,Quotient.out_eq _⟩)
    (fun a b => (orb_projection σ hi a b).trans ⟨Quotient.sound,Quotient.exact⟩)

theorem conn_count : comps (vertex σ τ) (edge τ) = comps σ τ := by
  let f (p : Half D) := Quotient.mk (conn σ τ) p.1
  let R := conn (vertex σ τ) (edge τ)
  have hh (p : Half D) : R (site p.1) p := by
    rcases p with ⟨x,_|_⟩
    · exact R.refl _
    have hv := vert_in_conn (vertex σ τ) (edge τ) (mid (τ x))
    rw [vertex_mid,hi] at hv
    exact R.symm (R.trans hv (edge_in_conn _ _ (site x)))
  apply conn_labels f
  · exact fun q => ⟨site q.out,Quotient.out_eq _⟩
  · rintro ⟨x,_|_⟩
    · exact Quotient.sound (vert_in_conn _ _ _)
    exact Quotient.sound (edge_in_conn _ _ _)
  · exact fun _ => Quotient.sound (edge_in_conn _ _ _)
  · intro a b he
    have hc : conn σ τ a.1 b.1 := Quotient.exact he
    have h : R (site a.1) (site b.1) := by
      refine closure_orbit_le (t := Setoid.comap site R) ?_ _ _ hc
      rintro g (rfl|rfl) d
      · exact vert_in_conn _ _ (site d)
      exact R.trans (hh (mid (g d))) (edge_in_conn _ _ (site d))
    exact R.trans (R.symm (hh a)) (R.trans h (hh b))

theorem subdivide [Fintype D] (hf : Flat σ τ) : Flat (vertex σ τ) (edge τ) := by
  unfold Flat at *
  rw [vertex_count,edge_count hi,face_count σ hi,conn_count σ hi]
  change _ = Fintype.card (D × Bool) + _
  rw [Fintype.card_prod,Fintype.card_bool]
  omega

end Planar.Sweep.Strip
end

-- Planar.FilterCuts
section
/-!
# Drawing primary spokes at the changes of side

The Boolean predicate lives on corners, so adjacent faces need not make
the same cuts. We release an outgoing half-edge only if both incident
faces make that cut and agree on the side of each endpoint.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

structure Cuts (σ τ : Perm D) where
  inv : Function.Involutive τ
  near : D → Prop
  release : D → Prop
  leaves : ∀ d, release d → near d ∧ ¬ near ((σ * τ) d) ∧ ¬ near (τ d) ∧ near (σ d)

abbrev Tip (D : Type) := Slot (Half D)
abbrev arm (σ τ : Perm D) := around (vertex σ τ) (edge τ)
abbrev base (d : D) : Tip D := old (site d)
abbrev pivot (d : D) : Tip D := old (mid d)

namespace Cuts

variable (c : Cuts σ τ) {d e : D}

def gap (d : D) := ¬ (c.near d ↔ c.near ((σ * τ) d))

def keep : Set (Tip D) :=
  {z | match z.2 with
    | none => if z.1.2 then ¬ c.release (τ z.1.1) else ¬ c.release z.1.1
    | some _ => z.1.2 = true ∧ c.gap z.1.1}

theorem stable : Interface.Stable (turn (edge τ)) c.keep := by
  rintro ⟨⟨d,_|_⟩,_|(_|_)⟩
  · change (¬ c.release (τ (τ d))) ↔ ¬ c.release d
    rw [c.inv]
  all_goals exact Iff.rfl

noncomputable def cross : Perm (Tip D) :=
  Interface.keep (Stellation.turn_inv (edge_inv c.inv)) c.stable

noncomputable abbrev tour := arm σ τ * c.cross

theorem inv_cross : Function.Involutive c.cross :=
  Interface.keep_inv _ _

theorem flat [Fintype D] (hp : Flat σ τ) : Flat (arm σ τ) c.cross :=
  Interface.keep_flat (Stellation.flat _ _ (subdivide σ c.inv hp)) _ _

theorem fixed {a : Tip D} (h : a ∉ c.keep) : c.cross a = a :=
  Interface.keep_ne _ _ h

theorem kept {a : Tip D} (h : a ∈ c.keep) : c.cross a = turn (edge τ) a :=
  Interface.keep_eq _ _ h

theorem base_kept (h : ¬ c.release d) : c.cross (base d) = pivot (τ d) := c.kept h

theorem pivot_kept (h : ¬ c.release (τ d)) : c.cross (pivot d) = base (τ d) := c.kept h

theorem mid_kept (h : c.gap d) : c.cross (spoke (mid d)) = ray (mid d) :=
  c.kept ⟨rfl,h⟩

theorem mid_back (h : c.gap d) : c.cross (ray (mid d)) = spoke (mid d) :=
  c.kept ⟨rfl,h⟩

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterWalk
section
/-!
# Local steps in the face walk after releasing the indicated halves
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Cuts
variable (c : Cuts σ τ) {d e : D}

theorem tour_base (h : ¬ c.release d) : c.tour (base d) = spoke (mid d) := by
  rw [tour,Perm.mul_apply,c.base_kept h]
  change spoke (mid (τ (τ d))) = _
  rw [c.inv]

theorem tour_base_open (h : c.release d) : c.tour (base d) = spoke (site (σ d)) := by
  rw [tour,Perm.mul_apply,c.fixed (a := base d) (not_not.mpr h)]
  rfl

theorem tour_pivot (h : ¬ c.release (τ d)) :
    c.tour (pivot d) = spoke (site ((σ * τ) d)) := by
  rw [tour,Perm.mul_apply,c.pivot_kept h]
  rfl

theorem tour_pivot_open (h : c.release (τ d)) : c.tour (pivot d) = spoke (mid (τ d)) := by
  rw [tour,Perm.mul_apply,c.fixed (a := pivot d) (not_not.mpr h)]
  rfl

theorem tour_site (d : D) : c.tour (spoke (site d)) = base d := by
  rw [tour,Perm.mul_apply,c.fixed (a := spoke (site d)) (fun h => Bool.false_ne_true h.1)]
  rfl

theorem tour_mid (h : ¬ c.gap d) : c.tour (spoke (mid d)) = pivot d := by
  rw [tour,Perm.mul_apply,c.fixed (a := spoke (mid d)) (fun hh => h hh.2)]
  rfl

include c in
theorem ray_mid (d : D) :
    arm σ τ (ray (mid d)) = ray (site d) := by
  change ray ((vertex σ τ * edge τ)⁻¹ (mid d)) = _
  rw [← walk_site σ c.inv d,perm_inv_apply_self]

theorem tour_out (h : c.gap d) : c.tour (spoke (mid d)) = ray (site d) := by
  rw [tour,Perm.mul_apply,c.mid_kept h,c.ray_mid]

theorem tour_back (h : c.gap d) : c.tour (ray (mid d)) = pivot d := by
  rw [tour,Perm.mul_apply,c.mid_back h]
  rfl

theorem tour_unset (h : ¬ c.gap d) : c.tour (ray (mid d)) = ray (site d) := by
  rw [tour,Perm.mul_apply,c.fixed (a := ray (mid d)) (fun hh => h hh.2),c.ray_mid]

theorem tour_in (d : D) : c.tour (ray (site ((σ * τ) d))) = ray (mid d) := by
  rw [tour,Perm.mul_apply,c.fixed (a := ray (site ((σ * τ) d))) (fun h => Bool.false_ne_true h.1)]
  change ray ((vertex σ τ * edge τ)⁻¹ (site ((σ * τ) d))) = _
  rw [← walk_mid σ d,perm_inv_apply_self]

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterSectors
section
/-!
# Which original corners can share a secondary face

Any function constant along an uncut rim interval and across released
halves is constant on a whole secondary face.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Cuts
variable (c : Cuts σ τ) {d e : D}

noncomputable abbrev Region := Quotient (orb c.tour)
noncomputable abbrev region (a : Tip D) : c.Region := Quotient.mk _ a
noncomputable abbrev corner (d : D) : c.Region := c.region (base d)

def projection (σ τ : Perm D) (p : Tip D) : D :=
  if p.1.2 && p.2 != some false then (σ * τ) p.1.1 else p.1.1

theorem tour_projects (f : D → V) (hf : ∀ a, ¬ c.gap a → f a = f ((σ * τ) a))
    (hr : ∀ a, c.release a → f a = f (σ a)) (p : Tip D) :
    f (projection σ τ (c.tour p)) = f (projection σ τ p) := by
  rcases p with ⟨⟨a,_|_⟩,_|(_|_)⟩
  · change f (projection σ τ (c.tour (base a))) = f a
    by_cases h : c.release a
    · rw [c.tour_base_open h]
      exact (hr _ h).symm
    rw [c.tour_base h]
    rfl
  · change f (projection σ τ (c.tour (spoke (site a)))) = f a
    rw [c.tour_site]
    rfl
  · obtain ⟨d,rfl⟩ := (σ * τ).surjective a
    change f (projection σ τ (c.tour (ray (site ((σ * τ) d))))) = f ((σ * τ) d)
    rw [c.tour_in]
    rfl
  · change f (projection σ τ (c.tour (pivot a))) = f ((σ * τ) a)
    by_cases h : c.release (τ a)
    · rw [c.tour_pivot_open h]
      exact hr _ h
    rw [c.tour_pivot h]
    rfl
  · change f (projection σ τ (c.tour (spoke (mid a)))) = f a
    by_cases h : c.gap a
    · rw [c.tour_out h]
      rfl
    rw [c.tour_mid h]
    exact (hf _ h).symm
  · change f (projection σ τ (c.tour (ray (mid a)))) = f ((σ * τ) a)
    by_cases h : c.gap a
    · rw [c.tour_back h]
      rfl
    rw [c.tour_unset h]
    exact hf _ h

theorem same (f : D → V) (hf : ∀ a, ¬ c.gap a → f a = f ((σ * τ) a))
    (hr : ∀ a, c.release a → f a = f (σ a)) (h : c.corner d = c.corner e) :
    f d = f e :=
  orb_const (f := f ∘ projection σ τ) (c.tour_projects f hf hr)
    (base d) (base e) (Quotient.exact h)

theorem side (h : c.corner d = c.corner e) : c.near d ↔ c.near e :=
  Iff.of_eq (c.same c.near (fun _ ha => propext (not_not.mp ha))
    (fun _ ha => propext (iff_of_true (c.leaves _ ha).1 (c.leaves _ ha).2.2.2)) h)

theorem original (h : c.corner d = c.corner e) (hn : ¬ c.near d) : orb (σ * τ) d e := by
  let f : D → Option (Quotient (orb (σ * τ))) :=
    fun a => if c.near a then none else some (Quotient.mk _ a)
  have hc : ∀ a, ¬ c.gap a → f a = f ((σ * τ) a) := by
    intro a ha
    unfold f
    rw [← propext (show c.near a ↔ c.near ((σ * τ) a) from not_not.mp ha),
      show Quotient.mk (orb (σ * τ)) ((σ * τ) a) = Quotient.mk _ a from
        Quotient.sound (orb_apply _ _)]
  have he := c.same f hc (fun a ha => by
    simp [f,(c.leaves a ha).1,(c.leaves a ha).2.2.2]) h
  simp only [f,if_neg hn,if_neg (mt (c.side h).mpr hn),Option.some.injEq] at he
  exact Quotient.exact he

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterSectorStep
section
/-!
# Equality of the secondary faces along a rim

The new center on the old side has a contact with the primary center
at either end of the rim interval.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Cuts
variable (c : Cuts σ τ) {d e : D}

theorem outgoing (h : c.release d) : c.gap d :=
  fun he => (c.leaves d h).2.1 (he.mp (c.leaves d h).1)

theorem incoming (h : c.release (τ d)) :
    ¬ c.near d ∧ c.near ((σ * τ) d) := by
  obtain ⟨_,_,hn,ha⟩ := c.leaves (τ d) h
  rw [c.inv] at hn
  exact ⟨hn,ha⟩

theorem incoming_gap (h : c.release (τ d)) : c.gap d :=
  fun he => (c.incoming h).1 (he.mpr (c.incoming h).2)

theorem next_eq (x : Tip D) : c.region (c.tour x) = c.region x :=
  Quotient.sound (orb_apply _ _)

theorem touch (d : D) : c.region (spoke (site d)) = c.corner d := by
  have he := c.next_eq (spoke (site d))
  rw [c.tour_site] at he
  exact he.symm

theorem across (h : c.release d) : c.corner d = c.corner (σ d) := by
  have he := c.next_eq (base d)
  rw [c.tour_base_open h,c.touch] at he
  exact he.symm

theorem front (h : ¬ c.release d) : c.region (spoke (mid d)) = c.corner d := by
  have he := c.next_eq (base d)
  rw [c.tour_base h] at he
  exact he

theorem behind (h : ¬ c.release (τ d)) : c.region (pivot d) = c.corner ((σ * τ) d) := by
  have he := c.next_eq (pivot d)
  rw [c.tour_pivot h,c.touch] at he
  exact he.symm

theorem along (h : ¬ c.gap d) : c.corner d = c.corner ((σ * τ) d) := by
  have he := c.next_eq (spoke (mid d))
  rw [c.tour_mid h,c.front (mt (c.outgoing (d := d)) h),
    c.behind (mt (c.incoming_gap (d := d)) h)] at he
  exact he.symm

theorem end_contact (h : c.gap d) (hn : ¬ c.near d) :
    c.region (ray (site d)) = c.corner d := by
  have he := c.next_eq (spoke (mid d))
  rw [c.tour_out h,c.front (fun ha => hn (c.leaves d ha).1)] at he
  exact he

theorem start_contact (h : c.gap d) (hn : c.near d) :
    c.region (ray (mid d)) = c.corner ((σ * τ) d) := by
  have he := c.next_eq (ray (mid d))
  rw [c.tour_back h,c.behind (fun ha => (c.incoming ha).1 hn)] at he
  exact he.symm

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterSkip
section
/-!
# Order of retained slots after deletion

A step of the reduced rotation crosses only discarded slots of the old one.
This also certifies the successor of a given slot by a short local calculation.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

inductive Skip (σ : Perm D) (s : Set D) : D → D → Prop where
  | one (x : D) : Skip σ s x (σ x)
  | cons {x z : D} : σ x ∉ s → Skip σ s (σ x) z → Skip σ s x z

theorem Skip.join (h : Skip σ s x y) (hn : y ∉ s) (k : Skip σ s y z) :
    Skip σ s x z := by
  induction h with
  | one => exact .cons hn k
  | cons ha _ ih => exact .cons ha (ih hn k)

theorem Skip.unique (h : Skip σ s x y) (hy : y ∈ s) (k : Skip σ s x z) (hz : z ∈ s) :
    y = z := by
  induction h with
  | one =>
    cases k with
    | one => rfl
    | cons h => exact (h hy).elim
  | cons ha _ ih =>
    cases k with
    | one => exact (ha hz).elim
    | cons _ hk => exact ih hy hk

def Shortens (σ ρ : Perm D) (s : Set D) :=
  ∀ a, ρ a = a ∧ a ∉ s ∨ Skip σ s a (ρ a)

theorem Shortens.erase [DecidableEq D] (h : Shortens σ ρ s) (hx : x ∉ s)
    (hy : y ≠ x) (he : ρ y = x) : Shortens σ (ρ * swap x y) s := by
  intro a
  rw [Perm.mul_apply]
  by_cases ha : a = x
  · subst a
    rw [swap_apply_left,he]
    exact .inl ⟨rfl,hx⟩
  by_cases hb : a = y
  · subst a
    rw [swap_apply_right]
    have h₁ := (h y).resolve_left (fun k => hy (k.1.symm.trans he))
    have h₂ := (h x).resolve_left (fun k => hy (ρ.injective (he.trans k.1.symm)))
    rw [he] at h₁
    exact .inr (h₁.join hx h₂)
  rw [swap_apply_of_ne_of_ne ha hb]
  exact h a

theorem detach [Fintype D] (h : Flat σ τ) (s : Set D) :
    ∃ ρ : Perm D, Flat ρ τ ∧ (∀ a ∈ s, ∀ b ∈ s, orb ρ a b ↔ orb σ a b) ∧
      Shortens σ ρ s ∧ ∀ a ∉ s, ρ a = a := by
  obtain ⟨ρ,⟨hf,hk,ht⟩,hm⟩ := maximal_cycles
    (fun ρ => Flat ρ τ ∧ (∀ a ∈ s, ∀ b ∈ s, orb ρ a b ↔ orb σ a b) ∧ Shortens σ ρ s)
    ⟨σ,h,fun _ _ _ _ => Iff.rfl,fun _ => .inr (.one _)⟩
  refine ⟨ρ,hf,hk,ht,?_⟩
  intro x hx
  by_contra hn
  have he : ρ (ρ⁻¹ x) = x := perm_apply_inv_self ρ x
  have hy : ρ⁻¹ x ≠ x := fun h' => hn ((congrArg ρ h'.symm).trans he)
  have hp := hm (ρ * swap x (ρ⁻¹ x)) ⟨(hf.symm.delete hy he).symm,fun a ha b hb =>
    (orb_detach he (fun e => hx (e ▸ ha)) (fun e => hx (e ▸ hb))).trans (hk _ ha _ hb),
    Shortens.erase ht hx hy he⟩
  rw [cyc_erase hy he] at hp
  omega

end Planar.Sweep.Strip
end

-- Planar.FilterContract
section
/-!
# Contracting monochromatic edges with protected slots

Only edges joining two different orbits of the same label are contracted.
The rotation at all other slots survives.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable {f : D → V}

def Joined (σ τ : Perm D) (f : D → V) (x y : D) : Prop :=
  ∀ r : Setoid D, (∀ a b, orb σ a b → r a b) → (∀ a, f a = f (τ a) → r a (τ a)) → r x y

theorem Joined.refl (x : D) : Joined σ τ f x x := fun r _ _ => r.refl x
theorem Joined.symm (h : Joined σ τ f x y) : Joined σ τ f y x :=
  fun r hv he => r.symm (h r hv he)
theorem Joined.trans (h : Joined σ τ f x y) (k : Joined σ τ f y z) : Joined σ τ f x z :=
  fun r hv he => r.trans (h r hv he) (k r hv he)
theorem Joined.orbit (h : orb σ x y) : Joined σ τ f x y := fun _ hv _ => hv _ _ h
theorem Joined.link (h : f x = f (τ x)) : Joined σ τ f x (τ x) := fun _ _ he => he x h

def Static (σ τ : Perm D) (f : D → V) (a : D) :=
  f a = f (τ a) → orb σ a (τ a)

theorem contract [Fintype D] (hp : Flat σ τ) (hi : Function.Involutive τ)
    (hf : ∀ a, f (σ a) = f a) :
    ∃ ρ β : Perm D, Flat ρ β ∧ Function.Involutive β ∧
      (∀ a b, Joined σ τ f a b → orb ρ a b) ∧ (∀ a b, orb ρ a b → f a = f b) ∧
      (∀ a, f a ≠ f (τ a) → β a = τ a) ∧ (∀ a, Static σ τ f a → ρ a = σ a) := by
  let g : D → Set V := fun a => {f a}
  have hg (a b) : g a = g b ↔ f a = f b := by
    constructor
    · intro he
      have hx : f a ∈ g a := Set.mem_singleton _
      rw [he] at hx
      exact hx
    · intro he
      simp only [g,he]
  let p (k : ℕ) := ∃ ρ β : Perm D, Coarser σ τ g ρ β ∧
    (∀ a, Static σ τ f a → ρ a = σ a) ∧ cyc ρ = k
  have hs : ∃ k, p k :=
    ⟨cyc σ,σ,τ,⟨hp,hi,fun _ _ h => h,fun _ => Or.inl rfl,
      fun a b h => (hg a b).mpr (orb_const hf _ _ h)⟩,fun _ _ => rfl,rfl⟩
  obtain ⟨ρ,β,h,hh,hk⟩ := Nat.find_spec hs
  have hc : ∀ a, f a = f (τ a) → orb ρ a (τ a) := by
    intro a ha
    by_contra hn
    have he := (h.kept a).resolve_right hn
    have h' := h.step he hn ((hg _ _).mpr ha)
    have hfix : ∀ b, Static σ τ f b → (ρ * swap a (τ a)) b = σ b := by
      intro b hb
      have hb₁ : b ≠ a := by
        rintro rfl
        exact hn (h.bigger _ _ (hb ha))
      have hb₂ : b ≠ τ a := by
        rintro rfl
        have hv := hb (by rw [hi,ha])
        rw [hi] at hv
        exact hn (h.bigger _ _ ((orb σ).symm hv))
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne hb₁ hb₂,hh _ hb]
    have hm := Nat.find_min' hs (show p (cyc (ρ * swap a (τ a))) from ⟨_,_,h',hfix,rfl⟩)
    have := cyc_merge ρ hn
    omega
  have ht a b ho := (hg a b).mp (h.stable a b ho)
  exact ⟨ρ,β,h.flat,h.inv,fun _ _ he => he _ h.bigger hc,ht,
    fun a ha => (h.kept a).resolve_right (fun k => ha (ht _ _ k)),hh⟩

end Planar.Sweep.Strip
end

-- Planar.FilterMinor
section
/-!
# Ordered bipartite minor

The names of the labels on the retained slots determine the vertices.
At a vertex where no contraction can take place, the result records the
exact successor relation through all discarded slots.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable {f : D → V} {black : V → Bool}

theorem Skip.map (h : Skip σ s x y) (he : ∀ a, orb σ x a → ρ a = σ a) : Skip ρ s x y := by
  induction h with
  | one x =>
    rw [← he x ((orb σ).refl x)]
    exact .one _
  | @cons x z hn h ih =>
    have hv := he x ((orb σ).refl x)
    refine .cons (hv ▸ hn) ?_
    rw [hv]
    exact ih fun a ha => he a ((orb σ).trans ((orb σ).symm (orb_apply σ x)) ha)

def Protected (σ τ : Perm D) (f : D → V) (x : D) : Prop :=
  ∀ a, orb σ x a → Static σ τ f a

structure Layout (σ τ : Perm D) (f : D → V) (black : V → Bool) (s : Set D) : Prop where
  vertex : ∀ a, f (σ a) = f a
  stable : ∀ a ∈ s, τ a ∈ s
  flip : ∀ a ∈ s, black (f (τ a)) = !black (f a)
  connected : ∀ a ∈ s, ∀ b ∈ s, f a = f b → Joined σ τ f a b

variable [Fintype D]

structure Reduced (σ τ : Perm D) (f : D → V) (black : V → Bool) (s : Set D)
    (u v : Perm s) : Prop where
  plane : Bipartite u v (fun a => black (f a))
  label : ∀ a b : s, orb u a b ↔ f a = f b
  opposite : ∀ a : s, (v a).val = τ a.val
  next : ∀ a b : s, Protected σ τ f a → Skip σ s a b → u a = b

theorem Layout.reduce (h : Layout σ τ f black s)
    (hp : Flat σ τ) (hi : Function.Involutive τ) :
    ∃ u v : Perm s, Reduced σ τ f black s u v := by
  obtain ⟨ρ,β,hp',hi',hc,hf,hb,hk⟩ := contract hp hi h.vertex
  have he (a) (ha : a ∈ s) : β a = τ a := by
    refine hb a ?_
    intro h₁
    have hh := h.flip a ha
    rw [← h₁] at hh
    revert hh
    cases black (f a) <;> simp
  obtain ⟨β',hf',_,hβ,hbo⟩ := hp'.delete_outside hi' s (fun a ha => he a ha ▸ h.stable a ha)
  obtain ⟨ρ',ht,hρ,hh,hro⟩ := detach hf' s
  let u := ρ'.subtypePerm (p := fun a => a ∈ s) (Restrict.closed hro)
  let v := β'.subtypePerm (p := fun a => a ∈ s) (Restrict.closed hbo)
  have hu (a : s) : (u a).val = ρ' a.val := rfl
  have hv (a : s) : (v a).val = β' a.val := rfl
  have ho (a : s) : (v a).val = τ a.val :=
    (hv a).trans ((hβ _ a.property).trans (he _ a.property))
  have hl (a b : s) : orb u a b ↔ f a = f b := by
    rw [Restrict.orb_iff hu hro,hρ _ a.property _ b.property]
    exact ⟨hf _ _,fun h' => hc _ _ (h.connected _ a.property _ b.property h')⟩
  refine ⟨u,v,⟨?_,?_,?_,?_⟩,hl,ho,?_⟩
  · convert Restrict.flat ht hu hro hv hbo using 1
  · intro a
    apply Subtype.ext
    rw [ho,ho,hi]
  · exact fun a => congrArg black ((hl _ _).mp (orb_apply u a))
  · intro a
    rw [ho]
    exact h.flip _ a.property
  · intro a b ha hab
    have hs := (hh a.val).resolve_left (fun h => h.2 a.property)
    apply Subtype.ext
    exact hs.unique (u a).property (hab.map (fun x hx => hk _ (ha x hx))) b.property

end Planar.Sweep.Strip
end

-- Planar.FilterResidual
section
/-!
# Counting the other contacts of a component

Mark disjoint, complete constant runs in a black rotation. Every contact
outside the marked runs can still be counted at an unmarked change,
except at a constant rotation. Those exceptions cost at most one pair
of names for each black vertex.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable [Fintype D] {f : D → V} {black : V → Bool} {p : Set D}

def pair (τ : Perm D) (f : D → V) (x : D) : V × V := (f x,f (τ x))

def Homogeneous (σ τ : Perm D) (f : D → V) (x : D) : Prop :=
  ∀ y, orb σ x y → f (τ x) = f (τ y)

def Backward (σ τ : Perm D) (f : D → V) (p : Set D) :=
  ∀ d, σ d ∈ p → f (τ d) = f (τ (σ d)) → d ∈ p

theorem residual (hv : ∀ a, f (σ a) = f a) (hp : Backward σ τ f p)
    (ha : black (f x) = true) (hn : x ∉ p) :
    Homogeneous σ τ f x ∨
    ∃ d, ChangesAt σ τ (black ∘ f) f d ∧ d ∉ p ∧ pair τ f x = pair τ f d := by
  by_cases hh : ∃ d, ChangesAt σ τ (black ∘ f) f d ∧ d ∉ p ∧ pair τ f x = pair τ f d
  · exact .inr hh
  left
  let q := fun d => d ∉ p ∧ pair τ f x = pair τ f d
  have ht (d : D) (hd : q d) : q (σ d) := by
    obtain ⟨hb,he⟩ := hd
    have hc : (black ∘ f) d = true :=
      (congrArg black (congrArg Prod.fst he).symm).trans ha
    have hk : f (τ d) = f (τ (σ d)) :=
      by_contra fun h => hh ⟨d,⟨hc,h⟩,hb,he⟩
    exact ⟨fun h => hb (hp d h hk),he.trans (Prod.ext (hv d).symm hk)⟩
  intro y hy
  have hz : q y := (orb_const (rotation_invariant σ q ht) x y hy) ▸
    (show q x from ⟨hn,rfl⟩)
  exact congrArg Prod.snd hz.2

noncomputable def other (τ : Perm D) (f : D → V) (black : V → Bool) (p : Set D) :=
  (univ.filter (fun d => black (f d) = true ∧ d ∉ p)).image (pair τ f)

theorem constant_bound (h : ∀ x y, f x = f y → orb σ x y)
    (B : Finset V) (hb : ∀ d, black (f d) = true → f d ∈ B) :
    ((univ.filter (fun d => black (f d) = true ∧ Homogeneous σ τ f d)).image
      (pair τ f)).card ≤ B.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro _ he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact hb d (mem_filter.mp hd).2.1
  · intro a ha b hb' he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    exact Prod.ext he ((mem_filter.mp hx).2.2 y (h _ _ he))

end Planar.Sweep.Strip
end

-- Planar.FilterCombined
section
/-!
# An upper bound for the cost of marked intervals and residual contacts
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable [Fintype D] {f : D → V} {black : V → Bool} {p : Set D}
    {B W E : Finset V} {T : Finset D}

theorem combined (h : ∀ x y, orb σ x y ↔ f x = f y)
    (hb : ∀ d, black (f d) = true → f d ∈ B) (hp : Backward σ τ f p)
    (ht : ∀ d ∈ T, d ∈ p ∧ ChangesAt σ τ (black ∘ f) f d) :
    T.card + (other τ f black p).card ≤ changes σ τ (black ∘ f) f + B.card := by
  let C := univ.filter (ChangesAt σ τ (black ∘ f) f)
  let A := univ.filter (fun d => black (f d) = true ∧ Homogeneous σ τ f d)
  have hc : (other τ f black p) ⊆ ((C \ T).image (pair τ f)) ∪ (A.image (pair τ f)) := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    obtain ⟨_,hk,hn⟩ := mem_filter.mp hd
    rcases residual (fun a => (h _ _).mp (orb_apply σ a)) hp hk hn with hh | ⟨a,ha,hn',he⟩
    · exact mem_union_right _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hk,hh⟩,rfl⟩)
    exact mem_union_left _ (mem_image.mpr ⟨a,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,fun h => hn' (ht a h).1⟩,he.symm⟩)
  have h₁ := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le (constant_bound (fun x y => (h x y).mpr) B hb)))
  have h₂ : T ⊆ C := fun _ h => mem_filter.mpr ⟨mem_univ _,(ht _ h).2⟩
  have h₃ := card_le_card h₂
  rw [card_sdiff_of_subset h₂] at h₁
  change _ ≤ C.card + _
  omega

theorem cycles (h : ∀ x y, f x = f y → orb σ x y)
    (hb : ∀ d, black (f d) = true → f d ∈ B)
    (hw : ∀ d, black (f d) = false → f d ∈ W) :
    cyc σ ≤ B.card + W.card := by
  let A := B ∪ W
  let g : Quotient (orb σ) → A := fun x => ⟨f x.out,by
    rcases Bool.eq_false_or_eq_true (black (f x.out)) with ha|ha
    · exact mem_union_left _ (hb _ ha)
    exact mem_union_right _ (hw _ ha)⟩
  have hi : Function.Injective g := by
    intro x y he
    exact (Quotient.out_eq x).symm.trans
      ((Quotient.sound (h _ _ (congrArg Subtype.val he))).trans (Quotient.out_eq y))
  exact (Nat.card_le_card_of_injective g hi).trans (by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact card_union_le _ _)

end Planar.Sweep.Strip
end

-- Planar.FilterTwo
section
/-!
# Each regular component requires two further contacts
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable [Fintype D] {f : D → V} {black : V → Bool} {p : Set D}
    {B W E : Finset V} {T : Finset D}

def Extra (τ : Perm D) (f : D → V) (black : V → Bool) (p : Set D) (w : V) :=
  ∃ x y, (x,w) ∈ other τ f black p ∧ (y,w) ∈ other τ f black p ∧ x ≠ y

theorem two_extra (he : ∀ w ∈ W, w ∉ E → Extra τ f black p w) :
    2 * W.card ≤ (other τ f black p).card + 2 * E.card := by
  let A := W \ E
  have hh (w : A) : ∃ t : Bool → V,
      (∀ i, (t i,w.val) ∈ other τ f black p) ∧ Function.Injective t := by
    obtain ⟨hw,hn⟩ := mem_sdiff.mp w.property
    obtain ⟨x,y,hx,hy,hxy⟩ := he _ hw hn
    refine ⟨fun i => if i then x else y,fun i => ?_,?_⟩
    · cases i
      · exact hy
      exact hx
    · intro i j
      cases i <;> cases j <;> simp [hxy,Ne.symm hxy]
  choose t ht hi using hh
  let Z := other τ f black p
  let g : Bool × A → Z := fun w => ⟨(t w.2 w.1,w.2.val),ht _ _⟩
  have hg : Function.Injective g := by
    rintro ⟨i,w⟩ ⟨j,r⟩ h
    have hf : (t w i,w.val) = (t r j,r.val) := congrArg Subtype.val h
    have hw : w = r := Subtype.ext (congrArg Prod.snd hf)
    subst r
    exact Prod.ext (hi w (congrArg Prod.fst hf)) rfl
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at hc
  have hl := card_le_card (show W ⊆ A ∪ E by
    intro w hw
    by_cases hn : w ∈ E
    · exact mem_union_right _ hn
    exact mem_union_left _ (mem_sdiff.mpr ⟨hw,hn⟩))
  have hk := hl.trans (card_union_le _ _)
  change 2 * W.card ≤ Z.card + _
  omega

theorem bound (h : Bipartite σ τ (black ∘ f))
    (hl : ∀ x y, orb σ x y ↔ f x = f y)
    (hb : ∀ d, black (f d) = true → f d ∈ B)
    (hw : ∀ d, black (f d) = false → f d ∈ W)
    (hp : Backward σ τ f p)
    (ht : ∀ d ∈ T, d ∈ p ∧ ChangesAt σ τ (black ∘ f) f d)
    (he : ∀ w ∈ W, w ∉ E → Extra τ f black p w) :
    T.card ≤ 3 * B.card + 2 * E.card := by
  rcases T.eq_empty_or_nonempty with h₀ | ⟨a,_⟩
  · simp [h₀]
  let _ : Nonempty D := ⟨a⟩
  have hh := combined hl hb hp ht
  have hc := cycles (fun x y => (hl x y).mpr) hb hw
  have hl' := h.change_bound (label := f) (fun d => (hl _ _).mp (orb_apply σ d))
  have hu := two_extra he
  omega

end Planar.Sweep.Strip
end

-- Planar.FilterPlaneBound
section
/-!
# Bounds in the original slot system
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable [Fintype D] {f : D → V} {black : V → Bool} {p : Set D}
    {B W E : Finset V} {T : Finset D}

def Contact (τ : Perm D) (f : D → V) (black : V → Bool) (s p : Set D) (w b : V) :=
  ∃ x ∈ s, x ∉ p ∧ black (f x) = true ∧ f x = b ∧ f (τ x) = w

structure Marked (σ τ : Perm D) (f : D → V) (black : V → Bool) (s p : Set D)
    (T : Finset D) : Prop where
  start : ∀ a ∈ s, a ∈ p → ∃ b ∈ s, Protected σ τ f b ∧ Skip σ s b a ∧
    (f (τ b) = f (τ a) → b ∈ p)
  stop : ∀ a ∈ T, a ∈ s ∧ a ∈ p ∧ black (f a) = true ∧ Protected σ τ f a ∧
    ∃ b ∈ s, Skip σ s a b ∧ f (τ a) ≠ f (τ b)

namespace Reduced
variable {u v : Perm s}
abbrev name (s : Set D) (f : D → V) (a : s) := f a.val
abbrev used (s p : Set D) : Set s := {a | a.val ∈ p}

theorem backward (h : Reduced σ τ f black s u v) (hm : Marked σ τ f black s p T) :
    Backward u v (name s f) (used s p) := by
  intro a ha he
  obtain ⟨b,hb,hp,hk,hl⟩ := hm.start _ (u a).property ha
  have he' : (⟨b,hb⟩ : s) = a := u.injective (h.next _ _ hp hk)
  change f (v a).val = f (v (u a)).val at he
  rw [h.opposite,h.opposite] at he
  have hb' : b = a.val := congrArg Subtype.val he'
  change a.val ∈ p
  rw [hb'] at hl
  exact hl he

theorem endpoints (h : Reduced σ τ f black s u v) (hm : Marked σ τ f black s p T) :
    ∃ C : Finset s, C.card = T.card ∧ ∀ a ∈ C, a ∈ used s p ∧
      ChangesAt u v (black ∘ name s f) (name s f) a := by
  let g (a : T) : s := ⟨a.val,(hm.stop _ a.property).1⟩
  have hi : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : s => z.val) he)
  refine ⟨univ.image g,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe],?_⟩
  intro a ha
  obtain ⟨d,_,rfl⟩ := mem_image.mp ha
  obtain ⟨_,hd,hc,hp,b,hb,hk,hn⟩ := hm.stop _ d.property
  refine ⟨hd,hc,?_⟩
  change f (v (g d)).val ≠ f (v (u (g d))).val
  rw [h.next (g d) ⟨b,hb⟩ hp hk,h.opposite,h.opposite]
  exact hn

theorem contacted (h : Reduced σ τ f black s u v) {w b : V}
    (hc : Contact τ f black s p w b) :
    (b,w) ∈ other v (name s f) black (used s p) := by
  obtain ⟨a,ha,hn,hh,rfl,rfl⟩ := hc
  refine mem_image.mpr ⟨⟨a,ha⟩,mem_filter.mpr ⟨mem_univ _,hh,hn⟩,?_⟩
  exact Prod.ext rfl (congrArg f (h.opposite ⟨a,ha⟩))

end Reduced

theorem Layout.bound (h : Layout σ τ f black s) (hp : Flat σ τ) (hi : Function.Involutive τ)
    (hm : Marked σ τ f black s p T)
    (hb : ∀ d ∈ s, black (f d) = true → f d ∈ B)
    (hw : ∀ d ∈ s, black (f d) = false → f d ∈ W)
    (he : ∀ w ∈ W, w ∉ E → ∃ a b, Contact τ f black s p w a ∧
      Contact τ f black s p w b ∧ a ≠ b) :
    T.card ≤ 3 * B.card + 2 * E.card := by
  obtain ⟨u,v,hr⟩ := h.reduce hp hi
  obtain ⟨C,hc,ht⟩ := hr.endpoints hm
  rw [← hc]
  refine Strip.bound (f := Reduced.name s f) (black := black) hr.plane hr.label
    (fun d => hb _ d.property) (fun d => hw _ d.property) (hr.backward hm) ht ?_
  intro w h₁ h₂
  obtain ⟨a,b,ha,hb',hn⟩ := he w h₁ h₂
  exact ⟨a,b,hr.contacted ha,hr.contacted hb',hn⟩

end Planar.Sweep.Strip
end

-- Planar.FilterOrder
section
/-!
# Boundary order at the secondary centers

Reverse rotation reads out consecutive corners in a near interval,
then continues onto the next face at every released half-edge.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

abbrev End (D : Type) := Slot (Tip D)
abbrev trace (d : D) : End D := ray (base d)
abbrev foot (d : D) : End D := spoke (base d)

theorem trace_inj : Function.Injective (trace (D := D)) :=
  fun _ _ h => congrArg (fun z : End D => z.1.1.1) h

namespace Cuts

variable (c : Cuts σ τ) {d e : D} {S : Set (End D)}

noncomputable abbrev order := around (arm σ τ) c.cross
noncomputable abbrev flip := turn c.cross

theorem flat_order [Fintype D] (hp : Flat σ τ) : Flat c.order c.flip :=
  Stellation.flat _ _ (c.flat hp)

theorem involution : Function.Involutive c.flip := Stellation.turn_inv c.inv_cross

theorem step {a b : Tip D} (he : c.tour a = b) :
    Skip c.order S (ray b) (ray a) := by
  subst b
  have hh : c.order (ray (c.tour a)) = ray a := congrArg ray (perm_inv_apply_self c.tour a)
  exact hh ▸ Skip.one (σ := c.order) (s := S) (ray (c.tour a))

def Clear (S : Set (End D)) :=
  ∀ x : D, ray (spoke (site x)) ∉ S ∧ ray (pivot x) ∉ S ∧ ray (spoke (mid x)) ∉ S

theorem contiguous (hs : Clear S) (h : ¬ c.gap d) :
    Skip c.order S (trace ((σ * τ) d)) (trace d) := by
  have h₁ := c.step (S := S) (c.tour_site ((σ * τ) d))
  have h₂ := c.step (S := S) (c.tour_pivot (mt (c.incoming_gap (d := d)) h))
  have h₃ := c.step (S := S) (c.tour_mid h)
  have h₄ := c.step (S := S) (c.tour_base (mt (c.outgoing (d := d)) h))
  exact h₁.join (hs _).1 (h₂.join (hs _).2.1 (h₃.join (hs _).2.2 h₄))

theorem continues (hs : Clear S) (h : c.release d) :
    Skip c.order S (trace (σ d)) (trace d) :=
  (c.step (c.tour_site (σ d))).join (hs _).1 (c.step (c.tour_base_open h))

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterCovered
section
/-!
# Following a nested interval to its first disagreement
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

variable {P Q : D → Prop}

def Covered (φ τ : Perm D) (P Q : D → Prop) (d : D) : Prop :=
  Q d ∧ ∃ y, Narrow φ τ P Q y ∧ orb φ d y

omit [DecidableEq D] in
theorem Narrow.visit (h : Narrow φ τ P Q y) :
    ∃ a x b, Overlap φ τ P Q a x b y ∧ (a = b → Narrow φ τ P Q a) := by
  cases h with
  | start ho hn => exact ⟨_,_,_,ho,fun he => (hn he).elim⟩
  | follow ho hh => exact ⟨_,_,_,ho,fun _ => hh⟩

omit [DecidableEq D] in
theorem Narrow.first (h : Narrow φ τ P Q y) :
    ¬ Q y ∧ Covered φ τ P Q (φ y) := by
  obtain ⟨a,x,b,hv,_⟩ := h.visit
  exact ⟨hv.inner.left,hv.inner.first,y,h,orb_apply φ y⟩

omit [DecidableEq D] in
theorem Covered.inside (h : Covered φ τ P Q d) : Inside φ P Q d := by
  obtain ⟨_,y,hy,hd⟩ := h
  obtain ⟨a,x,b,hv,_⟩ := hy.visit
  exact fun z hz => hv.inside z ((orb _).trans hz
    ((orb _).trans hd ((orb _).symm hv.shared)))

omit [DecidableEq D] in
theorem Covered.outer (h : Covered φ τ P Q d) : P d :=
  h.inside d ((orb _).refl _) h.1

omit [DecidableEq D] in
theorem Covered.next (h : Covered φ τ P Q d) (he : Q (φ d)) :
    Covered φ τ P Q (φ d) := by
  obtain ⟨_,y,hy,hd⟩ := h
  exact ⟨he,y,hy,(orb _).trans (orb_apply φ d) hd⟩

omit [DecidableEq D] in
theorem Visit.end_eq (h : Visit φ τ P a x) (hd : orb φ d x)
    (hp : P d) (hn : ¬ P (φ d)) : d = τ a := by
  by_contra he
  exact hn ((h.single d hd (fun h' => h.left (h' ▸ hp)) he).mp hp)

omit [DecidableEq D] in
theorem Covered.turn (h : Covered φ τ P Q d) (hi : Function.Involutive τ)
    (hn : ¬ P (φ d)) : Covered φ τ P Q (φ (τ d)) := by
  have hp := h.outer
  have hh : ¬ Q (φ d) := fun he => hn (h.inside _ (orb_apply _ _) he)
  obtain ⟨hq,y,hy,hd⟩ := h
  obtain ⟨a,x,b,hv,hk⟩ := hy.visit
  have ha := hv.outer.end_eq ((orb _).trans hd ((orb _).symm hv.shared)) hp hn
  have hb := hv.inner.end_eq hd hq hh
  rw [ha,hi]
  exact (hk (τ.injective (ha.symm.trans hb))).first.2

end Planar.Sweep.Words
end

-- Planar.FilterCluster
section
/-!
# Refining labels by their connected components
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable {f : D → V} {black : V → Bool} {p : Set D}
    {B W E T : Finset D}

def links (σ τ : Perm D) (f : D → V) : Setoid D where
  r := Joined σ τ f
  iseqv := ⟨Joined.refl,fun h => Joined.symm h,fun h k => h.trans k⟩

abbrev Cluster (σ τ : Perm D) (f : D → V) := Quotient (links σ τ f)
abbrev group (σ τ : Perm D) (f : D → V) (x : D) : Cluster σ τ f := Quotient.mk _ x

theorem Joined.same (h : Joined σ τ f x y) (hf : ∀ a, f (σ a) = f a) : f x = f y :=
  h (Setoid.ker f) (orb_const hf) (fun _ he => he)

theorem Joined.refined (h : Joined σ τ f x y) : Joined σ τ (group σ τ f) x y :=
  fun r hv he => h r hv (fun _ ha => he _ (Quotient.sound (Joined.link ha)))

theorem group_eq : group σ τ f x = group σ τ f y ↔ Joined σ τ f x y :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

noncomputable def shade (σ τ : Perm D) (f : D → V) (black : V → Bool) (x : Cluster σ τ f) :=
  black (f x.out)

theorem shade_group (hf : ∀ a, f (σ a) = f a) (a : D) :
    shade σ τ f black (group σ τ f a) = black (f a) :=
  congrArg black ((group_eq.mp (Quotient.out_eq (group σ τ f a))).same hf)

theorem layout (hf : ∀ a, f (σ a) = f a) (hs : ∀ a ∈ s, τ a ∈ s)
    (hb : ∀ a ∈ s, black (f (τ a)) = !black (f a)) :
    Layout σ τ (group σ τ f) (shade σ τ f black) s := by
  refine ⟨fun _ => group_eq.mpr (Joined.orbit (orb_apply _ _)),hs,?_,
    fun _ _ _ _ he => (group_eq.mp he).refined⟩
  intro a ha
  rw [shade_group hf,shade_group hf,hb _ ha]

theorem Marked.refined (h : Marked σ τ f black s p T) (hf : ∀ a, f (σ a) = f a) :
    Marked σ τ (group σ τ f) (shade σ τ f black) s p T := by
  have hh (x : D) (hs : Protected σ τ f x) : Protected σ τ (group σ τ f) x :=
    fun a ha he => hs a ha ((group_eq.mp he).same hf)
  constructor
  · intro a ha hx
    obtain ⟨b,hb,hp,hk,hl⟩ := h.start a ha hx
    exact ⟨b,hb,hh b hp,hk,fun he => hl ((group_eq.mp he).same hf)⟩
  intro a ha
  obtain ⟨hs,hp,hb,hk,b,ht,hn,he⟩ := h.stop _ ha
  exact ⟨hs,hp,(shade_group hf _).trans hb,hh a hk,b,ht,hn,fun hu => he ((group_eq.mp hu).same hf)⟩

end Planar.Sweep.Strip
end

-- Planar.FilterRoots
section
/-!
# Counting with prescribed roots for the black and white vertices
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable {f : D → V} {black : V → Bool} {p : Set D}
    {B W E T : Finset D}

structure Roots (σ τ : Perm D) (f : D → V) (black : V → Bool) (s : Set D)
    (B W : Finset D) : Prop where
  vertex : ∀ a, f (σ a) = f a
  stable : ∀ a ∈ s, τ a ∈ s
  flip : ∀ a ∈ s, black (f (τ a)) = !black (f a)
  dark : ∀ a ∈ s, black (f a) = true → ∃ b ∈ B, Joined σ τ f a b
  pale : ∀ a ∈ s, black (f a) = false → ∃ w ∈ W, Joined σ τ f a w

def Reached (σ τ : Perm D) (f : D → V) (black : V → Bool)
    (s p : Set D) (w : D) (v : V) :=
  ∃ x ∈ s, x ∉ p ∧ black (f x) = true ∧ f x = v ∧ Joined σ τ f (τ x) w

theorem Roots.bound [Fintype D] (h : Roots σ τ f black s B W)
    (hp : Flat σ τ) (hi : Function.Involutive τ) (hm : Marked σ τ f black s p T)
    (he : ∀ w ∈ W, w ∉ E → ∃ a b, Reached σ τ f black s p w a ∧
      Reached σ τ f black s p w b ∧ a ≠ b) :
    T.card ≤ 3 * B.card + 2 * E.card := by
  let g := group σ τ f
  let color := shade σ τ f black
  have hh := layout h.vertex h.stable h.flip
  refine (hh.bound hp hi (hm.refined h.vertex) (B := B.image g)
    (W := W.image g) (E := E.image g) ?_ ?_ ?_).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ card_image_le) (Nat.mul_le_mul_left _ card_image_le))
  · intro a ha hc
    rw [shade_group h.vertex] at hc
    obtain ⟨b,hb,hj⟩ := h.dark a ha hc
    exact mem_image.mpr ⟨b,hb,group_eq.mpr hj.symm⟩
  · intro a ha hc
    rw [shade_group h.vertex] at hc
    obtain ⟨w,hw,hj⟩ := h.pale a ha hc
    exact mem_image.mpr ⟨w,hw,group_eq.mpr hj.symm⟩
  · intro z hz hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b,⟨x,hx,hx',ha,h₁,hxw⟩,⟨y,hy,hy',hb,h₂,hyw⟩,hne⟩ :=
      he w hw (fun h => hn (mem_image_of_mem _ h))
    refine ⟨g x,g y,⟨x,hx,hx',?_,rfl,group_eq.mpr hxw⟩,
      ⟨y,hy,hy',?_,rfl,group_eq.mpr hyw⟩,?_⟩
    · exact (shade_group h.vertex _).trans ha
    · exact (shade_group h.vertex _).trans hb
    intro ht
    exact hne (h₁.symm.trans (((group_eq.mp ht).same h.vertex).trans h₂))

end Planar.Sweep.Strip
end

-- Planar.FilterMarked
section
/-!
# Marking actual contacts in the plane drawing

The protected set is closed up to the next change of label.
In particular its complement can pay for extra contacts without using
any change already needed by an event.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Cuts
variable (c : Cuts σ τ) {d e : D}

open Words
variable {P Q : D → Prop} {S : Set (End D)} {f : End D → V} {black : V → Bool}

structure BoundaryOrder (c : Cuts σ τ) (P Q : D → Prop)
    (f : End D → V) (black : V → Bool) (S : Set (End D)) : Prop where
  clear : Clear S
  near : ∀ d, P d → c.near d
  release : ∀ d, P d → ¬ P ((σ * τ) d) → P (σ d) → c.release d
  keep : ∀ d, P d → trace d ∈ S
  color : ∀ d, P d → black (f (trace d)) = true
  protect : ∀ d, P d → Protected c.order c.flip f (trace d)
  flank : ∀ d, P d → P ((σ * τ) d) → f (foot d) = f (foot ((σ * τ) d)) →
    (Q d ↔ Q ((σ * τ) d))

def paid (φ τ : Perm D) (P Q : D → Prop) : Set (End D) :=
  {z | ∃ d, Covered φ τ P Q d ∧ trace d = z}

variable {c}

theorem BoundaryOrder.behind (h : c.BoundaryOrder P Q f black S)
    (hd : Covered (σ * τ) τ P Q d) :
    ∃ a ∈ S, Protected c.order c.flip f a ∧ Skip c.order S a (trace d) ∧
      (f (c.flip a) = f (c.flip (trace d)) → a ∈ paid (σ * τ) τ P Q) := by
  by_cases hn : P ((σ * τ) d)
  · have hg : ¬ c.gap d := fun he => he (iff_of_true (h.near _ hd.outer) (h.near _ hn))
    refine ⟨_,h.keep _ hn,h.protect _ hn,c.contiguous h.clear hg,fun he =>
      ⟨_,hd.next ?_,rfl⟩⟩
    exact (h.flank d hd.outer hn he.symm).mp hd.1
  have ha := hd.turn c.inv hn
  rw [Perm.mul_apply,c.inv] at ha
  have hk := h.release _ hd.outer hn ha.outer
  exact ⟨_,h.keep _ ha.outer,h.protect _ ha.outer,c.continues h.clear hk,
    fun _ => ⟨_,ha,rfl⟩⟩

variable [Fintype D]

noncomputable def charged (φ τ : Perm D) (P Q : D → Prop) :=
  (clashes φ τ P Q).image (trace ∘ φ)

theorem BoundaryOrder.marked (h : c.BoundaryOrder P Q f black S) :
    Marked c.order c.flip f black S (paid (σ * τ) τ P Q) (charged (σ * τ) τ P Q) := by
  constructor
  · rintro a _ ⟨d,hd,rfl⟩
    exact h.behind hd
  intro a ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  obtain ⟨hn,hp⟩ := mem_clashes.mp hy
  obtain ⟨hq,hd⟩ := hn.first
  have hg : ¬ c.gap y := fun he => he (iff_of_true (h.near _ hp) (h.near _ hd.outer))
  refine ⟨h.keep _ hd.outer,⟨_,hd,rfl⟩,h.color _ hd.outer,h.protect _ hd.outer,
    _,h.keep _ hp,c.contiguous h.clear hg,?_⟩
  exact fun he => hq ((h.flank _ hp hd.outer he.symm).mpr hd.1)

theorem charged_card (φ τ : Perm D) (P Q : D → Prop) :
    (charged φ τ P Q).card = (clashes φ τ P Q).card :=
  card_image_of_injective _ (trace_inj.comp φ.injective)

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterSelect
section
/-!
# Selecting contacts by their two ends

Names need only be supplied for the endpoints of actual incidences.
We retain all allowed incidences between rooted components.
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

variable {f : D → V} {black : V → Bool} {p : Set D}
    {B W E T : Finset D}
variable {A : Set D}

def Selected (σ τ : Perm D) (f : D → V) (black : V → Bool) (A : Set D)
    (B W : Finset D) (x : D) : Prop :=
  x ∈ A ∧ black (f x) = true ∧ black (f (τ x)) = false ∧
  (∃ b ∈ B, Joined σ τ f x b) ∧ ∃ w ∈ W, Joined σ τ f (τ x) w

def chosen (σ τ : Perm D) (f : D → V) (black : V → Bool) (A : Set D)
    (B W : Finset D) : Set D :=
  {x | Selected σ τ f black A B W x ∨ Selected σ τ f black A B W (τ x)}

theorem Selected.mem (h : Selected σ τ f black A B W x) : x ∈ chosen σ τ f black A B W :=
  .inl h

theorem chosen_roots (hi : Function.Involutive τ) (hf : ∀ a, f (σ a) = f a) :
    Roots σ τ f black (chosen σ τ f black A B W) B W := by
  refine ⟨hf,?_,?_,?_,?_⟩
  · intro a ha
    rcases ha with ha | ha
    · exact .inr ((hi a).symm ▸ ha)
    exact .inl ha
  · intro a ha
    rcases ha with ha | ha
    · rw [ha.2.1,ha.2.2.1]
      rfl
    have hh := ha.2.2.1
    rw [hi] at hh
    rw [ha.2.1,hh]
    rfl
  · intro a ha hj
    rcases ha with ha | ha
    · exact ha.2.2.2.1
    have hh := ha.2.2.1
    rw [hi,hj] at hh
    contradiction
  · intro a ha hj
    rcases ha with ha | ha
    · rw [ha.2.1] at hj
      contradiction
    have hh := ha.2.2.2.2
    rw [hi] at hh
    exact hh

theorem Selected.reaches {w : D} (h : Selected σ τ f black A B W x)
    (hp : x ∉ p) (hw : Joined σ τ f (τ x) w) :
    Reached σ τ f black (chosen σ τ f black A B W) p w (f x) :=
  ⟨x,h.mem,hp,h.2.1,rfl,hw⟩

theorem Reached.of_edge {w : D} (ha : x ∈ A)
    (hb : black (f x) = true) (hc : black (f (τ x)) = false)
    (hr : ∃ b ∈ B, Joined σ τ f x b) (hp : x ∉ p)
    (hw : w ∈ W) (hj : Joined σ τ f (τ x) w) :
    Reached σ τ f black (chosen σ τ f black A B W) p w (f x) :=
  Selected.reaches ⟨ha,hb,hc,hr,w,hw,hj⟩ hp hj

end Planar.Sweep.Strip
end

-- Planar.FilterWitnesses
section
/-!
# Counting all disagreements from a single ordered drawing
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Cuts
variable (c : Cuts σ τ) {d e : D}

open Words
variable {P Q : D → Prop} {S : Set (End D)} {f : End D → V} {black : V → Bool}
variable {c} [Fintype D] {A : Set (End D)} {B W E : Finset (End D)}

theorem BoundaryOrder.bound (h : c.BoundaryOrder P Q f black S)
    (hp : Flat σ τ) (hr : Roots c.order c.flip f black S B W)
    (he : ∀ w ∈ W, w ∉ E → ∃ a b,
      Reached c.order c.flip f black S (paid (σ * τ) τ P Q) w a ∧
      Reached c.order c.flip f black S (paid (σ * τ) τ P Q) w b ∧ a ≠ b) :
    (clashes (σ * τ) τ P Q).card ≤ 3 * B.card + 2 * E.card := by
  rw [← charged_card]
  exact hr.bound (c.flat_order hp) c.involution h.marked he

def admitted (D : Type) : Set (End D) :=
  {z | z.2 = none ∨ (∃ d, z.1 = base d) ∨ ∃ h : Half D, z.1 = ray h}

theorem clear_chosen :
    Clear (chosen c.order c.flip f black (admitted D) B W) := by
  have hh (z : Tip D) (hz : ∀ d, z ≠ base d) (hr : ∀ d, z ≠ ray d) :
      ray z ∉ chosen c.order c.flip f black (admitted D) B W := by
    have hu : ∀ x : End D, x.2 ≠ none → x.1 = z → x ∉ admitted D := by
      intro x hx he
      rintro (h₁|⟨d,h₁⟩|⟨d,h₁⟩)
      · exact hx h₁
      · exact hz d (he.symm.trans h₁)
      exact hr d (he.symm.trans h₁)
    rintro (hx|hx)
    · exact hu (ray z) (by simp [ray]) rfl hx.1
    exact hu (spoke z) (by simp [spoke]) rfl hx.1
  intro d
  refine ⟨hh _ ?_ ?_,hh _ ?_ ?_,hh _ ?_ ?_⟩ <;> intro e <;>
    simp [ray,spoke,base,old,pivot,mid,site]

theorem paid_trace : trace d ∈ paid (σ * τ) τ P Q ↔ Covered (σ * τ) τ P Q d := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact trace_inj he ▸ hx
  exact fun h => ⟨_,h,rfl⟩

theorem free_old {z : Tip D} : old z ∉ paid (σ * τ) τ P Q := by
  rintro ⟨x,_,he⟩
  simp [trace,old,ray] at he

theorem free_spoke {z : Tip D} : spoke z ∉ paid (σ * τ) τ P Q := by
  rintro ⟨x,_,he⟩
  simp [trace,spoke,ray] at he

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterIntervals
section
/-!
# At most two gaps on a face give a single interval on either side
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Cuts
variable (c : Cuts σ τ) {d e : D}

variable [Fintype D]

theorem finish_or_all (d : D) :
    (∃ x, orb (σ * τ) d x ∧ c.gap x ∧ c.corner d = c.corner x) ∨
    (∀ x, orb (σ * τ) d x → ¬ c.gap x ∧ c.corner d = c.corner x) := by
  refine or_iff_not_imp_left.mpr ?_
  intro hn
  let p := fun x => orb (σ * τ) d x ∧ c.corner d = c.corner x
  have hh (x : D) (hx : p x) : ¬ c.gap x := fun h => hn ⟨x,hx.1,h,hx.2⟩
  have hp (x : D) (hx : p x) : p ((σ * τ) x) :=
    ⟨(orb _).trans hx.1 ((orb _).symm (orb_apply _ _)),hx.2.trans (c.along (hh x hx))⟩
  intro x hx
  have h : p x := (orb_const (rotation_invariant _ p hp) _ _ hx) ▸
    (show p d from ⟨(orb _).refl _,rfl⟩)
  exact ⟨hh _ h,h.2⟩

theorem finish (h : orb (σ * τ) d e) (hg : c.gap e) :
    ∃ x, orb (σ * τ) d x ∧ c.gap x ∧ c.corner d = c.corner x :=
  (c.finish_or_all d).resolve_right (fun k => (k e h).1 hg)

theorem finish_opposite (h : c.gap d) :
    ∃ x, orb (σ * τ) d x ∧ c.gap x ∧ ¬ (c.near d ↔ c.near x) := by
  have ho := orb_apply (σ * τ) d
  obtain ⟨x,hx,hg,he⟩ := c.finish ho h
  exact ⟨x,(orb _).trans ((orb _).symm ho) hx,hg,fun he' => h (he'.trans (c.side he).symm)⟩

theorem gap_unique (h : orb (σ * τ) d e) (hd : c.gap d) (he : c.gap e)
    (hs : c.near d ↔ c.near e)
    (hr : (Interface.changes (σ * τ) (Quotient.mk _ d) c.near).card ≤ 2) : d = e := by
  let A := Interface.changes (σ * τ) (Quotient.mk _ d) c.near
  have hm (x : D) (h : orb (σ * τ) d x) (hg : c.gap x) : x ∈ A :=
    Interface.mem_changes.mpr ⟨(Quotient.sound h).symm,hg⟩
  obtain ⟨x,hx,hg,hn⟩ := c.finish_opposite hd
  by_contra hn'
  have hu : ({d,e,x} : Finset D) ⊆ A :=
    insert_subset (hm _ ((orb _).refl _) hd)
      (insert_subset (hm e h he) (singleton_subset_iff.mpr (hm x hx hg)))
  have h₁ : d ≠ x := fun h => hn (by rw [h])
  have h₂ : e ≠ x := fun h => hn (h ▸ hs)
  have hc := (card_le_card hu).trans hr
  rw [card_insert_of_notMem (by simp [hn',h₁]),card_insert_of_notMem (by simp [h₂]),
    card_singleton] at hc
  omega

theorem single (h : orb (σ * τ) d e) (hs : c.near d ↔ c.near e)
    (hr : (Interface.changes (σ * τ) (Quotient.mk _ d) c.near).card ≤ 2) :
    c.corner d = c.corner e := by
  rcases c.finish_or_all d with ⟨x,hx,hg,he⟩ | hh
  · obtain ⟨y,hy,hg',he'⟩ := c.finish ((orb _).trans ((orb _).symm h) hx) hg
    have hu := (c.side he).symm.trans (hs.trans (c.side he'))
    rw [Quotient.sound hx] at hr
    rw [he,he',c.gap_unique ((orb _).trans ((orb _).symm hx) ((orb _).trans h hy)) hg hg' hu hr]
  exact (hh _ h).2

end Cuts
end Planar.Sweep.Strip
end

-- Planar.FilterInk
section
/-!
# Labelling the sites, midpoints, primary and secondary centers
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

abbrev root (d : D) : End D := old (base d)
abbrev point (d : D) : End D := old (pivot d)
abbrev hub (d : D) : End D := old (ray (mid d))

structure Paint (c : Cuts σ τ) (V : Type) where
  node : D → V
  middle : D → V
  main : D → V
  extra : c.Region → V
  at_node : ∀ d, node (σ d) = node d
  at_middle : ∀ d, middle (τ d) = middle d
  at_main : ∀ d, main ((σ * τ) d) = main d

namespace Paint

variable {c : Cuts σ τ} (g : Paint c V) {d e : D}

def primary (a : Tip D) : V :=
  match a.2 with
  | some true => g.main a.1.1
  | _ => if a.1.2 then g.middle a.1.1 else g.node a.1.1

noncomputable def ink (z : End D) : V :=
  match z.2 with
  | some true => g.extra (c.region z.1)
  | _ => g.primary z.1

theorem primary_arm (a : Tip D) : g.primary (arm σ τ a) = g.primary a := by
  rcases a with ⟨⟨d,_|_⟩,_|(_|_)⟩
  · exact g.at_node d
  · rfl
  · exact orb_const g.at_main _ _ ((orb_projection σ c.inv _ _).mp
      (orb_back (vertex σ τ * edge τ) _ (site d) (orb_apply _ _)))
  · exact g.at_middle d
  · rfl
  · exact orb_const g.at_main _ _ ((orb_projection σ c.inv _ _).mp
      (orb_back (vertex σ τ * edge τ) _ (mid d) (orb_apply _ _)))

theorem invariant (x : End D) : g.ink (c.order x) = g.ink x := by
  rcases x with ⟨a,_|(_|_)⟩
  · exact g.primary_arm a
  · rfl
  exact congrArg g.extra (Quotient.sound (orb_back c.tour _ a (orb_apply _ _)))

@[simp] theorem ink_root (d : D) : g.ink (root d) = g.node d := rfl
@[simp] theorem ink_point (d : D) : g.ink (point d) = g.middle d := rfl
@[simp] theorem ink_hub (d : D) : g.ink (hub d) = g.main d := rfl
@[simp] theorem ink_trace (d : D) : g.ink (trace d) = g.extra (c.corner d) := rfl
@[simp] theorem ink_foot (d : D) : g.ink (foot d) = g.node d := rfl

theorem flip_old (z : Tip D) : c.flip (old z) = old (c.cross z) := rfl
theorem flip_root (h : ¬ c.release d) : c.flip (root d) = point (τ d) :=
  congrArg old (c.base_kept h)
theorem flip_point (h : ¬ c.release (τ d)) : c.flip (point d) = root (τ d) :=
  congrArg old (c.pivot_kept h)
theorem flip_hub (h : c.gap d) : c.flip (hub d) = old (spoke (mid d)) :=
  congrArg old (c.mid_back h)

theorem flip_trace (d : D) : c.flip (trace d) = foot d := rfl
theorem flip_foot (d : D) : c.flip (foot d) = trace d := rfl

end Paint

end Planar.Sweep.Strip
end

-- Planar.FilterOrbits
section
/-!
# The four kinds of vertex orbits
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Paint

variable {c : Cuts σ τ} (g : Paint c V) {d e : D}

theorem orb_old {x y : Tip D} (h : orb (arm σ τ) x y) : orb c.order (old x) (old y) :=
  (Stellation.orb_vertex _ _ (v := Quotient.mk (orb (arm σ τ)))
    (fun _ _ => ⟨Quotient.sound,Quotient.exact⟩) _ _).mpr
      (congrArg Sum.inl (Quotient.sound h))

theorem orb_spoke (x : Tip D) : orb c.order (old x) (spoke x) :=
  orb_apply _ (spoke x)

theorem orb_ray {x y : Tip D} :
    orb c.order (ray x) (ray y) ↔ c.region x = c.region y := by
  rw [Stellation.orb_vertex _ _ (v := Quotient.mk (orb (arm σ τ)))
    (fun _ _ => ⟨Quotient.sound,Quotient.exact⟩)]
  exact ⟨Sum.inr.inj,congrArg Sum.inr⟩

theorem mobile {x : Tip D} {z : End D} (h : orb c.order (ray x) z) :
    ∃ y, z = ray y ∧ c.region x = c.region y := by
  rcases z with ⟨z,_|(_|_)⟩
  · rw [Stellation.orb_vertex _ _ (v := Quotient.mk (orb (arm σ τ)))
      (fun _ _ => ⟨Quotient.sound,Quotient.exact⟩)] at h
    contradiction
  · rw [Stellation.orb_vertex _ _ (v := Quotient.mk (orb (arm σ τ)))
      (fun _ _ => ⟨Quotient.sound,Quotient.exact⟩)] at h
    contradiction
  exact ⟨_,rfl,orb_ray.mp h⟩

theorem orb_first {x y : Half D} (h : orb (vertex σ τ) x y) :
    orb c.order (old (old x)) (old (old y)) :=
  orb_old ((Stellation.orb_vertex _ _ (orb_half σ τ) _ _).mpr
    (congrArg Sum.inl ((orb_half σ τ _ _).mp h)))

theorem orb_node (h : orb σ d e) : orb c.order (root d) (root e) :=
  orb_first ((orb_half σ τ _ _).mpr (congrArg Sum.inl (Quotient.sound h)))

theorem orb_middle (h : orb τ d e) : orb c.order (point d) (point e) :=
  orb_first ((orb_half σ τ _ _).mpr (congrArg Sum.inr (Quotient.sound h)))

theorem orb_half_spoke (z : Half D) :
    orb c.order (old (old z)) (old (spoke z)) :=
  orb_old (orb_apply _ (spoke z))

theorem orb_main {a b : Half D} (h : orb (σ * τ) a.1 b.1) :
    orb c.order (old (ray a)) (old (ray b)) :=
  orb_old ((Stellation.orb_vertex _ _ (orb_half σ τ) _ _).mpr
    (congrArg Sum.inr (Quotient.sound ((orb_projection σ c.inv a b).mpr h))))

theorem orb_hub (h : orb (σ * τ) d e) : orb c.order (hub d) (hub e) :=
  orb_main h

end Paint
end Planar.Sweep.Strip
end

-- Planar.FilterTogether
section
/-!
# Joining equal labels in the drawing
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Paint

variable {c : Cuts σ τ} (g : Paint c V) {d e : D}

abbrev Together (a b : End D) := Joined c.order c.flip g.ink a b

theorem node_node (h : orb σ d e) : g.Together (root d) (root e) :=
  .orbit (orb_node h)

theorem point_point (h : orb τ d e) : g.Together (point d) (point e) :=
  .orbit (orb_middle h)

theorem hub_hub (h : orb (σ * τ) d e) : g.Together (hub d) (hub e) :=
  .orbit (orb_hub h)

theorem trace_trace (h : c.corner d = c.corner e) : g.Together (trace d) (trace e) :=
  .orbit (orb_ray.mpr h)

theorem root_foot (d : D) : g.Together (root d) (foot d) :=
  .orbit (orb_spoke _)

theorem trace_root (h : g.extra (c.corner d) = g.node d) :
    g.Together (trace d) (root d) :=
  (Joined.link (x := trace d) (τ := c.flip) (f := g.ink) h).trans (g.root_foot d).symm

theorem root_point (hr : ¬ c.release d) (h : g.node d = g.middle d) :
    g.Together (root d) (point d) := by
  have he : g.ink (root d) = g.ink (c.flip (root d)) := by
    rw [flip_root hr,ink_root,ink_point,g.at_middle,h]
  exact (Joined.link he).trans (by rw [flip_root hr]; exact g.point_point (orb_apply τ d))

theorem ordinary (hr : ¬ c.release d) (hr' : ¬ c.release (τ d))
    (h : g.node d = g.middle d) (he : g.node d = g.node (τ d)) :
    g.Together (root d) (root (τ d)) :=
  (g.root_point hr h).trans ((g.point_point (orb_apply τ d)).symm.trans
    (g.root_point hr' (by rw [g.at_middle,← he,h])).symm)

theorem hub_point (hg : c.gap d) (h : g.main d = g.middle d) :
    g.Together (hub d) (point d) := by
  have he : g.ink (hub d) = g.ink (c.flip (hub d)) := by
    rw [flip_hub hg]
    exact h
  exact (Joined.link he).trans (by
    rw [flip_hub hg]
    exact .orbit ((orb _).symm (orb_half_spoke _)))

theorem primary_free (gaps : ∀ a, g.extra (c.corner d) ≠ g.node a)
    (mid : ∀ a, g.extra (c.corner d) ≠ g.middle a)
    (hub : ∀ a, g.extra (c.corner d) ≠ g.main a) :
    Protected c.order c.flip g.ink (trace d) := by
  intro z hz he
  obtain ⟨y,rfl,hy⟩ := mobile hz
  change g.extra (c.region y) = g.primary y at he
  rw [← hy] at he
  rcases y with ⟨⟨a,_|_⟩,_|(_|_)⟩ <;> first
    | exact (gaps a he).elim
    | exact (mid a he).elim
    | exact (hub a he).elim

end Paint
end Planar.Sweep.Strip
end

-- Planar.FilterMeets
section
/-!
# Reaching a black root from a test component
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Paint

variable {c : Cuts σ τ} (g : Paint c V) {d e : D}

open Words Cuts
variable {B W E : Finset (End D)} {w a b z : End D} {black : V → Bool} {P Q : D → Prop}

abbrev Rooted (B : Finset (End D)) (z : End D) := ∃ b ∈ B, g.Together z b

theorem rooted_mono (h : g.Rooted B z) (hs : B ⊆ W) : g.Rooted W z := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hs hx,he⟩

theorem rooted_of (h : g.Together a z) (hr : g.Rooted B z) : g.Rooted B a := by
  obtain ⟨x,hx,he⟩ := hr
  exact ⟨x,hx,h.trans he⟩

theorem rooted_self (h : z ∈ B) : g.Rooted B z := ⟨z,h,.refl _⟩

abbrev allowed (black : V → Bool) (B W : Finset (End D)) :=
  chosen c.order c.flip g.ink black (admitted D) B W

abbrev Meets (black : V → Bool) (B W : Finset (End D)) (P Q : D → Prop)
    (w : End D) (v : V) :=
  Reached c.order c.flip g.ink black (g.allowed black B W) (paid (σ * τ) τ P Q) w v

theorem near_trace (hb : black (g.extra (c.corner d)) = true)
    (hc : black (g.node d) = false) (hr : g.Rooted B (trace d))
    (hw : g.Rooted W (root d)) : trace d ∈ g.allowed black B W := by
  refine Selected.mem ⟨.inr (.inl ⟨d,rfl⟩),hb,hc,hr,?_⟩
  exact g.rooted_of (g.root_foot d).symm hw

variable [Fintype D]

theorem meets_trace (hb : black (g.extra (c.corner d)) = true)
    (hc : black (g.node d) = false) (hr : g.Rooted B (trace d))
    (hw : w ∈ W) (hj : g.Together (root d) w)
    (hn : ¬ Covered (σ * τ) τ P Q d) :
    g.Meets black B W P Q w (g.extra (c.corner d)) :=
  Reached.of_edge (x := trace d) (.inr (.inl ⟨d,rfl⟩)) hb hc hr
    (mt paid_trace.mp hn) hw ((g.root_foot d).symm.trans hj)

theorem meets_site (hb : black (g.node d) = true)
    (hc : black (g.extra (c.corner d)) = false) (hr : g.Rooted B (root d))
    (hw : w ∈ W) (hj : g.Together (trace d) w) :
    g.Meets black B W P Q w (g.node d) :=
  Reached.of_edge (x := foot d) (.inr (.inl ⟨d,rfl⟩)) hb hc
    (g.rooted_of (g.root_foot d).symm hr) free_spoke hw hj

theorem meets_mid (hn : ¬ c.release d) (hb : black (g.middle d) = true)
    (hc : black (g.node d) = false) (hr : g.Rooted B (point d))
    (hw : w ∈ W) (hj : g.Together (root d) w) :
    g.Meets black B W P Q w (g.middle d) := by
  have he : c.flip (point (τ d)) = root d := by
    rw [← flip_root hn,c.involution]
  rw [← g.at_middle d]
  refine Reached.of_edge (x := point (τ d)) (.inl rfl) ?_ ?_
    (g.rooted_of (g.point_point (orb_apply τ d)) hr) free_old hw ?_
  · rw [ink_point,g.at_middle]
    exact hb
  · rw [he]
    exact hc
  rw [he]
  exact hj

end Paint
end Planar.Sweep.Strip
end

-- Planar.FilterDrawingBound
section
/-!
# Contacts at primary centers and the resulting count
-/

namespace Planar.Sweep.Strip
open Equiv Rotation Finset
open scoped Classical

variable {V D : Type} {σ τ ρ β : Perm D} {s : Set D} {x y z : D}

open Stellation (Slot old spoke ray around turn)

namespace Paint

variable {c : Cuts σ τ} (g : Paint c V) {d e : D}

open Words Cuts
variable {B W E : Finset (End D)} {w a b z : End D} {black : V → Bool} {P Q : D → Prop}
variable [Fintype D]

theorem meets_hub (z : Half D) (hb : black (g.main z.1) = true)
    (hc : black (g.extra (c.corner d)) = false) (hr : g.Rooted B (hub z.1))
    (hw : w ∈ W) (hj : g.Together (trace d) w) (hz : c.region (ray z) = c.corner d) :
    g.Meets black B W P Q w (g.main z.1) := by
  refine Reached.of_edge (x := spoke (ray z)) (.inr (.inr ⟨z,rfl⟩)) hb ?_
    (g.rooted_of ?_ hr) free_spoke hw ?_
  · change black (g.extra (c.region (ray z))) = false
    rw [hz,hc]
  · exact .trans (.orbit ((orb _).symm (orb_spoke _))) (.orbit (orb_main ((orb _).refl z.1)))
  exact (Joined.orbit (orb_ray.mpr hz)).trans hj

theorem bound (hp : Flat σ τ)
    (hn : ∀ d, P d → c.near d)
    (hr : ∀ d, P d → ¬ P ((σ * τ) d) → P (σ d) → c.release d)
    (hc : ∀ d, P d → black (g.extra (c.corner d)) = true ∧ black (g.node d) = false)
    (hb : ∀ d, P d → g.Rooted B (trace d))
    (hw : ∀ d, P d → g.Rooted W (root d))
    (h₁ : ∀ d a, P d → g.extra (c.corner d) ≠ g.node a)
    (h₂ : ∀ d a, P d → g.extra (c.corner d) ≠ g.middle a)
    (h₃ : ∀ d a, P d → g.extra (c.corner d) ≠ g.main a)
    (hf : ∀ d, P d → P ((σ * τ) d) → g.node d = g.node ((σ * τ) d) →
      (Q d ↔ Q ((σ * τ) d)))
    (he : ∀ w ∈ W, w ∉ E → ∃ a b,
      g.Meets black B W P Q w a ∧ g.Meets black B W P Q w b ∧ a ≠ b) :
    (clashes (σ * τ) τ P Q).card ≤ 3 * B.card + 2 * E.card := by
  have hh : c.BoundaryOrder P Q g.ink black (g.allowed black B W) := by
    refine ⟨clear_chosen,hn,hr,?_,fun d hd => (hc d hd).1,?_,hf⟩
    · exact fun d hd => g.near_trace (hc d hd).1 (hc d hd).2 (hb d hd) (hw d hd)
    · exact fun d hd => g.primary_free (fun a => h₁ d a hd)
        (fun a => h₂ d a hd) (fun a => h₃ d a hd)
  exact hh.bound hp (chosen_roots c.involution g.invariant) he

end Paint
end Planar.Sweep.Strip
end

-- Planar.FilterCut
section
/-!
# Drawing the sectors of the marked shape
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

open Strip

variable {hi : Function.Involutive τ}

noncomputable def cut (r : Shape α D) (σ : Perm D) (hi : Function.Involutive τ)
    (v : D → α) (B : Finset (Face (σ * τ))) : Cuts σ τ :=
  let n := fun d => v d ∈ r.L ∧ (face (σ * τ) d ∈ B ∨ r.live (σ * τ) (face (σ * τ) d))
  ⟨hi,n,(fun d => n d ∧ ¬ n ((σ * τ) d) ∧ ¬ n (τ d) ∧ n (σ d) ∧
    face (σ * τ) d ∉ B ∧ face (σ * τ) (τ d) ∉ B),
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩

namespace cut

theorem near_iff (d : D) : (cut r σ hi v B).near d ↔
    v d ∈ r.L ∧ (face (σ * τ) d ∈ B ∨ r.live (σ * τ) (face (σ * τ) d)) := Iff.rfl

theorem regular (hb : face (σ * τ) d ∉ B) :
    (cut r σ hi v B).near d ↔ r.future (σ * τ) v B d := by
  simp [near_iff,Shape.future,hb]

theorem near (hd : r.future (σ * τ) v B d) : (cut r σ hi v B).near d :=
  ⟨hd.1,.inr hd.2.1⟩

theorem released (hm : RotationMap es σ τ v)
    (hd : r.future (σ * τ) v B d) (he : ¬ r.future (σ * τ) v B ((σ * τ) d))
    (hf : r.future (σ * τ) v B (σ d)) : (cut r σ hi v B).release d := by
  have hh : face (σ * τ) (σ d) = face (σ * τ) (τ d) := by
    simpa only [Perm.mul_apply,hi d] using Shape.same_face (σ * τ) (τ d)
  have he' : v (τ d) ∉ r.L := by
    rw [← hm.next]
    exact mt (r.future_iff (Shape.same_face _ d) hd.2.1 hd.2.2).mpr he
  exact ⟨⟨hd.1,.inr hd.2.1⟩,fun h => he' ((hm.next d) ▸ h.1),fun h => he' h.1,⟨hf.1,.inr hf.2.1⟩,
    hd.2.2,hh ▸ hf.2.2⟩

theorem gap_iff (hl : face (σ * τ) d ∈ B ∨ r.live (σ * τ) (face (σ * τ) d)) :
    (cut r σ hi v B).gap d ↔ ¬ (v d ∈ r.L ↔ v ((σ * τ) d) ∈ r.L) := by
  rw [Cuts.gap,near_iff,near_iff,Shape.same_face,and_iff_left hl,and_iff_left hl]

theorem gap_mark (hc : r.coherent (σ * τ) τ v B k) (hd : d ∈ r.marks) :
    (cut r σ hi v B).gap d := by
  refine (gap_iff (.inr ⟨d,hd,rfl⟩)).mpr ?_
  rw [hc.turn]
  exact hc.changes_side hd

theorem gap_regular (hc : r.coherent (σ * τ) τ v B k) (hb : face (σ * τ) d ∉ B) :
    (cut r σ hi v B).gap d ↔ d ∈ r.marks := by
  rw [Cuts.gap,regular hb,regular (by rw [Shape.same_face]; exact hb),hc.masked d hb]

theorem keeps (hc : r.coherent (σ * τ) τ v B k) (hd : d ∉ r.marks) :
    ¬ (cut r σ hi v B).release d := fun h =>
  hd ((gap_regular hc h.2.2.2.2.1).mp ((cut r σ hi v B).outgoing h))

theorem single (hc : r.coherent (σ * τ) τ v B k)
    (hb : face (σ * τ) d ∉ B) (ho : orb (σ * τ) d e)
    (hs : (cut r σ hi v B).near d ↔ (cut r σ hi v B).near e) :
    (cut r σ hi v B).corner d = (cut r σ hi v B).corner e := by
  apply Cuts.single _ ho hs
  have hu : Interface.changes (σ * τ) (face (σ * τ) d) (cut r σ hi v B).near ⊆
      corners (σ * τ) (Interface.keep hc.inv hc.stable) (face (σ * τ) d) := by
    intro x hx
    obtain ⟨he,hg⟩ := Interface.mem_changes.mp hx
    refine mem_corners.mpr ⟨(hc.moves _).mpr ?_,he⟩
    exact (gap_regular (hi := hi) hc (show face (σ * τ) x ∉ B from by change face (σ * τ) x = _ at he; rw [he]; exact hb)).mp hg
  by_cases hl : r.live (σ * τ) (face (σ * τ) d)
  · exact (card_le_card hu).trans (hc.regular _ ((hc.active_iff _).mpr hl) hb).2.le
  have he : corners (σ * τ) (Interface.keep hc.inv hc.stable) (face (σ * τ) d) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx',he⟩ := mem_corners.mp hx
    exact hl ⟨x,(hc.moves _).mp hx',he⟩
  exact (card_le_card hu).trans (by rw [he]; simp)

end cut

end Planar.Sweep.Filter
end

-- Planar.FilterDye
section
/-!
# Site and midpoint labels for a comparison
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

inductive Dye (α : Type)
  | white (block : Finset α)
  | terminal (tag : Bool)
  | outline
  | idle

namespace Dye

def black : Dye α → Bool
  | .terminal _ | .outline => true
  | _ => false

noncomputable def blend (x y : Dye α) : Dye α :=
  if x = .terminal true ∨ y = .terminal true then .terminal true
  else if x = .terminal false ∨ y = .terminal false then .terminal false
  else if x = y then x else .idle

omit [DecidableEq α] in
lemma swap (x y : Dye α) : blend x y = blend y x := by
  by_cases h : x = y
  · rw [h]
  simp only [blend,or_comm,if_neg h,if_neg (Ne.symm h)]

omit [DecidableEq α] in
lemma self (x : Dye α) : blend x x = x := by
  cases x with
  | terminal b => cases b <;> simp [blend]
  | _ => simp [blend]

omit [DecidableEq α] in
lemma white_tag (C : Finset α) (b : Bool) : blend (.white C) (.terminal b) = .terminal b := by
  cases b <;> simp [blend]

omit [DecidableEq α] in
lemma safe (x y : Dye α) (hx : x ≠ .outline) : blend x y ≠ .outline := by
  unfold blend
  split_ifs <;> simp [hx]

end Dye

noncomputable def tint (es : Edges α) (a : Local.Test.Stage α) (x : α) : Dye α :=
  if hx : x ∈ a.A then .white (Classical.choose (Component.covers es hx))
  else if x ∈ a.B then .terminal false
  else if x ∈ a.F ∨ a.full = true ∧ x ∈ a.c.P then .terminal true
  else .idle

theorem tint_safe (es : Edges α) (a : Local.Test.Stage α) (x : α) : tint es a x ≠ .outline := by
  unfold tint
  split_ifs <;> simp

theorem tint_at (h : Component es C a.A) (hx : x ∈ C) : tint es a x = .white C := by
  rw [tint,dif_pos (h.subset hx)]
  obtain ⟨hc,hh⟩ := Classical.choose_spec (Component.covers es (h.subset hx))
  exact congrArg Dye.white (by
    by_contra hn
    exact disjoint_left.mp (hc.disjoint h hn) hh hx)

theorem tint_zero (es : Edges α) (hx : x ∈ a.B) : tint es a x = .terminal false := by
  rw [tint,dif_neg (disjoint_left.mp a.ab.symm hx),if_pos hx]

theorem tint_one (es : Edges α) (hx : x ∈ a.F) : tint es a x = .terminal true := by
  rw [tint,dif_neg (disjoint_left.mp a.af.symm hx),if_neg (disjoint_left.mp a.bf.symm hx),
    if_pos (.inl hx)]

theorem tint_full (es : Edges α) (hf : a.full = true) (hx : x ∈ a.c.P) :
    tint es a x = .terminal true := by
  rw [tint,dif_neg (disjoint_left.mp a.pa hx),if_neg (disjoint_left.mp a.pb hx),
    if_pos (.inr ⟨hf,hx⟩)]

end Planar.Sweep.Filter
end

-- Planar.FilterScene
section
/-!
# A drawing of the two compared shapes
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

structure Scene (α D : Type) [DecidableEq α] [Fintype D] where
  es : Edges α
  σ : Perm D
  τ : Perm D
  v : D → α
  hm : RotationMap es σ τ v
  a : Local.Test.Stage α
  t : Shape α D
  B : Finset (Face (σ * τ))
  k : ℕ
  hc : Comparable (σ * τ) τ v B k (actual a.c τ v) t

namespace Scene
variable (w : Scene α D)

abbrev turn := w.σ * w.τ
abbrev atFace (d : D) : Face w.turn := face w.turn d
noncomputable abbrev r := actual w.a.c w.τ w.v
noncomputable abbrev P := w.r.future w.turn w.v w.B
noncomputable abbrev Q := w.t.future w.turn w.v w.B
noncomputable abbrev grid := cut w.r w.σ w.hm.inv w.v w.B
noncomputable abbrev edges := ties w.σ w.τ w.v w.B w.r w.t w.a.A
abbrev Block (C : Finset α) := Piece w.σ w.τ w.v w.B w.r w.t w.a.A C
noncomputable abbrev color := tint w.edges w.a
noncomputable abbrev ground := grounds w.r w.turn w.v w.a.A
abbrev join := Joinable w.σ w.τ w.v w.B w.r w.t w.a.A

noncomputable def secondary (q : Face w.turn) : Dye α :=
  if q ∈ w.B then .terminal true
  else if hx : (w.ground q).Nonempty then w.color (Classical.choose hx)
  else .idle

noncomputable def label (z : w.grid.Region) : Dye α :=
  if hz : ∃ d, w.grid.corner d = z then
    let x := Classical.choose hz
    if w.grid.near x then .outline else w.secondary (w.atFace x)
  else .idle

noncomputable def midColor (d : D) : Dye α :=
  if d ∈ w.r.marks then .terminal true
  else Dye.blend (w.color (w.v d)) (w.color (w.v (w.τ d)))

noncomputable def paint : Paint w.grid (Dye α) where
  node d := w.color (w.v d)
  middle := w.midColor
  main _ := .terminal true
  extra := w.label
  at_node d := congrArg w.color ((w.hm.vertices ..).mp (orb_apply w.σ d))
  at_middle d := by rw [midColor,midColor,w.hc.left.stable,w.hm.inv,Dye.swap]
  at_main _ := rfl

theorem near_label (hd : w.grid.near d) : w.paint.extra (w.grid.corner d) = .outline := by
  have hh : ∃ x, w.grid.corner x = w.grid.corner d := ⟨d,rfl⟩
  change w.label _ = _
  rw [label,dif_pos hh]
  exact if_pos ((w.grid.side (Classical.choose_spec hh)).mpr hd)

theorem far_label (hd : ¬ w.grid.near d) :
    w.paint.extra (w.grid.corner d) = w.secondary (w.atFace d) := by
  have hh : ∃ x, w.grid.corner x = w.grid.corner d := ⟨d,rfl⟩
  have he := Classical.choose_spec hh
  have hx := mt (w.grid.side he).mp hd
  change w.label _ = _
  rw [label,dif_pos hh]
  exact (if_neg hx).trans (congrArg w.secondary (Quotient.sound (w.grid.original he hx)))

theorem white_label {q : Face w.turn} (hb : q ∉ w.B) (hx : (w.ground q).Nonempty)
    (hs : w.ground q ⊆ C) (h : w.Block C) : w.secondary q = .white C := by
  rw [secondary,if_neg hb,dif_pos hx]
  exact tint_at h (hs (Classical.choose_spec hx))

end Scene

end Planar.Sweep.Filter
end

-- Planar.FilterWhite
section
/-!
# Active sites and the old sectors on their joinable faces
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

theorem node_at (h : w.Block C) (hx : w.v d ∈ C) : w.paint.node d = .white C :=
  tint_at h hx

theorem node_free (hx : w.v d ∈ w.a.A) : Dye.black (w.paint.node d) = false := by
  obtain ⟨C,hC,hx⟩ := Component.covers w.edges hx
  rw [w.node_at hC hx]
  rfl

theorem near_safe (hd : w.grid.near d) (e : D) :
    w.paint.extra (w.grid.corner d) ≠ w.paint.node e ∧
    w.paint.extra (w.grid.corner d) ≠ w.paint.middle e ∧
    w.paint.extra (w.grid.corner d) ≠ w.paint.main e := by
  rw [w.near_label hd]
  refine ⟨Ne.symm (tint_safe w.edges w.a _),?_,by change Dye.outline ≠ Dye.terminal (α := α) true; simp⟩
  change _ ≠ w.midColor _
  rw [midColor]
  split
  · simp
  exact Ne.symm (Dye.safe _ _ (tint_safe w.edges w.a _))

theorem middle_at (hd : d ∈ w.r.marks) : w.paint.middle d = .terminal true := if_pos hd

theorem middle_else (hd : d ∉ w.r.marks) :
    w.paint.middle d = Dye.blend (w.paint.node d) (w.paint.node (w.τ d)) := if_neg hd

theorem edge (hd : d ∉ w.r.marks) (he : w.paint.node d = w.paint.node (w.τ d)) :
    w.paint.Together (root d) (root (w.τ d)) := by
  apply w.paint.ordinary (cut.keeps w.hc.left hd)
    (cut.keeps w.hc.left (mt (w.hc.left.stable d).mp hd)) _ he
  rw [w.middle_else hd,he,Dye.self]

theorem on_ground (hb : q ∉ w.B) (hd : w.atFace d = q) (hx : w.v d ∈ w.ground q) :
    ¬ w.grid.near d := by
  rw [cut.regular (show w.atFace d ∉ w.B from hd.symm ▸ hb)]
  exact ((grounds_iff hb hd).mp hx).2

theorem same_old (hb : q ∉ w.B) (hd : w.atFace d = q) (he : w.atFace e = q)
    (hx : ¬ w.grid.near d) (hy : ¬ w.grid.near e) :
    w.grid.corner d = w.grid.corner e :=
  cut.single w.hc.left (show w.atFace d ∉ w.B from hd.symm ▸ hb) (Quotient.exact (hd.trans he.symm)) (iff_of_false hx hy)

theorem at_ground (h : w.Block C) (hs : w.join q) (hd : w.atFace d = q)
    (hx : w.v d ∈ w.ground q) (hy : w.v d ∈ C) :
    w.paint.Together (trace d) (root d) := by
  apply w.paint.trace_root
  rw [w.far_label (w.on_ground hs.1 hd hx),hd,w.node_at h hy]
  exact w.white_label hs.1 ⟨_,hx⟩ (h.face hs (not_disjoint_iff.mpr ⟨_,hx,hy⟩)) h

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterConstant
section
/-!
# A component occupies one rival slot on each part
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {f : α → Bool} [Fintype α]

omit [Fintype α] in
lemma Labels.tie (h : Labels σ τ v B r t f) (ht : Tie σ τ v B r t A x y) : f x = f y := by
  cases ht with
  | edge hr ht => exact h.edge _ hr ht
  | @face q x y hs hx hy =>
    obtain ⟨d,hd,rfl⟩ := mem_rim.mp (grounds_rim hx)
    obtain ⟨e,he,rfl⟩ := mem_rim.mp (grounds_rim hy)
    exact (h.face d e (Quotient.exact (hd.trans he.symm))
      (iff_of_false ((grounds_iff hs.1 hd).mp hx).2 ((grounds_iff hs.1 he).mp hy).2)).mpr
      (((t.uniform hs.1 grounds_rim).mp hs.2) d e hd he hx hy)

lemma Piece.constant (h : Piece σ τ v B r t A C) (hf : Labels σ τ v B r t f)
    (hx : x ∈ C) (hy : y ∈ C) : f x = f y :=
  Spans.constant h.connected hx hy (fun _ he _ _ => hf.tie (mem_ties.mp he))

lemma Piece.one (h : Piece σ τ v B r t A C) (hf : Labels σ τ v B r t f)
    (hd : v d ∈ C) (he : v e ∈ C) (ho : orb (σ * τ) d e)
    (hr : r.future (σ * τ) v B d ↔ r.future (σ * τ) v B e) :
    t.future (σ * τ) v B d ↔ t.future (σ * τ) v B e :=
  (hf.face _ _ ho hr).mp (h.constant hf hd he)

lemma Piece.slot (h : Piece σ τ v B r t A C) (hf : Labels σ τ v B r t f)
    (hb : q ∉ B) (hu : X ⊆ rim v q) (hs : (r.slots (σ * τ) v q).One X) :
    (t.slots (σ * τ) v q).One (X ∩ C) := by
  apply (t.uniform hb (inter_subset_left.trans hu)).mpr
  intro d e hd he hd' he'
  obtain ⟨hd₁,hd₂⟩ := mem_inter.mp hd'
  obtain ⟨he₁,he₂⟩ := mem_inter.mp he'
  exact h.one hf hd₂ he₂ (Quotient.exact (hd.trans he.symm))
    ((r.uniform hb hu).mp hs _ _ hd he hd₁ he₁)

lemma Piece.flank (h : Piece σ τ v B r t A C) (hf : Labels σ τ v B r t f)
    (hd : v d ∈ C) (he : v ((σ * τ) d) ∈ C)
    (hr : r.future (σ * τ) v B d) (hr' : r.future (σ * τ) v B ((σ * τ) d)) :
    t.future (σ * τ) v B d ↔ t.future (σ * τ) v B ((σ * τ) d) :=
  h.one hf hd he ((orb _).symm (orb_apply _ _)) (iff_of_true hr hr')

end Planar.Sweep.Filter
end

-- Planar.FilterLinked
section
/-!
# Connectivity along test edges, stars and entire components
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

noncomputable def home (x : α) : Strip.End D := root (w.hm.onto x).choose

noncomputable def tag (x : α) := group w.grid.order w.grid.flip w.paint.ink (w.home x)

theorem at_home (d : D) : w.paint.Together (root d) (w.home (w.v d)) :=
  w.paint.node_node ((w.hm.vertices ..).mpr (w.hm.onto (w.v d)).choose_spec.symm)

theorem tag_eq (hd : w.v d = x) (he : w.v e = y) :
    w.tag x = w.tag y ↔ w.paint.Together (root d) (root e) := by
  subst x y
  rw [tag,tag,group_eq]
  exact ⟨fun h => (w.at_home d).trans (h.trans (w.at_home e).symm),
    fun h => (w.at_home d).symm.trans (h.trans (w.at_home e))⟩

theorem tie_tag (h : w.Block C)
    (ht : Tie w.σ w.τ w.v w.B w.r w.t w.a.A x y) (hx : x ∈ C) (hy : y ∈ C) :
    w.tag x = w.tag y := by
  cases ht with
  | @edge d hd _ =>
    exact (w.tag_eq (d := d) (e := w.τ d) rfl rfl).mpr
      (w.edge hd ((w.node_at h hx).trans (w.node_at h hy).symm))
  | @face q x y hs h₁ h₂ =>
    obtain ⟨d,hd,rfl⟩ := mem_rim.mp (grounds_rim h₁)
    obtain ⟨e,he,rfl⟩ := mem_rim.mp (grounds_rim h₂)
    have hq := w.same_old hs.1 hd he (w.on_ground hs.1 hd h₁) (w.on_ground hs.1 he h₂)
    exact (w.tag_eq (d := d) (e := e) rfl rfl).mpr
      ((w.at_ground h hs hd h₁ hx).symm.trans
        ((w.paint.trace_trace hq).trans (w.at_ground h hs he h₂ hy)))

theorem linked (h : w.Block C) (hx : x ∈ C) (hy : y ∈ C) :
    w.paint.Together (w.home x) (w.home y) :=
  group_eq.mp (show w.tag x = w.tag y from Spans.constant h.connected hx hy
    (fun _ he => w.tie_tag h (mem_ties.mp he)))

theorem flank (hd : w.P d) (he : w.P (w.turn d))
    (hs : w.paint.node d = w.paint.node (w.turn d)) : w.Q d ↔ w.Q (w.turn d) := by
  obtain ⟨f,hf⟩ := w.hc.labels w.hm
  obtain ⟨C,hC,hx⟩ := Component.covers w.edges (show w.v d ∈ w.a.A from mem_union_left _ hd.1)
  obtain ⟨E,hE,hy⟩ := Component.covers w.edges (show w.v (w.turn d) ∈ w.a.A from mem_union_left _ he.1)
  rw [w.node_at hC hx,w.node_at hE hy] at hs
  obtain rfl := Dye.white.inj hs
  exact Piece.flank hC hf hx hy hd he

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterHubs
section
/-!
# A root per marked network and per exceptional sector
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

noncomputable abbrev flip := Interface.keep w.hc.left.inv w.hc.left.stable

noncomputable def hubs : Finset (Strip.End D) :=
  (Interface.networks w.turn w.flip).image (fun z => hub z.out)

theorem hub_count : w.hubs.card ≤ w.k := card_image_le.trans w.hc.left.small

theorem on_edge (hd : d ∈ w.r.marks) : w.paint.Together (hub d) (point d) :=
  w.paint.hub_point (cut.gap_mark w.hc.left hd) (w.middle_at hd).symm

theorem across_hubs (hd : d ∈ w.r.marks) : w.paint.Together (hub (w.τ d)) (hub d) :=
  (w.on_edge ((w.hc.left.stable d).mpr hd)).trans
    ((w.paint.point_point (orb_apply w.τ d)).trans (w.on_edge hd).symm)

theorem between_hubs (h : conn w.turn w.flip d e) : w.paint.Together (hub d) (hub e) := by
  apply group_eq.mp
  refine conn_const (f := fun z => group w.grid.order w.grid.flip w.paint.ink (hub z))
    (fun z => group_eq.mpr (w.paint.hub_hub (orb_apply w.turn z))) ?_ d e h
  intro z
  by_cases hz : z ∈ w.r.marks
  · rw [flip,Interface.keep_eq _ _ hz]
    exact group_eq.mpr (w.across_hubs hz)
  rw [flip,Interface.keep_ne _ _ hz]

theorem hub_root (hd : d ∈ w.r.marks) : w.paint.Rooted w.hubs (hub d) := by
  let z := Quotient.mk (conn w.turn w.flip) d
  have hz : z ∈ Interface.networks w.turn w.flip :=
    mem_networks.mpr ⟨d,(w.hc.left.moves d).mpr hd,rfl⟩
  exact ⟨hub z.out,mem_image.mpr ⟨z,hz,rfl⟩,
    w.between_hubs (Quotient.exact (Quotient.out_eq z).symm)⟩

theorem point_root (hd : d ∈ w.r.marks) : w.paint.Rooted w.hubs (point d) :=
  w.paint.rooted_of (w.on_edge hd).symm (w.hub_root hd)

noncomputable def switches :=
  w.B.biUnion (w.a.c.switches w.turn w.v)

noncomputable def breaks : Finset (Strip.End D) :=
  w.switches.image trace ∪ w.B.image (fun z => trace z.out)

theorem break_count :
    w.breaks.card ≤ (∑ q ∈ w.B, (w.a.c.switches w.turn w.v q).card) + w.B.card :=
  (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans card_biUnion_le) card_image_le)

theorem break_root (hb : w.atFace d ∈ w.B) : w.paint.Rooted w.breaks (trace d) := by
  rcases w.grid.finish_or_all d with ⟨x,hx,hg,he⟩|hh
  · have hh : w.atFace d = w.atFace x := Quotient.sound hx
    have hb' : w.atFace x ∈ w.B := hh ▸ hb
    have hs : x ∈ w.switches := mem_biUnion.mpr ⟨_,hb',
      Colors.mem_switches.mpr ⟨rfl,(cut.gap_iff (.inl hb')).mp hg⟩⟩
    exact ⟨_,mem_union_left _ (mem_image_of_mem trace hs),w.paint.trace_trace he⟩
  have he : orb w.turn d (w.atFace d).out := Quotient.exact (Quotient.out_eq _).symm
  exact ⟨trace (w.atFace d).out,mem_union_right _ (mem_image.mpr ⟨_,hb,rfl⟩),
    w.paint.trace_trace (hh _ he).2⟩

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterCenters
section
/-!
# Selecting one root for each active or terminal component
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

noncomputable def centers (es : Edges α) (X : Finset α) : Finset (Strip.End D) :=
  (components es X).attach.image fun C => w.home (mem_components.mp C.property).nonempty.choose

theorem centers_count (es : Edges α) (X : Finset α) :
    (w.centers es X).card ≤ (components es X).card :=
  card_image_le.trans (card_attach ..).le

theorem center (h : Component es C X) : ∃ x ∈ C, w.home x ∈ w.centers es X := by
  let z : components es X := ⟨C,mem_components.mpr h⟩
  exact ⟨_,(mem_components.mp z.property).nonempty.choose_spec,mem_image.mpr
    ⟨z,mem_attach _ _,rfl⟩⟩

theorem constant_on {p : α → Prop} (h : Component w.es C X)
    (hs : ∀ d, w.v d ∈ X → w.v (w.τ d) ∈ X → p (w.v d) → p (w.v (w.τ d)))
    (hx : x ∈ C) (hy : y ∈ C) : p x = p y := by
  apply Spans.constant h.connected hx hy
  rintro ⟨u,z⟩ he hu hz
  change p u = p z
  by_cases hn : u = z
  · rw [hn]
  obtain ⟨d,rfl,rfl⟩ := w.hm.edges u z ⟨hn,.inl he⟩
  have hh := hs (w.τ d)
  rw [w.hm.inv] at hh
  exact propext ⟨hs d (h.subset hu) (h.subset hz),hh (h.subset hz) (h.subset hu)⟩

theorem adjacent_home (hd : d ∉ w.r.marks)
    (he : w.paint.node d = w.paint.node (w.τ d)) :
    w.paint.Together (w.home (w.v d)) (w.home (w.v (w.τ d))) :=
  (w.at_home d).symm.trans ((w.edge hd he).trans (w.at_home _))

theorem zero_root (hx : w.v d ∈ w.a.B) :
    w.paint.Rooted (w.centers w.es w.a.B) (root d) := by
  obtain ⟨C,hC,hx'⟩ := Component.covers w.es hx
  obtain ⟨y,hy,hr⟩ := w.center hC
  refine ⟨_,hr,(w.at_home d).trans ?_⟩
  let p := fun x => w.paint.Together (w.home x) (w.home y)
  suffices hh : p y = p (w.v d) from hh.mp (show p y from .refl _)
  apply w.constant_on hC _ hy hx'
  intro e he hf h
  have h₁ := disjoint_left.mp w.a.c.lo.symm (w.a.B_far he)
  have h₂ := disjoint_left.mp w.a.c.lo.symm (w.a.B_far hf)
  have hn : e ∉ w.r.marks := fun ht => w.hc.left.changes_side ht (iff_of_false h₁ h₂)
  exact (w.adjacent_home hn ((tint_zero w.edges he).trans (tint_zero w.edges hf).symm)).symm.trans h

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterHigh
section
/-!
# Absorbing the old terminal sites into the marked networks
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

def high := if w.a.full then w.a.c.U ∪ w.a.F else w.a.F

def High (x : α) := x ∈ w.a.F ∨ w.a.full = true ∧ x ∈ w.a.c.P

theorem high_cases (hx : x ∈ w.high) : w.High x ∨ x ∈ w.a.c.R := by
  rw [high] at hx
  split at hx
  · rename_i hf
    rcases mem_union.mp hx with hx|hx
    · exact (mem_union.mp hx).imp_left fun h => .inr ⟨hf,h⟩
    exact .inl (.inl hx)
  exact .inl (.inl hx)

theorem high_in (hx : w.High x) : x ∈ w.high := by
  rw [high]
  rcases hx with hx|⟨hf,hx⟩
  · split
    · exact mem_union_right _ hx
    exact hx
  rw [if_pos hf]
  exact mem_union_left _ (mem_union_left _ hx)

theorem high_label (hx : w.High x) : w.color x = .terminal true :=
  hx.elim (tint_one w.edges) fun h => tint_full w.edges h.1 h.2

theorem high_out (hx : w.High x) : x ∉ w.r.L :=
  hx.elim (fun h => disjoint_left.mp w.a.c.lo.symm (w.a.F_far h))
    fun h => disjoint_left.mp w.a.c.pl h.2

theorem high_mark (hx : w.High (w.v d)) (hy : w.v (w.τ d) ∈ w.a.c.R) : d ∈ w.r.marks := by
  have hx' : w.v d ∉ w.a.c.J := fun h => w.high_out hx (mem_union_right _ h)
  have hy' := disjoint_left.mp w.a.c.rj hy
  change w.a.c.omega {w.v d,w.v (w.τ d)}
  rw [Colors.omega_split (.inl (by simp [hx',hy'])),split_pair]
  exact fun h => w.high_out hx (h.mpr (mem_union_left _ hy))

noncomputable def uppers := w.hubs ∪ w.centers w.es w.high

theorem high_attached (hd : d ∈ w.r.marks) (hx : w.High (w.v d)) :
    w.paint.Rooted w.uppers (w.home (w.v d)) := by
  have hn : ¬ w.grid.release d := fun h => w.high_out hx (w.grid.leaves d h).1.1
  have he : w.paint.node d = w.paint.middle d := (w.high_label hx).trans (w.middle_at hd).symm
  exact w.paint.rooted_of ((w.at_home d).symm.trans (w.paint.root_point hn he))
    (w.paint.rooted_mono (w.point_root hd) subset_union_left)

def HighReady (x : α) := w.High x → w.paint.Rooted w.uppers (w.home x)

theorem high_move (hy : w.v d ∈ w.high) (hr : w.HighReady (w.v d)) :
    w.HighReady (w.v (w.τ d)) := by
  intro hh
  by_cases hd : d ∈ w.r.marks
  · exact w.high_attached ((w.hc.left.stable d).mpr hd) hh
  have hx : w.High (w.v d) := (w.high_cases hy).resolve_right (fun h => by
    apply hd
    apply (w.hc.left.stable _).mp
    exact w.high_mark hh (by rw [w.hm.inv]; exact h))
  have he : w.paint.node d = w.paint.node (w.τ d) := (w.high_label hx).trans (w.high_label hh).symm
  exact w.paint.rooted_of (w.adjacent_home hd he).symm (hr hx)

theorem one_root (hx : w.High (w.v d)) : w.paint.Rooted w.uppers (root d) := by
  obtain ⟨C,hC,hx'⟩ := Component.covers w.es (w.high_in hx)
  obtain ⟨y,hy,hr⟩ := w.center hC
  have hh : w.HighReady y = w.HighReady (w.v d) :=
    w.constant_on hC (fun _ hx _ => w.high_move hx) hy hx'
  have hy' : w.HighReady y := fun _ => w.paint.rooted_self (mem_union_right _ hr)
  exact w.paint.rooted_of (w.at_home _) (hh.mp hy' hx)

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterEntries
section
/-!
# Following the future side to a cut at the end of an open word
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

noncomputable def entry (d : D) : D := if w.v d ∈ w.r.L then d else w.turn d

noncomputable def tips : Finset (Strip.End D) :=
  (w.r.exceptional w.turn w.B).image (fun x => trace (w.entry (w.τ x)))

theorem tips_count : w.tips.card ≤ w.k := card_image_le.trans w.hc.left.exceptional_count

theorem entry_face (d : D) : w.atFace (w.entry d) = w.atFace d := by
  rw [entry]
  split
  · rfl
  exact Shape.same_face ..

theorem entry_near (hd : d ∈ w.r.marks) : w.grid.near (w.entry d) := by
  rw [cut.near_iff]
  have he : face w.turn (w.entry d) = w.atFace d := w.entry_face _
  refine ⟨?_,.inr ⟨d,hd,he.symm⟩⟩
  rw [entry]
  split
  · assumption
  rename_i hx
  rw [w.hm.next]
  exact not_not.mp (fun h => w.hc.left.changes_side hd (iff_of_false hx h))

theorem tips_at (hd : d ∈ w.r.marks) (hb : w.atFace (w.τ d) ∈ w.B) :
    w.paint.Rooted w.tips (trace (w.entry d)) := by
  apply w.paint.rooted_self
  refine mem_image.mpr ⟨w.τ d,w.r.mem_exceptional.mpr ⟨(w.hc.left.stable d).mpr hd,hb⟩,?_⟩
  rw [w.hm.inv]

theorem entries (hd : d ∈ w.r.marks) (hb : w.atFace d ∉ w.B)
    (he : w.atFace (w.τ d) ∉ w.B) (hx : w.v d ∈ w.r.L) :
    w.grid.corner (w.entry d) = w.grid.corner (w.entry (w.τ d)) := by
  have hn := fun hy => w.hc.left.changes_side hd (iff_of_true hx hy)
  have ho : w.turn (w.τ d) = w.σ d := by rw [turn,Perm.mul_apply,w.hm.inv]
  have hl := w.entry_near ((w.hc.left.stable d).mpr hd)
  rw [entry,if_neg hn,ho] at hl
  have hp : w.grid.near d := ⟨hx,.inr ⟨d,hd,rfl⟩⟩
  rw [entry,entry,if_pos hx,if_neg hn,ho]
  apply w.grid.across
  exact ⟨hp,fun h => hn ((w.hm.next d) ▸ h.1),fun h => hn h.1,hl,hb,he⟩

theorem entries_both (hd : d ∈ w.r.marks) (hb : w.atFace d ∉ w.B)
    (he : w.atFace (w.τ d) ∉ w.B) :
    w.grid.corner (w.entry d) = w.grid.corner (w.entry (w.τ d)) := by
  by_cases hx : w.v d ∈ w.r.L
  · exact w.entries hd hb he hx
  have hy : w.v (w.τ d) ∈ w.r.L :=
    not_not.mp fun hy => w.hc.left.changes_side hd (iff_of_false hx hy)
  have hh := w.entries ((w.hc.left.stable d).mpr hd) he (by rw [w.hm.inv]; exact hb) hy
  rw [w.hm.inv] at hh
  exact hh.symm
end Scene
end Planar.Sweep.Filter
end
