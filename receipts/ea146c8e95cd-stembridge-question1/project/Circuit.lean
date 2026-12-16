import Finite
namespace Orbit
noncomputable section
open Cho Classical Sum
set_option linter.unusedVariables false
variable {s t : Board} {b k : Bool} {z : Int} {r : Spin s t} {i j : Nat}
abbrev PI (s : Board) (z : Int) := DP s z ⊕ PP s true z true
abbrev CI (s : Board) (z : Int) := DC s z ⊕ CC s true z true
abbrev CO (s : Board) (z : Int) := DC s z ⊕ PP s true z true
def pin (x : PI s z) : Perm s := Sum.elim (fun p => p.val.val) Subtype.val x
def cin (x : CI s z) : Paint s := Sum.elim (fun p => p.val.val) Subtype.val x
def splitP (s : Board) (z : Int) : Iso (PI s z) (PP s true z false) where
  f x := ⟨pin x,by
    cases x with
    | inl p => exact ⟨(cleanWt p.val.property true).trans p.property,by simp [Allow]⟩
    | inr p => exact ⟨p.property.1,by simp [Allow]⟩⟩
  g p := if h : Clean p.val then inl ⟨⟨p.val,h⟩,(cleanWt h true).symm.trans p.property.1⟩
    else inr ⟨p.val,p.property.1,fun _ => Nat.pos_of_ne_zero (mt moving_clean.mp h)⟩
  gf x := by
    cases x with
    | inl p => simp [pin,p.val.property]; rfl
    | inr p =>
      have h := p.property.2 rfl
      have u : ¬Clean p.val := fun a => by have := moving_clean.mpr a; omega
      simp [pin,u]
  fg x := by split <;> rfl

theorem levelDense {c : Paint s} (h : Dense c) : level true c=c.wt := by
  simp [level,colored_dense.mpr h,bonus]
def splitC (s : Board) (z : Int) : Iso (CI s z) (CC s true z false) where
  f x := ⟨cin x,by
    cases x with
    | inl p => exact ⟨(levelDense p.val.property).trans p.property,by simp [Allow]⟩
    | inr p => exact ⟨p.property.1,by simp [Allow]⟩⟩
  g p := if h : Dense p.val then inl ⟨⟨p.val,h⟩,(levelDense h).symm.trans p.property.1⟩
    else inr ⟨p.val,p.property.1,fun _ => Nat.pos_of_ne_zero (mt colored_dense.mp h)⟩
  gf x := by
    cases x with
    | inl p => simp [cin,p.val.property]; rfl
    | inr p =>
      have h := p.property.2 rfl
      have u : ¬Dense p.val := fun a => by have := colored_dense.mpr a; omega
      simp [cin,u]
  fg x := by split <;> rfl

def arrow (ne : s.l ≠ []) (z : Int) : Iso (PP s true (z+1) false) (PP s false z false) where
  f p := ⟨inc p.val,by
    have h := dec_wt (inc p.val) ne
    rw [show dec (inc p.val)=p.val from (shift _).fg _,p.property.1] at h
    exact ⟨by omega,by simp [Allow]⟩⟩
  g p := ⟨dec p.val,by rw [dec_wt _ ne,p.property.1]; simp [Allow]⟩
  gf p := Subtype.ext ((shift _).fg _)
  fg p := Subtype.ext ((shift _).gf _)
def unSlot (s : Board) (b : Bool) (z : Int) : Iso (CC s b z false) (Slot s b z) :=
  ⟨fun p => ⟨p.val,p.property.1⟩,fun p => ⟨p.val,p.property,by simp [Allow]⟩,fun _ => rfl,fun _ => rfl⟩

variable {scope : Board → Int → Prop}
structure Ready (scope : Board → Int → Prop) (s : Board) (z : Int) : Prop where
  ne : s.l ≠ []
  low : Can scope s false z false
  high : Can scope s true (z+1) true

def half (d : Solution scope) (h : Ready scope s z) : Iso (PI s (z+1)) (CI s (z+1)) :=
  (splitP s _).thenI ((arrow h.ne z).thenI ((bundle d h.low).thenI
    ((unSlot _ _ _).thenI ((tick h.ne z).thenI
      ((unSlot _ _ _).rev.thenI (splitC _ _).rev)))))
def bridge (d : Solution scope) (h : Ready scope s z) : Iso (CO s (z+1)) (CI s (z+1)) :=
  (Iso.same _).both (bundle d h.high)
def circuit (d : Solution scope) (h : Ready scope s z) : Iso (PI s (z+1)) (CO s (z+1)) :=
  (half d h).thenI (bridge d h).rev
theorem hit (d : Solution scope) (h : Ready scope s z) (x : PI s (z+1)) :
    cin ((bridge d h).f ((circuit d h).f x)) =
    ((tick h.ne z).f ((unSlot _ _ _).f
      ((bundle d h.low).f ((arrow h.ne z).f ((splitP s _).f x))))).val := by
  change cin ((bridge d h).f ((bridge d h).g ((half d h).f x)))=_
  rw [Iso.fg]
  exact congrArg Subtype.val ((splitC s (z+1)).fg _)
end
end Orbit
