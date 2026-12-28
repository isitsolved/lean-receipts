import StairDeletions

namespace Stair
open Finset
set_option maxHeartbeats 4000000
variable {t : Profile} {q r : ℕ}

abbrev End := Bool × ℕ
abbrev Arc := End × End

def Allowed (t : Profile) (z : Arc) :=
  z.1.2<t z.1.1 ∧ z.2.2<t z.2.1 ∧ Far z.1.1 z.1.2 z.2.1 z.2.2

abbrev Arcs (t : Profile) := {z : Arc // Allowed t z}
abbrev BlockCode (t : Profile) := Bool × ↥(extraPairs (t false) (t true))

def orderedCode (tag i j : ℕ) : Arc :=
  if tag=0 then ((false,i),(false,j)) else
  if tag=1 then ((true,i),(true,j)) else ((false,i),(true,j))

def orient (b : Bool) (x : Arc) := if b then x.swap else x

def orientedCode (x : BlockCode t) : Arc :=
  orient x.1 (orderedCode x.2.val.1 x.2.val.2.1 x.2.val.2.2)

theorem code_allowed (x : BlockCode t) : Allowed t (orientedCode x) := by
  obtain ⟨b,⟨⟨tag,i,j⟩,h⟩⟩ := x
  rw [extra_pairs_mem] at h
  rcases h with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;> cases b <;>
    simp [orientedCode,orderedCode,orient,Allowed,Far] <;> omega

def readArc (z : Arc) : Bool × ℕ × ℕ × ℕ :=
  let i := z.1.2
  let j := z.2.2
  if z.1.1=z.2.1 then
    (decide (j<i),if z.1.1 then 1 else 0,min i j,max i j)
  else if z.1.1 then (true,2,j,i) else (false,2,i,j)

theorem code_recover (x : BlockCode t) : readArc (orientedCode x) = (x.1,x.2.val) := by
  obtain ⟨b,⟨⟨tag,i,j⟩,h⟩⟩ := x
  rw [extra_pairs_mem] at h
  rcases h with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;> cases b <;>
    simp [orientedCode,orderedCode,orient,readArc] <;> omega

theorem code_surj (x : Arcs t) : ∃ y : BlockCode t, orientedCode y=x.val := by
  obtain ⟨⟨⟨c,i⟩,⟨d,j⟩⟩,h⟩ := x
  change i<t c ∧ j<t d ∧ Far c i d j at h
  cases c <;> cases d
  · simp [Far] at h
    rcases h.2.2 with h'|h'
    · exact ⟨(false,⟨(0,i,j),(extra_pairs_mem _ _ _ _ _).mpr (by simp;omega)⟩),rfl⟩
    · exact ⟨(true,⟨(0,j,i),(extra_pairs_mem _ _ _ _ _).mpr (by simp;omega)⟩),rfl⟩
  · exact ⟨(false,⟨(2,i,j),(extra_pairs_mem _ _ _ _ _).mpr (by simp;omega)⟩),rfl⟩
  · exact ⟨(true,⟨(2,j,i),(extra_pairs_mem _ _ _ _ _).mpr (by simp;omega)⟩),rfl⟩
  · simp [Far] at h
    rcases h.2.2 with h'|h'
    · exact ⟨(false,⟨(1,i,j),(extra_pairs_mem _ _ _ _ _).mpr (by simp;omega)⟩),rfl⟩
    · exact ⟨(true,⟨(1,j,i),(extra_pairs_mem _ _ _ _ _).mpr (by simp;omega)⟩),rfl⟩

noncomputable def codeEquiv (t : Profile) : BlockCode t ≃ Arcs t := by
  refine Equiv.ofBijective (fun x => ⟨orientedCode x,code_allowed x⟩) ⟨?_,?_⟩
  · intro x y h
    have he : orientedCode x = orientedCode y := congrArg Subtype.val h
    have hh := congrArg readArc he
    rw [code_recover,code_recover] at hh
    obtain ⟨e,f⟩ := Prod.mk.inj hh
    exact Prod.ext e (Subtype.ext f)
  · intro x
    obtain ⟨y,h⟩ := code_surj x
    exact ⟨y,Subtype.ext h⟩

abbrev CliqueExtras (q r : ℕ) (t : Profile) :=
  {z : Vertex q r × Vertex q r // join z.1 z.2 = core t ∧ ¬ordinary z.1 z.2}

def realizeArc (hb : Budget q r) (ht : Critical q r t) (x : Arcs t) : CliqueExtras q r t :=
  ⟨(deletion hb ht x.val.1.1 x.val.1.2 x.property.1,
    deletion hb ht x.val.2.1 x.val.2.2 x.property.2.1),
    (deletion_extra hb ht x.property.1 x.property.2.1).mpr x.property.2.2⟩

theorem realize_bijective (hb : Budget q r) (ht : Critical q r t) :
    Function.Bijective (realizeArc hb ht) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    have h₁ := deletion_unique hb ht x.property.1 y.property.1 (congrArg Prod.fst he)
    have h₂ := deletion_unique hb ht x.property.2.1 y.property.2.1 (congrArg Prod.snd he)
    exact Subtype.ext (Prod.ext (Prod.ext h₁.1 h₁.2) (Prod.ext h₂.1 h₂.2))
  · rintro ⟨⟨x,y⟩,he,hn⟩
    change join x y = core t at he
    have hx : cells x ⊆ core t := by rw [←he];exact subset_union_left
    have hy : cells y ⊆ core t := by rw [←he];exact subset_union_right
    obtain ⟨c,i,hi,rfl⟩ := deletion_recovers hb ht hx
    obtain ⟨d,j,hj,rfl⟩ := deletion_recovers hb ht hy
    have hf := (deletion_extra hb ht hi hj).mp ⟨he,hn⟩
    exact ⟨⟨((c,i),(d,j)),hi,hj,hf⟩,rfl⟩

noncomputable def extraEquiv (hb : Budget q r) (ht : Critical q r t) :
    BlockCode t ≃ CliqueExtras q r t :=
  (codeEquiv t).trans (Equiv.ofBijective _ (realize_bijective hb ht))

#print axioms extraEquiv
end Stair

