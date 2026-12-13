import CapTraceThin101
namespace CapTracePair101
open Filter Classical
noncomputable section

open CapVal101 CapAuxRows101 CapChart101 CapBits101 CapAD101
  CapTraceChart101 CapTraceThin101 CapChordData101
open Finset
set_option maxHeartbeats 1300000
abbrev Edge := Quad Ref

inductive Style where
  | ab | ac | bc

namespace Style
def x : Style → Edge→Ref
  | .ab | .ac => Quad.a
  | .bc => Quad.b
def z : Style → Edge→Ref
  | .ab => Quad.b
  | .ac | .bc => Quad.c
def w : Style → Edge→Ref
  | .ab => Quad.c
  | .ac => Quad.b
  | .bc => Quad.a

def perm (s:Style) (e:Edge) : CapBall101.Four Ref := ⟨s.x e,s.z e,e.d,s.w e⟩
def shuffle : Style→Role→Role
  | _,.D => .C
  | .ab,.A | .ac,.A | .bc,.B => .A
  | .ab,.B | .ac,.C | .bc,.C => .B
  | .ab,.C | .ac,.B | .bc,.A => .D

variable {K:Type} [Field K] {W:Board K} {e f:Edge} {D:ℕ}
    (s:Style) (j:Target W D) (C:Chart W)

def accepts (s:Style) (j:Target W D) (e:Edge) :=
  hit j (s.x e) ∧ hit j (s.z e) ∧ ¬hit j e.d

theorem reorder (he:proper e) : CapBall101.Reorder (CapBall101.convert e) (s.perm e) := by
  simp [proper] at he
  cases s <;> simp [CapBall101.Reorder,CapBall101.convert,CapRoles101.Quad.Distinct,
    CapRoles101.Quad.Uses,perm,x,z,w] <;> grind

theorem align (he:e∈works W) : (s.perm e).Aligned (s.shuffle ∘ W.role) := by
  obtain ⟨a,b,c,d⟩:=labels W he
  cases s <;> simp [CapRoles101.Quad.Aligned,Positioned,perm,x,z,w,a,b,c,d,shuffle]

theorem lands (he:e∈works W) : live W (s.x e) ∧ live W (s.z e) ∧ sky W e.d ∧
    W.role (s.x e)≠W.role (s.z e) := by
  obtain ⟨ha,hb,hc,hd⟩:=viable he
  obtain ⟨a,b,c,_⟩:=labels W he
  cases s <;> simp [x,z,ha,hb,hc,hd,a,b,c]

theorem gap (he:e∈works W) : W.x (s.x e)≠W.x (s.z e) := by
  obtain ⟨a,b,_,ne⟩:=s.lands he
  exact W.away _ a.1 _ b.1 a.2 b.2 ne

theorem two [Infinite K] (he:e∈works W) (h:s.accepts j e) : 2≤j.1.deg := by
  obtain ⟨a,b,d,_⟩:=s.lands he
  obtain ⟨r,ra,rb,rc⟩:=along he
  apply many j a b d h.1 h.2.1 h.2.2 (s.gap he) (r:=r)
  · cases s <;> assumption
  cases s <;> assumption

theorem lines (he:e∈works W) : C.Y (C.x (s.x e))=C.p e.d*C.x (s.x e)+C.offset e ∧
    C.Y (C.x (s.z e))=C.p e.d*C.x (s.z e)+C.offset e := by
  obtain ⟨a,b,c⟩:=C.marks_on he
  cases s <;> simp [x,z,a,b,c]

theorem edge (e:Edge) : (s.x e,s.z e)∈edges e ∧ (s.x e,e.d)∈edges e ∧
    (s.z e,e.d)∈edges e := by cases s <;> simp [x,z,edges]

def X (s:Style) (C:Chart W) : Edge→ℂ := C.x ∘ s.x
def Z (s:Style) (C:Chart W) : Edge→ℂ := C.x ∘ s.z
def P (C:Chart W) (e:Edge) : ℂ := C.p e.d

theorem pairs (he:e∈works W) (hf:f∈works W) :
    (s.X C e=s.X C f → s.Z C e=s.Z C f → e=f) ∧
    (s.X C e=s.X C f → P C e=P C f → e=f) ∧
    (s.Z C e=s.Z C f → P C e=P C f → e=f) := by
  obtain ⟨a,b,d,_⟩:=s.lands he
  obtain ⟨u,v,w,_⟩:=s.lands hf
  obtain ⟨xz,xp,zp⟩:=s.edge e
  obtain ⟨xz',xp',zp'⟩:=s.edge f
  refine ⟨fun h k=>unique W _ he _ hf _ xz ?_,fun h k=>unique W _ he _ hf _ xp ?_,
    fun h k=>unique W _ he _ hf _ zp ?_⟩
  · rwa [C.xinj a u h,C.xinj b v k]
  · rwa [C.xinj a u h,C.pinj d w k]
  rwa [C.xinj b v h,C.pinj d w k]

end Style


end
end CapTracePair101
#print axioms CapTracePair101.Style.reorder
#print axioms CapTracePair101.Style.align
#print axioms CapTracePair101.Style.lands
#print axioms CapTracePair101.Style.two
#print axioms CapTracePair101.Style.lines
#print axioms CapTracePair101.Style.pairs
