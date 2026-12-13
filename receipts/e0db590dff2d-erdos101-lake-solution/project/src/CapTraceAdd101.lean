import CapTraceRecord101
namespace CapTraceAdd101
open Filter Classical
noncomputable section

open CapVal101 CapAuxRows101 CapChart101 CapBits101 CapAD101
  CapTraceChart101 CapTraceThin101 CapChordData101 CapTracePair101 CapDiagonal101
open Finset
set_option maxHeartbeats 1200000
variable {K:Type} [Field K] {W:Board K} {e f:Edge} {D:ℕ}
    {s:Style} {j:Target W D} (C:Chart W) {E T:Finset Edge}

def padded (S:Finset Ref) (u:Ref→ℂ) (a:Ref) : ℂ × ℂ :=
  if a∈S then (u a,0) else ((Encodable.encode a:ℂ),1)

theorem pad_inj (S:Finset Ref) (u:Ref→ℂ) (hu:Set.InjOn u S) :
    Function.Injective (padded S u) := by
  intro a b h
  unfold padded at h
  split at h <;> split at h
  · exact hu (by assumption) (by assumption) (congrArg Prod.fst h)
  · exact (zero_ne_one (congrArg Prod.snd h)).elim
  · exact (one_ne_zero (congrArg Prod.snd h)).elim
  exact Encodable.encode_injective (Nat.cast_injective (R:=ℂ) (congrArg Prod.fst h))

theorem extend {u:Edge→Ref} {m:Ref→ℂ} {p:ℂ→ℂ}
    (hi:∀i∈T,∀k∈T,m (u i)=m (u k) → u i=u k) (hp:Set.InjOn p (T.image (m ∘ u))) :
    ∃g:Ref→ℂ × ℂ, Function.Injective g ∧ ∀i∈T,g (u i)=(p (m (u i)),0) := by
  refine ⟨padded (T.image u) (p ∘ m),pad_inj _ _ ?_,fun i h=>by simp [padded,mem_image_of_mem u h]⟩
  intro a ha b hb h
  obtain ⟨i,hi',rfl⟩:=mem_image.mp ha
  obtain ⟨k,hk',rfl⟩:=mem_image.mp hb
  exact hi _ hi' _ hk' (hp (mem_image_of_mem _ hi') (mem_image_of_mem _ hk') h)

theorem additive (sub:∀e∈T,e∈works W) {g h r:ℂ→ℂ}
    (hg:Set.InjOn g (T.image (s.X C))) (hh:Set.InjOn h (T.image (s.Z C)))
    (hr:Set.InjOn r (T.image (Style.P C)))
    (eq:∀e∈T,g (s.X C e)+h (s.Z C e)=r (Style.P C e)) :
    ∃l:Ref→ℂ × ℂ,Additive W.ids T.toList s.perm (s.shuffle ∘ W.role) l := by
  obtain ⟨x,ix,ex⟩:=extend (m:=C.x) (u:=s.x)
    (fun e he f hf=>C.xinj (s.lands (sub e he)).1 (s.lands (sub f hf)).1) hg
  obtain ⟨z,iz,ez⟩:=extend (m:=C.x) (u:=s.z)
    (fun e he f hf=>C.xinj (s.lands (sub e he)).2.1 (s.lands (sub f hf)).2.1) hh
  obtain ⟨p,ip,ep⟩:=extend (m:=C.p) (u:=Quad.d)
    (fun e he f hf=>C.pinj (viable (sub e he)).2.2.2 (viable (sub f hf)).2.2.2) hr
  let q:=s.shuffle ∘ W.role
  let l (i:Ref) := if q i=.A then x i else if q i=.B then z i else p i
  refine ⟨l,?_,?_⟩
  · intro a _ b _ _ he h
    change q a=q b at he
    unfold l at h
    rw [he] at h
    split at h
    · exact ix h
    split at h
    · exact iz h
    exact ip h
  intro e he
  have ht:=mem_toList.mp he
  obtain ⟨a,b,c,_⟩:=s.align (sub e ht)
  change q (s.x e)=.A at a
  change q (s.z e)=.B at b
  change q e.d=.C at c
  change l (s.x e)+l (s.z e)=l e.d
  simp only [l,a,b,c,reduceCtorEq,if_true,if_false,ex _ ht,ez _ ht,ep _ ht]
  exact Prod.ext (eq _ ht) (zero_add _)

theorem retained (H:FrameGraph W.ids (works W) W.Y) (sub:∀e∈T,e∈works W) :
    FrameGraph W.ids T.toList W.Y := by
  have h (e:Edge) (he:e∈T.toList):=sub _ (mem_toList.mp he)
  exact ⟨⟨H.g.points,fun i hi=>H.g.properE _ (h i hi),fun i hi=>H.g.vertices _ (h i hi)⟩,
    fun i hi=>H.col _ (h i hi),H.nv,T.nodup_toList,
    fun i hi k hk=>H.uq _ (h i hi) _ (h k hk),fun i hi k hk=>H.apart _ (h i hi) _ (h k hk)⟩

theorem bounded {J:ℕ} (group:NoDenseAdd Ref) (goal:Goal D J) :
    ∃N:ℕ,∀{K:Type} [Field K] {W:Board K},
    FrameGraph W.ids (works W) W.Y → ∀(C:Chart W) (s:Style) (T:Finset Edge),
    (∀e∈T,e∈works W) → N≤W.ids.length →
    Record D W.ids.length T (s.X C) (s.Z C) (Style.P C) C.offset C.Y →
    J*T.card<W.ids.length^2 := by
  obtain ⟨c,n,run⟩:=goal
  obtain ⟨m,small⟩:=group c
  refine ⟨n+m,?_⟩
  intro K _ W H C s T sub big recd
  by_contra! bad
  obtain ⟨E,ht,den,g,h,r,hg,hh,hr,eq⟩:=run (by omega) bad recd
  have withE (e:Edge) (he:e∈E):=sub _ (ht he)
  obtain ⟨l,hl⟩:=additive C withE hg hh hr eq
  have low:=small (by omega) (retained H withE) W.thin
    (fun i hi=>s.reorder (H.g.properE i (withE i (mem_toList.mp hi))))
    (fun i hi=>s.align (withE i (mem_toList.mp hi))) hl
  rw [length_toList] at low
  exact (not_le.mpr low) den


end
end CapTraceAdd101
#print axioms CapTraceAdd101.pad_inj
#print axioms CapTraceAdd101.extend
#print axioms CapTraceAdd101.additive
#print axioms CapTraceAdd101.retained
#print axioms CapTraceAdd101.bounded
