import CapTraceChart101
namespace CapTraceThin101
open Filter Classical
noncomputable section

open CapVal101 CapTraceForm101 CapAuxRows101 CapChart101 CapBits101 CapAD101
  CapTraceChart101 CapChordData101
open Finset
set_option maxHeartbeats 1200000

variable {K:Type} [Field K] [Infinite K] {W:Board K} {a b:Ref} {e:Quad Ref} {D:ℕ}
  {ι:Type} {F:Finset ι} {u:ι→Ref}
abbrev Target (W:Board K) (D:ℕ) := Atom W.ids (row W) plane D
def hit (j:Target W D) (a:Ref) := zeros (row W) j.1 a
variable (C:Chart W) (j:Target W D)

omit [Infinite K] in
theorem transport (ha:live W a) (hz:hit j a) :
    CapTraceAtom101.val j.1 (CapTraceAtom101.affine C.t (abscissa W C.t a) (W.y a))=0 := by
  rw [←affine_row ha]
  exact hz

theorem curved (h:∀i∈F,live W (u i) ∧ hit j (u i)) :
    Curve D F (C.x ∘ u) C.Y := by
  obtain ⟨p,hp,hd,all⟩:=CapTraceField101.curve j.1 C.φ C.t
  refine ⟨p,hp,hd,fun i hi=>?_⟩
  obtain ⟨ha,hz⟩:=h i hi
  rw [Function.comp_apply,Chart.x,C.at_x _ ha]
  exact all _ _ (transport C j ha hz)

omit [Infinite K] in
theorem reflect {m z:ℂ} (hu:∀x∈F,live W (u x))
    (h:∀x∈F,C.Y (C.x (u x))=m*C.x (u x)+z) (hh:1<(F.image (C.x ∘ u)).card) :
    ∃p q:K,C.φ p=m ∧ C.φ q=z := by
  obtain ⟨x,hx,y,hy,ne⟩:=one_lt_card.mp hh
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨k,hk,rfl⟩:=mem_image.mp hy
  simp only [Function.comp_apply,Chart.x] at ne
  have e₁:=(C.at_x _ (hu _ hi)).symm.trans (h _ hi)
  have e₂:=(C.at_x _ (hu _ hk)).symm.trans (h _ hk)
  unfold Chart.x at e₁ e₂
  let p:=(W.y (u i)-W.y (u k))/(abscissa W C.t (u i)-abscissa W C.t (u k))
  have hp:C.φ p=m:=by
    unfold p
    rw [map_div₀,map_sub,map_sub,e₁,e₂]
    exact (div_eq_iff (sub_ne_zero.mpr ne)).mpr (by ring)
  exact ⟨p,W.y (u i)-p*abscissa W C.t (u i),hp,by rw [map_sub,map_mul,hp,e₁];ring⟩

theorem thin (hd:2≤j.1.deg) (h:∀i∈F,live W (u i) ∧ hit j (u i)) :
    Thin D C.Y (F.image (C.x ∘ u)) := by
  intro m z
  let T:=F.filter (fun i=>C.Y (C.x (u i))=m*C.x (u i)+z)
  have eq : line C.Y (F.image (C.x ∘ u)) m z=T.image (C.x ∘ u):=by
    ext x
    simp [line,T];grind
  rw [eq]
  by_contra! hc
  have force : j.1.deg < (T.image (C.x ∘ u)).card := j.1.cap.trans_lt hc
  obtain ⟨p,q,hp,hq⟩:=reflect C (u:=u) (F:=T) (m:=m) (z:=z)
    (fun i hi=>(h i (mem_filter.mp hi).1).1) (fun _ hi=>(mem_filter.mp hi).2) (by omega)
  let s:=T.image (abscissa W C.t ∘ u)
  have sz : j.1.deg<s.card := by
    have size : T.image (C.x ∘ u) = s.image C.φ := by unfold s;rw [image_image];rfl
    rw [size] at force
    exact force.trans_le card_image_le
  have fire (x:K) (hx:x∈s) :
      CapTraceAtom101.val j.1 (CapTraceAtom101.affine C.t x (p*x+q))=0 := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨mem,he⟩:=mem_filter.mp hi
    obtain ⟨ha,hz⟩:=h i mem
    have eq:W.y (u i)=p*abscissa W C.t (u i)+q := by
      apply C.φ.injective
      rw [map_add,map_mul,hp,hq,←C.at_x _ ha]
      exact he
    rw [Function.comp_apply,←eq]
    exact transport _ _ ha hz
  have t:=(CapTraceAtom101.line j C.t p q s sz fire).1
  omega

theorem many (ha:live W a) (hb:live W b) (hd:sky W e.d)
    (xa:hit j a) (xb:hit j b) (xd:¬hit j e.d) (ne:W.x a≠W.x b)
    {r:K} (ya:W.y a=W.y e.d*W.x a+r) (yb:W.y b=W.y e.d*W.x b+r) :
    2≤j.1.deg := by
  by_contra! low
  let s:Finset K:={W.x a,W.x b}
  have sz:j.1.deg<s.card:=by simp [s,ne];omega
  have at_point (i:Ref) (hi:live W i) (zi:hit j i) (eq:W.y i=W.y e.d*W.x i+r) :
      CapTraceAtom101.val j.1 (CapTraceAtom101.affine 0 (W.x i) (W.y e.d*W.x i+r))=0 := by
    rw [←eq]
    have p:=affine_row hi 0
    simp only [abscissa,zero_mul,add_zero] at p
    rw [←p]
    exact zi
  have fire (x:K) (hx:x∈s) :
      CapTraceAtom101.val j.1 (CapTraceAtom101.affine 0 x (W.y e.d*x+r))=0 := by
    rcases mem_insert.mp hx with rfl|h
    · exact at_point _ ha xa ya
    rw [mem_singleton.mp h]
    exact at_point _ hb xb yb
  apply xd
  apply ((CapTraceAtom101.line j 0 (W.y e.d) r s sz fire).2 (row W e.d)).mpr
  rw [sky_row hd]
  simp [CapTraceAtom101.dir]

theorem sky_count (ha:live W a) (hz:hit j a) (S:Finset Ref)
    (h:∀i∈S,sky W i ∧ hit j i) : S.card ≤ D := by
  have inj:Set.InjOn W.y S := by
    intro i hi k hk
    obtain ⟨u,w⟩:=(h i hi).1
    obtain ⟨v,z⟩:=(h k hk).1
    exact W.dirs i u k v w z
  rw [←card_image_of_injOn inj]
  refine le_trans (CapTraceAtom101.directions j _ ?_ (z:=row W a) hz ?_) j.1.cap
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    rw [←sky_row (h i hi).1]
    exact (h i hi).2
  rw [(CapAuxRows101.affine W ha.2).2.2]
  exact one_ne_zero


end
end CapTraceThin101
#print axioms CapTraceThin101.transport
#print axioms CapTraceThin101.curved
#print axioms CapTraceThin101.reflect
#print axioms CapTraceThin101.thin
#print axioms CapTraceThin101.many
#print axioms CapTraceThin101.sky_count
