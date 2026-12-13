import CapTracePair101
namespace CapTraceRecord101
open Filter Classical
noncomputable section

open CapVal101 CapAuxRows101 CapChart101 CapBits101 CapAD101
  CapTraceChart101 CapTraceThin101 CapChordData101 CapTracePair101
open Finset
set_option maxHeartbeats 1200000
variable {K:Type} [Field K] {W:Board K} {e f:Edge} {D:ℕ}
    {s:Style} {j:Target W D} (C:Chart W) {E T:Finset Edge}

theorem representatives {α β:Type} [Nonempty α] [DecidableEq α] [DecidableEq β]
    (S:Finset α) (f:α→β) : ∃T⊆S, Set.InjOn f T ∧ (S.image f).card=T.card := by
  choose! g h using (fun x (hx:x∈S.image f)=>mem_image.mp hx)
  refine ⟨(S.image f).image g,?_,?_,(card_image_of_injOn ?_).symm⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    exact (h _ hx).1
  · intro i hi k hk eq
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hk
    rw [(h _ hx).2,(h _ hy).2] at eq
    rw [eq]
  intro x hx y hy eq
  exact (h _ hx).2.symm.trans ((congrArg f eq).trans (h _ hy).2)

def tag (C:Chart W) (e:Edge) := (C.offset e,Style.P C e)

theorem prune (sub:∀e∈E,e∈works W)
    (thinX:Thin D C.Y (E.image (s.X C))) :
    ∃T⊆E,Set.InjOn (tag C) T ∧ E.card≤D*T.card := by
  let : Nonempty Edge:=⟨⟨default,default,default,default⟩⟩
  obtain ⟨T,ht,inj,card⟩:=representatives E (tag C)
  refine ⟨T,ht,inj,?_⟩
  rw [←card]
  apply card_le_mul_card_image_of_maps_to (fun _ hi=>mem_image_of_mem (tag C) hi)
  intro b _
  apply le_trans _ (thinX b.2 b.1)
  apply card_le_card_of_injOn (s.X C)
  · intro e he
    obtain ⟨a,h⟩:=mem_filter.mp he
    rw [←h]
    exact mem_filter.mpr ⟨mem_image_of_mem _ a,(s.lines C (sub _ a)).1⟩
  intro e he f hf h
  obtain ⟨a,b⟩:=mem_filter.mp he
  obtain ⟨c,d⟩:=mem_filter.mp hf
  exact (s.pairs C (sub _ a) (sub _ c)).2.1 h (congrArg Prod.snd (b.trans d.symm))

theorem upper {f:Edge→Ref} (g:Ref→ℂ) (h:∀e∈E,f e∈W.ids) :
    (E.image (g ∘ f)).card≤W.ids.length := by
  rw [←image_image]
  apply card_image_le.trans
  apply le_trans _ (List.toFinset_card_le W.ids)
  apply card_le_card
  intro a ha
  obtain ⟨e,he,rfl⟩:=mem_image.mp ha
  exact List.mem_toFinset.mpr (h e he)

theorem record [Infinite K] (sub:∀e∈E,e∈works W) (test:∀e∈E,s.accepts j e)
    (big:E.Nonempty) : ∃T⊆E,E.card≤D*T.card ∧
    Record D W.ids.length T (s.X C) (s.Z C) (Style.P C) C.offset C.Y := by
  obtain ⟨e,he⟩:=big
  have hd:=s.two j (sub _ he) (test _ he)
  have hx (i) (hi:i∈E):live W (s.x i) ∧ hit j (s.x i) := ⟨(s.lands (sub _ hi)).1,(test _ hi).1⟩
  have hz (i) (hi:i∈E):live W (s.z i) ∧ hit j (s.z i) :=
    ⟨(s.lands (sub _ hi)).2.1,(test _ hi).2.1⟩
  obtain ⟨T,ht,inj,size⟩:=prune (s:=s) C sub (thin C j hd hx)
  have x (i) (hi:i∈T):=hx i (ht hi)
  have z (i) (hi:i∈T):=hz i (ht hi)
  have mem (i) (hi:i∈T):=sub i (ht hi)
  refine ⟨T,ht,size,upper (W:=W) (f:=s.x) C.x (fun i hi=>(x _ hi).1.1),
    upper (W:=W) (f:=s.z) C.x (fun i hi=>(z _ hi).1.1),
    upper (W:=W) (f:=Quad.d) C.p (fun i hi=>(viable (mem _ hi)).2.2.2.1),
    ?_,?_,?_,inj,?_,fun i hi=>(s.lines C (mem _ hi)).1,fun i hi=>(s.lines C (mem _ hi)).2,
    thin C j hd x,thin C j hd z,curved C j x,curved C j z⟩
  · exact fun i hi k hk h=>(s.pairs C (mem _ hi) (mem _ hk)).1
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact fun i hi k hk h=>(s.pairs C (mem _ hi) (mem _ hk)).2.1
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact fun i hi k hk h=>(s.pairs C (mem _ hi) (mem _ hk)).2.2
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  intro i hi eq
  exact s.gap (mem _ hi) (congrArg W.x (C.xinj (x i hi).1 (z i hi).1 eq))


end
end CapTraceRecord101
#print axioms CapTraceRecord101.representatives
#print axioms CapTraceRecord101.prune
#print axioms CapTraceRecord101.upper
#print axioms CapTraceRecord101.record
