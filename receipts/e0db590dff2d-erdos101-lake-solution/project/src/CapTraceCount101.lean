import CapTraceAdd101
namespace CapTraceCount101
open Filter Classical
noncomputable section

open CapVal101 CapAuxRows101 CapAuxHeight101 CapChart101 CapBits101 CapAD101
  CapTraceChart101 CapTraceThin101 CapChordData101 CapTracePair101 CapDiagonal101
open Finset
set_option maxHeartbeats 1200000
variable {K:Type} [Field K] {W:Board K} {e f:Edge} {D:ℕ}
    {s:Style} {j:Target W D} {E T:Finset Edge}

theorem cases4 (h:doubleZero (hit j) e) :
    hit j e.d ∨ Style.ab.accepts j e ∨ Style.ac.accepts j e ∨ Style.bc.accepts j e := by
  obtain ⟨p,hp,a,b⟩:=h
  simp [edges] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Style.accepts,Style.x,Style.z] at * <;> grind

theorem affine_witness (he:e∈works W) (h:doubleZero (hit j) e) :
    ∃a,live W a ∧ hit j a := by
  obtain ⟨p,hp,a,b⟩:=h
  obtain ⟨u,v,w,_⟩:=viable he
  simp [edges] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,u,a⟩
  · exact ⟨_,w,a⟩
  · exact ⟨_,u,a⟩
  · exact ⟨_,v,a⟩
  · exact ⟨_,u,a⟩
  · exact ⟨_,v,a⟩

theorem pair_size (sub:∀e∈E,e∈works W) :
    E.card ≤ W.ids.length*(E.image Quad.d).card := by
  apply le_trans _ (Nat.mul_le_mul_right _ (List.toFinset_card_le W.ids))
  rw [←card_product]
  refine card_le_card_of_injOn (fun e=> (e.a,e.d)) (fun e he=>mem_product.mpr
    ⟨List.mem_toFinset.mpr (legal W (sub _ he)).2.1,mem_image_of_mem _ he⟩) ?_
  intro e he f hf eq
  exact unique W _ (sub _ he) _ (sub _ hf) (e.a,e.d) (by simp [edges]) (by dsimp at eq;rw [eq];simp [edges])

theorem count (E:Finset Edge) (j:Target W D) (test:∀e∈E,doubleZero (hit j) e) :
    E.card≤(E.filter fun e=>hit j e.d).card + (E.filter (Style.ab.accepts j)).card +
      (E.filter (Style.ac.accepts j)).card + (E.filter (Style.bc.accepts j)).card := by
  have sub:E⊆(E.filter fun e=>hit j e.d) ∪ (E.filter (Style.ab.accepts j)) ∪
      (E.filter (Style.ac.accepts j)) ∪ (E.filter (Style.bc.accepts j)):=by
    intro e he
    simp only [mem_union,mem_filter,he,true_and]
    have h:=cases4 (test _ he)
    grind
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))

theorem sky_bound [Infinite K] (sub:∀e∈E,e∈works W) (test:∀e∈E,doubleZero (hit j) e) :
    (E.filter fun e=>hit j e.d).card ≤ W.ids.length*D := by
  by_cases h:E.Nonempty
  · obtain ⟨e,he⟩:=h
    obtain ⟨a,ha,hz⟩:=affine_witness (sub _ he) (test _ he)
    apply le_trans (pair_size (W:=W) (fun i hi=>sub _ (mem_filter.mp hi).1))
    apply Nat.mul_le_mul_left
    apply sky_count j ha hz
    intro b hb
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hb
    exact ⟨(viable (sub _ (mem_filter.mp hi).1)).2.2.2,(mem_filter.mp hi).2⟩
  simp [not_nonempty_iff_eq_empty.mp h]

theorem window_size (W:Board K) : W.marks.length≤W.ids.length^2 := by
  have up:=pair_size (E:=(works W).toFinset) (W:=W) (fun _ hi=>List.mem_toFinset.mp hi)
  have sub:(works W).toFinset.image Quad.d⊆W.ids.toFinset:=by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hi
    exact List.mem_toFinset.mpr (legal W (List.mem_toFinset.mp ha)).2.2.2.2
  rw [List.toFinset_card_of_nodup (nodup W),marks] at up
  rw [pow_two]
  exact up.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (List.toFinset_card_le _)))

theorem four {p n i a b c e:ℕ} (h:i≤a+b+c+e)
    (ha:4*p*a≤n) (hb:4*p*b≤n) (hc:4*p*c≤n) (he:4*p*e≤n) : i*p≤n := by
  have r:=Nat.mul_le_mul_left (4*p) h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,show 4*p*i=4*(i*p) by ring] at r
  omega

theorem sparse (group:NoDenseAdd Ref) (hd:2≤D) (goal:Goal D (4*D^5*D)) :
    ∃N:ℕ,∀{K:Type} [Field K] [Infinite K] {W:Board K},
    FrameGraph W.ids (works W) W.Y → Chart W → N≤W.ids.length → Sparse W D := by
  obtain ⟨N,run⟩:=CapTraceAdd101.bounded group goal
  refine ⟨N+4*D^5*D,?_⟩
  intro K _ _ W H C big j
  let l:=(works W).filter (fun e=>decide (doubleZero (hit j) e))
  let E:=l.toFinset
  have nd:l.Nodup:=(nodup W).filter _
  have valid (e:Edge) (he:e∈E) : e∈works W ∧ doubleZero (hit j) e := by
    simpa only [E,l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] using he
  have one (s:Style) : 4*D^5*(E.filter (s.accepts j)).card≤W.ids.length^2:=by
    by_cases h:(E.filter (s.accepts j)).Nonempty
    · have sub (e) (he:e∈E.filter (s.accepts j)):=(valid _ (mem_filter.mp he).1).1
      obtain ⟨T,ht,size,record⟩:=CapTraceRecord101.record C sub (fun _ he=>(mem_filter.mp he).2) h
      have less:=run H C s T (fun _ h=>sub _ (ht h)) (by omega) record
      rw [Nat.mul_assoc] at less
      exact (Nat.mul_le_mul_left _ size).trans less.le
    simp [not_nonempty_iff_eq_empty.mp h]
  have sky:=sky_bound (j:=j) (E:=E) (fun _ he=>(valid _ he).1) (fun _ he=>(valid _ he).2)
  have up:4*D^5*(E.filter fun e=>hit j e.d).card≤W.ids.length^2:=by
    refine (Nat.mul_le_mul_left _ sky).trans ?_
    rw [pow_two,show 4*D^5*(W.ids.length*D)=4*D^5*D*W.ids.length by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound:=four (count E j (fun _ he=>(valid _ he).2)) up (one .ab) (one .ac) (one .bc)
  unfold E at bound
  rw [List.toFinset_card_of_nodup nd] at bound
  rw [pop_filter]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0<D))).mpr bound


end
end CapTraceCount101
#print axioms CapTraceCount101.cases4
#print axioms CapTraceCount101.affine_witness
#print axioms CapTraceCount101.pair_size
#print axioms CapTraceCount101.sky_bound
#print axioms CapTraceCount101.window_size
#print axioms CapTraceCount101.sparse
