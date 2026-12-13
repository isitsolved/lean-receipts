import CapGridGeom101
namespace CapGridChart101
open Filter Classical
noncomputable section

open Finset CapVal101 CapGridLift101 CapGridGeom101 CapAD101 CapGridRecord101
set_option maxHeartbeats 1000000
variable {ι:Type} {V:List ι} {E:List (Quad ι)} {W:ι→Vec} {a b c:ι} {e f:Quad ι}
  {z:ι→Prop} {T:Finset (Quad ι)} {r:Quad ι→Fin 4→ι}

theorem reorder (hp:proper e) (hd:doubleZero z e) :
    ∃w:Fin 4→ι, (∀i,attends e (w i)) ∧ Function.Injective w ∧
      ∀i:Fin 4,i.val<2 → z (w i) := by
  obtain ⟨⟨a,b⟩,hs,h₁,h₂⟩ := hd
  have h : inner e a b := Or.inl hs
  obtain ⟨ha,hb⟩ := inner_attends h
  have ne : a≠b := by simp [edges] at hs; simp [proper] at hp;grind
  let S := [e.a,e.b,e.c,e.d].toFinset
  have mem (i:ι) : i ∈ S ↔ attends e i := by simp [S,attends]
  have sz : S.card = 4 := List.toFinset_card_of_nodup hp
  have big : 1 < ((S.erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,(mem b).mpr hb⟩),
      card_erase_of_mem ((mem a).mpr ha),sz]; decide
  obtain ⟨c,hc,d,hd,ncd⟩ := one_lt_card.mp big
  obtain ⟨cb,ca,mc⟩ := mem_erase.mp hc |>.imp_right mem_erase.mp
  obtain ⟨db,da,md⟩ := mem_erase.mp hd |>.imp_right mem_erase.mp
  refine ⟨![a,b,c,d],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact (mem _).mp mc
    · exact (mem _).mp md
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i hi
    fin_cases i
    · exact h₁
    · exact h₂
    · contradiction
    · contradiction

variable (H:FrameGraph V E W) (h:View V W)
def slope (h:View V W) (e:Quad ι) := CapArc101.chord h.Y (h.x e.a) (h.x e.b)
def offset (h:View V W) (e:Quad ι) := h.Y (h.x e.b)-slope h e*h.x e.b

include H
theorem affine (he:e∈E) (ha:attends e a) :
    h.Y (h.x a)=slope h e*h.x a+offset h e := by
  obtain ⟨s,t,eq⟩ := H.col _ he _ ha
  have ha' := incident_mem H he ha
  have hx := (H.g.vertices _ he).1
  have hy := (H.g.vertices _ he).2.1
  have ne : h.x e.a≠h.x e.b := by
    intro heq
    have := h.sep _ hx _ hy heq
    have hp := H.g.properE _ he
    simp [proper,this] at hp
  have ho := (h.orient ha' hx hy).mp (span_orient_zero eq)
  unfold CapGridGeom101.det at ho
  unfold offset slope CapArc101.chord
  field_simp [sub_ne_zero.mpr ne]
  linarith

theorem unique (he:e∈E) (hf:f∈E) (ha:attends e a) (hb:attends f b)
    (hs:slope h e = slope h f) (hx:h.x a=h.x b) : e=f := by
  have ha' := affine H h he ha
  rw [hs,hx] at ha'
  have ho : offset h e=offset h f := by linarith [affine H h hf hb]
  by_contra ne
  obtain ⟨t,ht,off⟩ := H.apart _ he _ hf ne
  apply off
  have eq := affine H h he ht
  rw [hs,ho] at eq
  exact h.on_line (incident_mem H he ht) (H.g.vertices _ hf).1 (H.g.vertices _ hf).2.1
    eq (affine H h hf (Or.inl rfl)) (affine H h hf (Or.inr (Or.inl rfl)))

omit H in
theorem edge_list (T:Finset (Quad ι)) (ht:∀e∈T,proper e ∧ doubleZero z e) :
    ∃r:Quad ι→Fin 4→ι, ∀e∈T,(∀i,attends e (r e i)) ∧ Function.Injective (r e) ∧
        ∀i:Fin 4,i.val<2 → z (r e i) := by
  have aux (e:Quad ι) : ∃w:Fin 4→ι, e∈T → (∀i,attends e (w i)) ∧ Function.Injective w ∧
      ∀i:Fin 4,i.val<2 → z (w i) := by
    by_cases he:e∈T
    · obtain ⟨w,hw⟩ := reorder (ht e he).1 (ht e he).2
      exact ⟨w, fun _ => hw⟩
    exact ⟨fun _ => e.a,fun hh => (he hh).elim⟩
  exact Classical.skolem.mp aux

theorem chart (thin:ThinLines V W) {d D:ℕ} (hd:d≤D) {c:ℕ→ℝ}
    (hc:∃j∈(plane d).cols,c j≠0) (sub:∀e∈T,e∈E)
    (hits:∀e∈T,doubleZero (fun a => poly101 d c (W a)=0) e) :
    ∃role:Fin 4→Quad ι→ℝ, Record D V.length T role (slope h) h.Y := by
  obtain ⟨w,hw⟩ := edge_list T fun e he => ⟨H.g.properE _ (sub e he),hits e he⟩
  let u (i:Fin 4) (e:Quad ι) := h.x (w e i)
  have mem (i) (e) (he:e∈T) := incident_mem H (sub e he) ((hw e he).1 i)
  have sm (i) : T.image (u i) ⊆ V.toFinset.image h.x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (mem i e he))
  have ne (i j) (hij:i≠j) (e) (he:e∈T) : u i e≠u j e := fun eq =>
    hij ((hw e he).2.1 (h.sep _ (mem i e he) _ (mem j e he) eq))
  have eq (i) (e) (he:e∈T) : h.Y (u i e) = slope h e*u i e+offset h e :=
    affine H h (sub e he) ((hw e he).1 i)
  have line (i) (j) (e) (he:e∈T) :
      slope h e*(u i e-u j e)=h.Y (u i e)-h.Y (u j e) := by
    rw [eq i e he,eq j e he]
    ring
  refine ⟨u,fun i => ((card_le_card (sm i)).trans card_image_le).trans
    (List.toFinset_card_le _),?_,?_,ne,line,fun i => (h.thin thin).sub (sm i),?_⟩
  · intro i j hij e he f hf hh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    have ef := line i j e he
    have ff := line i j f hf
    rw [h₁,h₂] at ef
    exact unique H h (sub e he) (sub f hf) ((hw e he).1 i) ((hw f hf).1 i)
      (mul_right_cancel₀ (sub_ne_zero.mpr (ne i j hij f hf)) (ef.trans ff.symm)) h₁
  · intro i e he f hf hh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    exact unique H h (sub e he) (sub f hf) ((hw e he).1 i) ((hw f hf).1 i) h₁ h₂
  · intro i hi
    refine ⟨h.l.translated d c,h.l.nonzero hc,(h.l.degree d c).trans hd,?_⟩
    intro e he
    unfold u View.x
    rw [h.eqn _ (mem i e he)]
    exact h.l.vanishes (h.nz _ (mem i e he)) ((hw e he).2.2 i hi)

omit H in
theorem tail {D:ℕ} (hD:2≤D) (bound:Bound D (D^5)) :
    ∃N,CurveTail ℝ ι D N := by
  obtain ⟨N,ok⟩ := bound
  refine ⟨N,?_⟩
  intro V E W H thin big d _ hd c hc
  obtain ⟨h⟩ := view H.g.points
  let P := doubleZero (fun a => poly101 d c (W a)=0)
  let l := E.filter (fun e => decide (P e))
  have nd : l.Nodup := H.nd.filter _
  have valid (e) (he:e∈l.toFinset) : e∈E ∧ P e := by
    simpa only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] using he
  obtain ⟨u,hu⟩ := chart (T:=l.toFinset) H h thin hd hc
    (fun e he => (valid e he).1) (fun e he => (valid e he).2)
  have cnt := ok big hu
  rw [List.toFinset_card_of_nodup nd,mul_comm] at cnt
  rw [pop_filter]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr cnt.le


end
end CapGridChart101
#print axioms CapGridChart101.reorder
#print axioms CapGridChart101.affine
#print axioms CapGridChart101.unique
#print axioms CapGridChart101.chart
#print axioms CapGridChart101.tail
