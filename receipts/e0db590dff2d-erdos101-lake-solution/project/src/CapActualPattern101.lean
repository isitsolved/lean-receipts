import CapAnchorForms101

namespace CapAnchorForms101
open CapAD101 CapBall101 CapVal101 CapAffineProject101 CapAffineSplit101
open CapChart101 (Role)
noncomputable section
open Classical
set_option autoImplicit false
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
    {s : List V} {L E : List (Quad V)} {X : V → U} {role : V → Role}
    {q : Quad V → Four V} {f g : U →ₗ[F] F} {x y : V → F}
/-- Subtract one reference line. Any other direction remains
detectable. There is no additional rank or no-five premise. -/
def subtract (dir : V → Prop) (x y : V → F) (m b : F) (a : V) :=
  if dir a then y a-m else y a-m*x a-b

theorem actual_split (dir : V → Prop) (pointed : ∀ i ∈ L,
    ¬dir (q i).a ∧ ¬dir (q i).b ∧ ¬dir (q i).c ∧ dir (q i).d)
    (inc : ∀ i ∈ L, Incides x y (q i)) (mem : ∀ i∈L, (q i).InList s)
    (hv : CapLabels101.Repeats L (fun i => (q i).d))
    (hinj : ∀ a∈s, ∀ b∈s, dir a → dir b → y a=y b → a=b) :
    ∃ z, CapAffineSplit101.Split s L q x z := by
  obtain ⟨i,hi,j,hj,ne⟩ := hv
  obtain ⟨B,ha,hb,hc⟩ := inc i hi
  let m := y (q i).d
  refine ⟨subtract dir x y m B,?_,?_,?_⟩
  · obtain ⟨fa,fb,fc,fd⟩ := pointed i hi
    exact ⟨i,hi,by simp [subtract,fa,m,ha],by simp [subtract,fb,m,hb],
      by simp [subtract,fc,m,hc],by simp [subtract,fd,m]⟩
  · refine ⟨(q j).d,(mem j hj).2.2.2,?_⟩
    rw [subtract,if_pos (pointed j hj).2.2.2]
    intro hz
    exact ne (hinj _ (mem i hi).2.2.2 _ (mem j hj).2.2.2
      (pointed i hi).2.2.2 (pointed j hj).2.2.2 (sub_eq_zero.mp hz).symm)
  · intro e he
    obtain ⟨b,ea,eb,ec⟩ := inc e he
    obtain ⟨fa,fb,fc,fd⟩ := pointed e he
    refine ⟨b-B,?_,?_,?_⟩
    · rw [subtract,if_neg fa,subtract,if_pos fd,ea];ring
    · rw [subtract,if_neg fb,subtract,if_pos fd,eb];ring
    · rw [subtract,if_neg fc,subtract,if_pos fd,ec];ring
theorem actual_pattern [Infinite F] (h : Rows s E X F) (incl : L ⊆ E)
    (fam : Family s L q) (aligned : ∀ i ∈ L, (q i).Aligned role)
    (order : ∀ i ∈ L, Reorder (convert i) (q i))
    (pointed : ∀ i ∈ L, Pointed f X (q i)) :
    ∃ x : V → F, Pattern s L q role x := by
  obtain ⟨g,hg,sep⟩ := chart h f
  obtain ⟨u,_,slopes⟩ := chart h g
  refine ⟨coord f g X,fam,aligned,?_,?_⟩
  · have clean {z} (hz : CapAffineProject101.Finite L q z) : z ∈ s ∧ f (X z) ≠ 0 := by
      obtain ⟨i,hi,hz⟩ := hz
      obtain ⟨fa,fb,fc,_⟩ := pointed i hi
      obtain ⟨ma,mb,mc,_⟩ := fam.member i hi
      rcases hz with rfl|rfl|rfl
      · exact ⟨ma,fa⟩
      · exact ⟨mb,fb⟩
      exact ⟨mc,fc⟩
    intro a b ha hb he
    exact congrArg role (sep _ (clean ha).1 _ (clean hb).1 (clean ha).2 (clean hb).2 he)
  · intro t ht r hr _ rich mem
    refine actual_split (y:=ordinate f g u X) (fun a => f (X a) = 0)
      (fun i hi => pointed i (hr hi)) (fun i hi => ?_) mem rich.2.2.2 ?_
    · exact incident h hg u (incl (hr hi)) (order i (hr hi))
        (fam.member i (hr hi)) (pointed i (hr hi))
    · intro a ha b hb fa fb he
      rw [ordinate,if_pos fa,ordinate,if_pos fb] at he
      exact slopes _ (ht ha) _ (ht hb) (hg _ (ht ha)) (hg _ (ht hb)) he

def Mixed (X : V → U) (f : U →ₗ[F] F) (e : Quad V) :=
  ∃ a b, attends e a ∧ attends e b ∧ f (X a) = 0 ∧ f (X b) ≠ 0

theorem reorder_actual (h : Rows s E X F) {e : Quad V} (he : e∈E) (hp : proper e)
    (mix : Mixed X f e) : ∃ q, Reorder (convert e) q ∧ Pointed f X q := by
  obtain ⟨d,b,hd,hb,fd,fb⟩ := mix
  have all (a) (ha : attends e a) (ne : a ≠ d) : f (X a) ≠ 0 := by
    intro hz
    obtain ⟨r,t,eq⟩ := h.line e he a d b ha hd hb ne
    apply fb
    rw [eq,map_add,map_smul,map_smul,fd,hz,smul_zero,smul_zero,add_zero]
  have dis := convert_distinct hp
  simp only [convert,CapRoles101.Quad.Distinct] at dis
  rcases hd with rfl|rfl|rfl|rfl
  · refine ⟨⟨e.b,e.c,e.d,e.a⟩,?_,?_⟩
    · simp only [Reorder,convert,CapRoles101.Quad.Uses,CapRoles101.Quad.Distinct];grind
    · simp only [Pointed]
      exact ⟨all _ (.inr (.inl rfl)) dis.1.symm, all _ (.inr (.inr (.inl rfl))) dis.2.1.symm,
        all _ (.inr (.inr (.inr rfl))) dis.2.2.1.symm,fd⟩
  · refine ⟨⟨e.a,e.c,e.d,e.b⟩,?_,?_⟩
    · simp only [Reorder,convert,CapRoles101.Quad.Uses,CapRoles101.Quad.Distinct];grind
    · simp only [Pointed]
      exact ⟨all _ (.inl rfl) dis.1,all _ (.inr (.inr (.inl rfl))) dis.2.2.2.1.symm,
        all _ (.inr (.inr (.inr rfl))) dis.2.2.2.2.1.symm,fd⟩
  · refine ⟨⟨e.a,e.b,e.d,e.c⟩,?_,?_⟩
    · simp only [Reorder,convert,CapRoles101.Quad.Uses,CapRoles101.Quad.Distinct];grind
    · simp only [Pointed]
      exact ⟨all _ (.inl rfl) dis.2.1,all _ (.inr (.inl rfl)) dis.2.2.2.1,
        all _ (.inr (.inr (.inr rfl))) dis.2.2.2.2.2.symm,fd⟩
  · exact ⟨convert e,⟨convert_distinct hp,fun _ hw => hw⟩,all _ (.inl rfl) dis.2.2.1,
      all _ (.inr (.inl rfl)) dis.2.2.2.2.1,all _ (.inr (.inr (.inl rfl))) dis.2.2.2.2.2,fd⟩
open CapBinary101 (sub_choose mem_choose)

theorem extract [Infinite F] (h : Rows s E X F) (f : U→ₗ[F]F)
    (he : E.Nodup) (hp : ∀ e∈E, proper e)
    (hm : ∀ e∈E, e.a∈s ∧ e.b∈s ∧ e.c∈s ∧ e.d∈s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) :
    ∃ (L : List (Quad V)) (q : Quad V → Four V) (role : V → Role) (x : V → F),
      L.Sublist E ∧ (∀ i∈L,Reorder (convert i) (q i)) ∧
      Pattern s L q role x ∧ pop E (Mixed X f) ≤ (256*256)*L.length := by
  let P := Mixed X f
  have sub := sub_choose E P
  obtain ⟨r,hr,hb,fam⟩ := directed_family (s:=s) (he.sublist sub)
    (fun e he => hp _ (sub.subset he)) (fun e he => hm _ (sub.subset he))
    (fun e he u hu' => hu e (sub.subset he) u (sub.subset hu'))
  have ex (e : Quad V) : ∃ q, e∈r → Reorder (convert e) q ∧ Pointed f X q := by
    by_cases hash : e∈r
    · obtain ⟨hE,hmix⟩ := (mem_choose E P).mp (hr.subset hash)
      obtain ⟨q,hq⟩ := reorder_actual h hE (hp e hE) hmix
      exact ⟨q,fun _ => hq⟩
    exact ⟨convert e,fun hh => False.elim (hash hh)⟩
  choose q hq using ex
  have fam' : Family s r q := fam.relabel (fun e h => (hq e h).1.1) (fun e h => (hq e h).1.2)
  obtain ⟨role,L,hL,sz,al⟩ := CapRoles101.coherent_roles s r q fam'.member fam'.distinct
  have le := hL.trans (hr.trans sub)
  have qr := fun i hi => (hq i (hL.subset hi)).1
  obtain ⟨x,pat⟩ := actual_pattern h le.subset (fam'.sub hL) al qr (fun i hi => (hq i (hL.subset hi)).2)
  rw [select_length] at hb
  exact ⟨L,q,role,x,le,qr,pat,by unfold P at hb;omega⟩
end
end CapAnchorForms101
#print axioms CapAnchorForms101.actual_split
#print axioms CapAnchorForms101.actual_pattern
#print axioms CapAnchorForms101.reorder_actual
#print axioms CapAnchorForms101.extract
