import Frankl78.ThreeHitDirect

namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 1800000

/-- Three maximal projections: the whole geometric proof, with three
private groups and three groups seen in exactly two selected anchors. -/
theorem three_max_support_v20 {K : Family α} {W C D E : Finset α}
    (hcap : ∀ b∈W,freq K b≤3) (hj : CrownJoinV13 K W)
    (hC : MaxProjectionV13 K W C) (hD : MaxProjectionV13 K W D) (hE : MaxProjectionV13 K W E)
    (hCD : C∩W≠D∩W) (hCE : C∩W≠E∩W) (hDE : D∩W≠E∩W)
    (hcover : ∀ T∈K,T∩W⊆C∩W ∨ T∩W⊆D∩W ∨ T∩W⊆E∩W) :
    (coveredRows K W).card≤9 := by
  classical
  let P : Family α := {C,D,E}
  let G := K\P
  let a1 := (W∩C)\(D∪E)
  let a2 := (W∩D)\(C∪E)
  let a3 := (W∩E)\(C∪D)
  let b1 := (W∩D∩E)\C
  let b2 := (W∩C∩E)\D
  let b3 := (W∩C∩D)\E
  let B := G.filter (fun T : Finset α =>∀ x∈a1∪a2∪a3,x∉T)
  let N1 := coveredRows G a1
  let N2 := coveredRows G a2
  let N3 := coveredRows G a3
  let Q1 := coveredRows B b1
  let Q2 := coveredRows B b2
  let Q3 := coveredRows B b3
  have cd : C≠D := fun e=>hCD (by rw [e])
  have ce : C≠E := fun e=>hCE (by rw [e])
  have de : D≠E := fun e=>hDE (by rw [e])
  have hPK : P⊆K := by
    intro T hT
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with rfl|rfl|rfl
    · exact hC.1
    · exact hD.1
    · exact hE.1
  have hG : G⊆K := Finset.sdiff_subset
  have hB : B⊆G := Finset.filter_subset _ _
  have hs1 : a1⊆W\(D∪E) := by intro x hx; simp [a1,Finset.mem_sdiff] at hx ⊢; tauto
  have hs2 : a2⊆W\(C∪E) := by intro x hx; simp [a2,Finset.mem_sdiff] at hx ⊢; tauto
  have hs3 : a3⊆W\(C∪D) := by intro x hx; simp [a3,Finset.mem_sdiff] at hx ⊢; tauto
  have ha1 := le_trans (Finset.card_le_card hs1) (max_pair_v20 hj hD hE hDE.symm)
  have ha2 := le_trans (Finset.card_le_card hs2) (max_pair_v20 hj hC hE hCE.symm)
  have ha3 := le_trans (Finset.card_le_card hs3) (max_pair_v20 hj hC hD hCD.symm)
  have cap (x : α) (_hw : x∈W) : freq G x+freq P x=freq K x := freq_split_v20 hPK x
  have pa1 : ∀ x∈a1,freq G x≤2 := by
    intro x hx
    have h := (hcap x (by simp [a1] at hx; exact hx.1.1))
    have ht := cap x (by simp [a1] at hx; exact hx.1.1)
    have hp : freq P x=1 := by
      have hC' : x∈C := by simp [a1] at hx; exact hx.1.2
      have hD' : x∉D := by simp [a1] at hx; exact hx.2.1
      have hE' : x∉E := by simp [a1] at hx; exact hx.2.2
      simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hC',hD',hE']
    omega
  have pa2 : ∀ x∈a2,freq G x≤2 := by
    intro x hx
    have h := hcap x (by simp [a2] at hx; exact hx.1.1)
    have ht := cap x (by simp [a2] at hx; exact hx.1.1)
    have hp : freq P x=1 := by
      have hD' : x∈D := by simp [a2] at hx; exact hx.1.2
      have hC' : x∉C := by simp [a2] at hx; exact hx.2.1
      have hE' : x∉E := by simp [a2] at hx; exact hx.2.2
      simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hD',hC',hE']
    omega
  have pa3 : ∀ x∈a3,freq G x≤2 := by
    intro x hx
    have h := hcap x (by simp [a3] at hx; exact hx.1.1)
    have ht := cap x (by simp [a3] at hx; exact hx.1.1)
    have hp : freq P x=1 := by
      have hE' : x∈E := by simp [a3] at hx; exact hx.1.2
      have hC' : x∉C := by simp [a3] at hx; exact hx.2.1
      have hD' : x∉D := by simp [a3] at hx; exact hx.2.2
      simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hE',hC',hD']
    omega
  have pb1 : ∀ x∈b1,freq G x≤1 := by
    intro x hx
    have h := hcap x (by simp [b1] at hx; exact hx.1.1)
    have ht := cap x (by simp [b1] at hx; exact hx.1.1)
    have hp : freq P x=2 := by
      have hC' : x∉C := by simp [b1] at hx; exact hx.2
      have hD' : x∈D := by simp [b1] at hx; exact hx.1.2.1
      have hE' : x∈E := by simp [b1] at hx; exact hx.1.2.2
      simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hC',hD',hE']
    omega
  have pb2 : ∀ x∈b2,freq G x≤1 := by
    intro x hx
    have h := hcap x (by simp [b2] at hx; exact hx.1.1)
    have ht := cap x (by simp [b2] at hx; exact hx.1.1)
    have hp : freq P x=2 := by
      have hC' : x∈C := by simp [b2] at hx; exact hx.1.2.1
      have hD' : x∉D := by simp [b2] at hx; exact hx.2
      have hE' : x∈E := by simp [b2] at hx; exact hx.1.2.2
      simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hC',hD',hE']
    omega
  have pb3 : ∀ x∈b3,freq G x≤1 := by
    intro x hx
    have h := hcap x (by simp [b3] at hx; exact hx.1.1)
    have ht := cap x (by simp [b3] at hx; exact hx.1.1)
    have hp : freq P x=2 := by
      have hC' : x∈C := by simp [b3] at hx; exact hx.1.2.1
      have hD' : x∈D := by simp [b3] at hx; exact hx.1.2.2
      have hE' : x∉E := by simp [b3] at hx; exact hx.2
      simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hC',hD',hE']
    omega
  have hb1 : b1⊆W\C := by intro x hx; simp [b1] at hx ⊢; tauto
  have hb2 : b2⊆W\D := by intro x hx; simp [b2] at hx ⊢; tauto
  have hb3 : b3⊆W\E := by intro x hx; simp [b3] at hx ⊢; tauto
  have hn1 : N1.card≤2 := private_group_cap_v20 ha1 pa1
  have hn2 : N2.card≤2 := private_group_cap_v20 ha2 pa2
  have hn3 : N3.card≤2 := private_group_cap_v20 ha3 pa3
  have qb {I M : Finset α} (hI : I⊆W\M) (hm : MaxProjectionV13 K W M)
      (hp : ∀ x∈I,freq G x≤1) : (coveredRows B I).card≤2 := by
    apply near_group_count_v20 (q:=1) (fun x hx=>le_trans (freq_mono hB x) (hp x hx))
    intro T hT
    exact omitted_group_near_v20 hj hm hI (covered_mono_v20 (fun T ht=>hG (hB ht)) (fun x h=>h) hT)
  have hq1 : Q1.card≤2 := qb hb1 hC pb1
  have hq2 : Q2.card≤2 := qb hb2 hD pb2
  have hq3 : Q3.card≤2 := qb hb3 hE pb3
  have row_not_B {T : Finset α} {x : α} (ht : T∈G) (hx : x∈a1∪a2∪a3) (hxt : x∈T) : T∉B := by
    intro h
    exact (Finset.mem_filter.mp h).2 x hx hxt
  have one {I M T : Finset α} {x : α} (hm : MaxProjectionV13 K W M)
      (hI : I⊆W\M) (hp : ∀ y∈I,freq G y≤1)
      (ht : T∈G) (hw : x∈W) (hx : x∈a1∪a2∪a3) (hxt : x∈T) (hxm : x∉M) :
      (coveredRows B I).card≤1 := by
    exact one_budget_after_near_v20 hB ht (row_not_B ht hx hxt) hp
      (external_group_near_v20 hj hm hI (hG ht) hw hxt hxm)
  have zero {I M T : Finset α} {x y : α} (hm : MaxProjectionV13 K W M)
      (hI : I⊆W\M) (hp : ∀ z∈I,freq G z≤1) (ht : T∈G)
      (hx : x∈a1∪a2∪a3) (hxw : x∈W) (hxt : x∈T) (hxm : x∉M)
      (hyw : y∈W) (hym : y∉M) (hyt : y∉T) (hyi : y∉I) : (coveredRows B I).card=0 := by
    exact one_budget_after_full_v20 hB ht (row_not_B ht hx hxt) hp
      (external_group_full_v20 hj hm hI (hG ht) hxw hxt hxm hyw hym hyt hyi)
  have h1 : 0<N1.card → Q2.card≤1 ∧ Q3.card≤1 := by
    intro hn
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hn
    obtain ⟨ht,x,hx,hxt⟩ := covered_iff_v20.mp hT
    have hx' : x∈a1∪a2∪a3 := by simp [hx]
    have hW : x∈W := by simp [a1] at hx; exact hx.1.1
    exact ⟨one hD hb2 pb2 ht hW hx' hxt (by simp [a1] at hx; exact hx.2.1),
      one hE hb3 pb3 ht hW hx' hxt (by simp [a1] at hx; exact hx.2.2)⟩
  have h2 : 0<N2.card → Q1.card≤1 ∧ Q3.card≤1 := by
    intro hn
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hn
    obtain ⟨ht,x,hx,hxt⟩ := covered_iff_v20.mp hT
    have hx' : x∈a1∪a2∪a3 := by simp [hx]
    have hW : x∈W := by simp [a2] at hx; exact hx.1.1
    exact ⟨one hC hb1 pb1 ht hW hx' hxt (by simp [a2] at hx; exact hx.2.1),
      one hE hb3 pb3 ht hW hx' hxt (by simp [a2] at hx; exact hx.2.2)⟩
  have h3 : 0<N3.card → Q1.card≤1 ∧ Q2.card≤1 := by
    intro hn
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hn
    obtain ⟨ht,x,hx,hxt⟩ := covered_iff_v20.mp hT
    have hx' : x∈a1∪a2∪a3 := by simp [hx]
    have hW : x∈W := by simp [a3] at hx; exact hx.1.1
    exact ⟨one hC hb1 pb1 ht hW hx' hxt (by simp [a3] at hx; exact hx.2.1),
      one hD hb2 pb2 ht hW hx' hxt (by simp [a3] at hx; exact hx.2.2)⟩
  have contained1 {T : Finset α} {x : α} (hT : T∈G) (hx : x∈a1) (hxt : x∈T) : T∩W⊆C∩W := by
    have hw : x∈W := by simp [a1] at hx; exact hx.1.1
    have hm : x∈T∩W := Finset.mem_inter.mpr ⟨hxt,hw⟩
    rcases hcover T (hG hT) with h|h|h
    · exact h
    · have hd := (Finset.mem_inter.mp (h hm)).1
      simp [a1] at hx; exact False.elim (hx.2.1 hd)
    · have he := (Finset.mem_inter.mp (h hm)).1
      simp [a1] at hx; exact False.elim (hx.2.2 he)
  have contained2 {T : Finset α} {x : α} (hT : T∈G) (hx : x∈a2) (hxt : x∈T) : T∩W⊆D∩W := by
    have hw : x∈W := by simp [a2] at hx; exact hx.1.1
    have hm : x∈T∩W := Finset.mem_inter.mpr ⟨hxt,hw⟩
    rcases hcover T (hG hT) with h|h|h
    · have hc := (Finset.mem_inter.mp (h hm)).1
      simp [a2] at hx; exact False.elim (hx.2.1 hc)
    · exact h
    · have he := (Finset.mem_inter.mp (h hm)).1
      simp [a2] at hx; exact False.elim (hx.2.2 he)
  have h12 : 0<N1.card → 0<N2.card → Q3.card=0 := by
    intro hn hm
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hn
    obtain ⟨ht,x,hx,hxt⟩ := covered_iff_v20.mp hT
    obtain ⟨U,hU⟩ := Finset.card_pos.mp hm
    obtain ⟨hu,y,hy,hyu⟩ := covered_iff_v20.mp hU
    have hw : y∈W := by simp [a2] at hy; exact hy.1.1
    have hyT : y∉T := by
      intro h
      have hc := (Finset.mem_inter.mp (contained1 ht hx hxt (Finset.mem_inter.mpr ⟨h,hw⟩))).1
      simp [a2] at hy; exact hy.2.1 hc
    exact zero hE hb3 pb3 ht (by simp [hx]) (by simp [a1] at hx; exact hx.1.1) hxt
      (by simp [a1] at hx; exact hx.2.2) hw (by simp [a2] at hy; exact hy.2.2) hyT (by intro hb; simp [a2,b3] at hy hb; exact hy.2.1 hb.1.2.1)
  have h13 : 0<N1.card → 0<N3.card → Q2.card=0 := by
    intro hn hm
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hn
    obtain ⟨ht,x,hx,hxt⟩ := covered_iff_v20.mp hT
    obtain ⟨U,hU⟩ := Finset.card_pos.mp hm
    obtain ⟨hu,y,hy,hyu⟩ := covered_iff_v20.mp hU
    have hw : y∈W := by simp [a3] at hy; exact hy.1.1
    have hyT : y∉T := by
      intro h
      have hc := (Finset.mem_inter.mp (contained1 ht hx hxt (Finset.mem_inter.mpr ⟨h,hw⟩))).1
      simp [a3] at hy; exact hy.2.1 hc
    exact zero hD hb2 pb2 ht (by simp [hx]) (by simp [a1] at hx; exact hx.1.1) hxt
      (by simp [a1] at hx; exact hx.2.1) hw (by simp [a3] at hy; exact hy.2.2) hyT (by intro hb; simp [a3,b2] at hy hb; exact hy.2.1 hb.1.2.1)
  have h23 : 0<N2.card → 0<N3.card → Q1.card=0 := by
    intro hn hm
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hn
    obtain ⟨ht,x,hx,hxt⟩ := covered_iff_v20.mp hT
    obtain ⟨U,hU⟩ := Finset.card_pos.mp hm
    obtain ⟨hu,y,hy,hyu⟩ := covered_iff_v20.mp hU
    have hw : y∈W := by simp [a3] at hy; exact hy.1.1
    have hyT : y∉T := by
      intro h
      have hd := (Finset.mem_inter.mp (contained2 ht hx hxt (Finset.mem_inter.mpr ⟨h,hw⟩))).1
      simp [a3] at hy; exact hy.2.2 hd
    exact zero hC hb1 pb1 ht (by simp [hx]) (by simp [a2] at hx; exact hx.1.1) hxt
      (by simp [a2] at hx; exact hx.2.1) hw (by simp [a3] at hy; exact hy.2.1) hyT (by intro hb; simp [a3,b1] at hy hb; exact hy.2.2 hb.1.2.1)
  have h6 : N1.card+N2.card+N3.card+Q1.card+Q2.card+Q3.card≤6 :=
    three_max_arithmetic_v20 hn1 hn2 hn3 hq1 hq2 hq3 h1 h2 h3 h12 h13 h23
  have hsub : coveredRows G W⊆((((N1∪N2)∪N3)∪Q1)∪Q2)∪Q3 := by
    intro T ht
    obtain ⟨hTG,x,hx,hxT⟩ := covered_iff_v20.mp ht
    by_cases hn : T∈N1∨T∈N2∨T∈N3
    · simp only [Finset.mem_union]
      rcases hn with h|h|h
      · exact .inl (.inl (.inl (.inl (.inl h))))
      · exact .inl (.inl (.inl (.inl (.inr h))))
      · exact .inl (.inl (.inl (.inr h)))
    · have htB : T∈B := by
        apply Finset.mem_filter.mpr
        refine ⟨hTG,?_⟩
        intro y hy hyT
        simp only [Finset.mem_union] at hy
        rcases hy with (hy|hy)|hy
        · exact hn (Or.inl (covered_iff_v20.mpr ⟨hTG,y,hy,hyT⟩))
        · exact hn (Or.inr (Or.inl (covered_iff_v20.mpr ⟨hTG,y,hy,hyT⟩)))
        · exact hn (Or.inr (Or.inr (covered_iff_v20.mpr ⟨hTG,y,hy,hyT⟩)))
      have hh : x∈b1∨x∈b2∨x∈b3 := by
        have hseen : x∈C∨x∈D∨x∈E := by
          have hm : x∈T∩W := Finset.mem_inter.mpr ⟨hxT,hx⟩
          rcases hcover T (hG hTG) with h|h|h
          · exact Or.inl (Finset.mem_inter.mp (h hm)).1
          · exact Or.inr (Or.inl (Finset.mem_inter.mp (h hm)).1)
          · exact Or.inr (Or.inr (Finset.mem_inter.mp (h hm)).1)
        have hnot : x∉a1∪a2∪a3 := fun h=>(Finset.mem_filter.mp htB).2 x h hxT
        have h3not : ¬(x∈C ∧ x∈D ∧ x∈E) := by
          rintro ⟨hc,hd,he⟩
          have hp : freq P x=3 := by simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,ce,de,hc,hd,he]
          have ht' := cap x hx
          have hf : 0<freq G x := Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨hTG,hxT⟩⟩
          have hc' := hcap x hx
          omega
        by_cases hc : x∈C <;> by_cases hd : x∈D <;> by_cases he : x∈E <;>
          simp [a1,a2,a3,b1,b2,b3,hx,hc,hd,he] at hnot hseen h3not ⊢
      have hh' : T∈Q1∨T∈Q2∨T∈Q3 := by
        rcases hh with h|h|h
        · exact Or.inl (covered_iff_v20.mpr ⟨htB,x,h,hxT⟩)
        · exact Or.inr (Or.inl (covered_iff_v20.mpr ⟨htB,x,h,hxT⟩))
        · exact Or.inr (Or.inr (covered_iff_v20.mpr ⟨htB,x,h,hxT⟩))
      simp only [Finset.mem_union]
      rcases hh' with h|h|h
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h
  have hc := six_cover_v20 hsub
  have hfinal := covered_remove_v20 (K:=K) (P:=P) W
  change (coveredRows K W).card ≤ P.card + (coveredRows G W).card at hfinal
  have hp : P.card=3 := by simp [P,cd,ce,de]
  omega

#print axioms three_max_support_v20
end Frankl78
