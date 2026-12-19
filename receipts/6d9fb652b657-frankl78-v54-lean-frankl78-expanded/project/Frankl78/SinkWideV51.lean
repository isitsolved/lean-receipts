import Frankl78.SinkCapV51
import Frankl78.SinkThresholdV51
import Frankl78.SinkRankV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 6000000

theorem sink_wide_v51 (R : Root F) (hk : R.k=35)
    (hn : (activeGround F).card=11) (hh : R.h=26)
    {p q v : α} (hpq : p≠q) (hp : Active F p) (hq : Active F q)
    (hv : ProperImpliesV23 F p v) (hw : ProperImpliesV23 F q v)
    (hv35 : freq F v=35) (hc : (sink00V23 F p q v).card=5)
    (hx : 3≤(sink10V23 F p q).card ∧ (sink10V23 F p q).card≤4)
    (hy : 3≤(sink01V23 F p q).card ∧ (sink01V23 F p q).card≤4)
    (h7 : 7≤(sink10V23 F p q).card+(sink01V23 F p q).card)
    (hGX : Absorbs (lower F v) (sink10V23 F p q))
    (hGY : Absorbs (lower F v) (sink01V23 F p q)) : False := by
  let H := F.filter (fun A=>p∈A ∧ q∈A)
  let W := (((activeGround F).erase p).erase q).erase v
  let G := lower F v
  let C := sink00V23 F p q v
  let X := sink10V23 F p q
  let Y := sink01V23 F p q
  obtain ⟨h8,Q,hQ,hij,ht,hnt⟩ := sink_threshold_v51 R hk hn hh hpq hp hq hv hw
  have hH : H⊆F := Finset.filter_subset _ _
  have hAbs : Absorbs F H := by
    intro A ha T ht
    obtain ⟨hf,hp',hq'⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 _ ha _ hf,
      Finset.mem_union_right _ hp',Finset.mem_union_right _ hq'⟩
  have hU : UC H := fun A ha=>hAbs _ (hH ha)
  have hg : G⊆F := Finset.filter_subset _ _
  have h0 : ∅∈G := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
  have hgm : ∀ A∈G,A⊆W := by
    intro A hA x hx
    obtain ⟨hf,hnot⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_erase.mpr ⟨fun he=>hnot (he ▸ hx),Finset.mem_erase.mpr
      ⟨fun he=>hnot (hw.2 _ hf (he ▸ hx)),Finset.mem_erase.mpr
        ⟨fun he=>hnot (hv.2 _ hf (he ▸ hx)),crown_member_ground hf hx⟩⟩⟩
  have hgc : Absorbs G C := by
    intro A ha T ht
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨hf',hvt,hpt,hqt⟩ := Finset.mem_filter.mp ht
    have hp' : p∉A := fun h=>hn (hv.2 _ hf h)
    have hq' : q∉A := fun h=>hn (hw.2 _ hf h)
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 _ hf _ hf',
      Finset.mem_union_right _ hvt,by simp [hpt,hp'],by simp [hqt,hq']⟩
  have hi : Set.InjOn (fun A=>A∩W) (↑H : Set (Finset α)) := by
    intro A ha B hb he
    obtain ⟨hf,hpa,hqa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hg,hpb,hqb⟩ := Finset.mem_filter.mp hb
    have hva := hv.2 _ hf hpa
    have hvb := hv.2 _ hg hpb
    ext x
    by_cases hpx : x=p
    · simp [hpx,hpa,hpb]
    by_cases hqx : x=q
    · simp [hqx,hqa,hqb]
    by_cases hvx : x=v
    · simp [hvx,hva,hvb]
    have hW : x∈A → x∈W := fun h=>Finset.mem_erase.mpr ⟨hvx,Finset.mem_erase.mpr
      ⟨hqx,Finset.mem_erase.mpr ⟨hpx,crown_member_ground hf h⟩⟩⟩
    have hW' : x∈B → x∈W := fun h=>Finset.mem_erase.mpr ⟨hvx,Finset.mem_erase.mpr
      ⟨hqx,Finset.mem_erase.mpr ⟨hpx,crown_member_ground hg h⟩⟩⟩
    change A∩W=B∩W at he
    exact ⟨fun h=>(Finset.mem_inter.mp (he ▸ (show x∈A∩W from Finset.mem_inter.mpr ⟨h,hW h⟩))).1,
      fun h=>(Finset.mem_inter.mp (he.symm ▸ (show x∈B∩W from Finset.mem_inter.mpr ⟨h,hW' h⟩))).1⟩
  have hW : W⊆activeGround F := fun _ h=>(Finset.mem_erase.mp (Finset.mem_erase.mp
    (Finset.mem_erase.mp h).2).2).2
  have hcard : G.card=36 := by
    have he := Finset.card_filter_add_card_filter_not (s:=F) (fun A=>v∈A)
    change freq F v+G.card=F.card at he
    have := R.size
    omega
  have hpart (f : Finset α→ℕ) : (∑ A∈G,f A)+(∑ A∈C,f A)+(∑ A∈X,f A)+(∑ A∈Y,f A)=∑ A∈F \ H,f A := by
    have hsd : F \ H=F.filter (fun A=>¬(p∈A ∧ q∈A)) := by ext; simp [H];tauto
    rw [hsd]
    unfold G lower C sink00V23 X sink10V23 Y sink01V23
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A ha
    have h1 := hv.2 A ha
    have h2 := hw.2 A ha
    by_cases h3 : v∈A
    · by_cases h4 : p∈A <;> by_cases h5 : q∈A <;> simp [h3,h4,h5]
    · have := mt h1 h3
      have := mt h2 h3
      simp [h3,mt h1 h3,mt h2 h3]
  have hcnt := hpart (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hcnt
  have he := Finset.card_sdiff_add_card_eq_card hH
  have := R.size
  change C.card=5 at hc
  change 7≤X.card+Y.card at h7
  have h23 : H.card≤23 := by omega
  have hcap := sink_cap_v51 R hk hH hU hAbs hW h8 hi hQ hij ht hnt hg hgm hcard h23
  have hlo := sink_rank_v51 R hg (lower_UC R.minimal.1.1 v) h0 hgm h8 hcard hc hx hy hgc hGX hGY
  have hsum := hpart (fun A=>(A∩W).card)
  unfold X Y C at *
  omega

theorem root_no_shared_sink_v51 {F : Family α} (R : Root F)
    (hk35 : R.k=35) (hn11 : (activeGround F).card=11) (hh26 : R.h=26) {p q v : α} (hpq : p≠q)
    (hp : Active F p) (hq : Active F q)
    (himp : ProperImpliesV23 F p v) (hjmp : ProperImpliesV23 F q v) : False := by
  classical
  let C := sink00V23 F p q v
  let X := sink10V23 F p q
  let Y := sink01V23 F p q
  let G := lower F v
  let D := X∪Y
  let S := F\D
  have hv : Active F v := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,himp.2 T hT hpT⟩
  have hv5 := root_pairs R v hv
  rw [←sources_eq_doubles] at hv5
  have hc5 : 5≤C.card := sink00_five_v23 himp hjmp hv5
  have hp5 := root_pairs R p hp
  rw [←sources_eq_doubles] at hp5
  have hu5 : 5≤D.card := sink_singletons_five_v23 hpq hp5
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro T hT hU
    exact (Finset.mem_filter.mp hU).2.2 (Finset.mem_filter.mp hT).2.1
  have hCX : Disjoint C X := by
    apply Finset.disjoint_left.mpr
    intro T hT hU
    exact (Finset.mem_filter.mp hT).2.2.1 (Finset.mem_filter.mp hU).2.1
  have hCY : Disjoint C Y := by
    apply Finset.disjoint_left.mpr
    intro T hT hU
    exact (Finset.mem_filter.mp hT).2.2.2 (Finset.mem_filter.mp hU).2.1
  have hD : D⊆column F v := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT|hT
    · obtain ⟨hTF,ht,_⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hTF,himp.2 T hTF ht⟩
    · obtain ⟨hTF,ht,_⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hTF,hjmp.2 T hTF ht⟩
  have hsub : D⊆F := fun T hT=>(Finset.mem_filter.mp (hD hT)).1
  have hDX : column F v\column F q=C∪X := by
    ext T
    simp only [C,X,sink00V23,sink10V23,column,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨⟨hT,hvT⟩,hn⟩
      have hqT : q∉T := fun h=>hn ⟨hT,h⟩
      by_cases hpT : p∈T
      · exact Or.inr ⟨hT,hpT,hqT⟩
      · exact Or.inl ⟨hT,hvT,hpT,hqT⟩
    · rintro (⟨hT,hvT,_,hn⟩|⟨hT,hpT,hn⟩)
      · exact ⟨⟨hT,hvT⟩,fun h=>hn h.2⟩
      · exact ⟨⟨hT,himp.2 T hT hpT⟩,fun h=>hn h.2⟩
  have hDY : column F v\column F p=C∪Y := by
    ext T
    simp only [C,Y,sink00V23,sink01V23,column,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨⟨hT,hvT⟩,hn⟩
      have hpT : p∉T := fun h=>hn ⟨hT,h⟩
      by_cases hqT : q∈T
      · exact Or.inr ⟨hT,hqT,hpT⟩
      · exact Or.inl ⟨hT,hvT,hpT,hqT⟩
    · rintro (⟨hT,hvT,hn,_⟩|⟨hT,hqT,hn⟩)
      · exact ⟨⟨hT,hvT⟩,fun h=>hn h.2⟩
      · exact ⟨⟨hT,hjmp.2 T hT hqT⟩,fun h=>hn h.2⟩
  have hqsub : column F q⊆column F v := by
    intro T hT; obtain ⟨hTF,hqT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTF,hjmp.2 T hTF hqT⟩
  have hpsub : column F p⊆column F v := by
    intro T hT; obtain ⟨hTF,hpT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTF,himp.2 T hTF hpT⟩
  have hxgap := Finset.card_sdiff_add_card_eq_card hqsub
  have hygap := Finset.card_sdiff_add_card_eq_card hpsub
  rw [hDX,Finset.card_union_of_disjoint hCX] at hxgap
  rw [hDY,Finset.card_union_of_disjoint hCY] at hygap
  change C.card+X.card+freq F q=freq F v at hxgap
  change C.card+Y.card+freq F p=freq F v at hygap
  have hpmin := R.zLeast p hp
  have hqmin := R.zLeast q hq
  have hzh : freq F R.z=R.h := (upper_card F R.z).symm
  have hvc := root_cap R v
  have hx3 : X.card≤4 := by omega
  have hy3 : Y.card≤4 := by omega
  have hu : D.card=X.card+Y.card := Finset.card_union_of_disjoint hXY
  have hXN : X.Nonempty := Finset.card_pos.mp (by omega)
  have hYN : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro T hTC hTD
    rcases Finset.mem_union.mp hTD with hTX|hTY
    · exact (Finset.disjoint_left.mp hCX) hTC hTX
    · exact (Finset.disjoint_left.mp hCY) hTC hTY
  have hCDsub : C∪D⊆column F v := by
    intro T hT
    rcases Finset.mem_union.mp hT with hTC|hTD
    · obtain ⟨hTF,hvT,_,_⟩ := Finset.mem_filter.mp hTC
      exact Finset.mem_filter.mpr ⟨hTF,hvT⟩
    · exact hD hTD
  have h10 := Finset.card_le_card hCDsub
  rw [Finset.card_union_of_disjoint hCD] at h10
  change C.card+D.card≤freq F v at h10
  have hk : 10≤R.k := by omega
  have hX : UC X := by
    intro A hA B hB
    obtain ⟨hAF,hAp,hAq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBp,hBq⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAp,hAq,hBq]⟩
  have hY : UC Y := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAp⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBp⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAq,hAp,hBp]⟩
  have hGX : Absorbs G X := by
    intro A hA B hB
    obtain ⟨hAF,hAv⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBp,hBq⟩ := Finset.mem_filter.mp hB
    have hAq : q∉A := fun h=>hAv (hjmp.2 A hAF h)
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBp,hAq,hBq]⟩
  have hGY : Absorbs G Y := by
    intro A hA B hB
    obtain ⟨hAF,hAv⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBp⟩ := Finset.mem_filter.mp hB
    have hAp : p∉A := fun h=>hAv (himp.2 A hAF h)
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBq,hAp,hBp]⟩
  have hSiff : ∀ T, T∈S ↔ T∈F ∧ (p∈T↔q∈T) := by
    intro T
    simp only [S,D,X,Y,sink10V23,sink01V23,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have hS : UC S := by
    intro A hA B hB
    obtain ⟨hAF,hAeq⟩ := (hSiff A).mp hA
    obtain ⟨hBF,hBeq⟩ := (hSiff B).mp hB
    refine (hSiff (A∪B)).mpr ⟨R.minimal.1.1 A hAF B hBF,?_⟩
    simp only [Finset.mem_union]; tauto
  have hGsub : G⊆S := by
    intro T hT
    obtain ⟨hTF,hTv⟩ := Finset.mem_filter.mp hT
    refine (hSiff T).mpr ⟨hTF,?_⟩
    have h1 : p∉T := fun h=>hTv (himp.2 T hTF h)
    have h2 : q∉T := fun h=>hTv (hjmp.2 T hTF h)
    tauto
  have hop : ∀ x, OperandClass S (fun T=>T∈G ∧ x∈T) := by
    intro x A hA B hB hab
    obtain ⟨_,hnot⟩ := Finset.mem_filter.mp hab.1
    have hAF := ((hSiff A).mp hA).1
    have hBF := ((hSiff B).mp hB).1
    have hA' : A∈G := Finset.mem_filter.mpr ⟨hAF,fun h=>hnot (Finset.mem_union.mpr (Or.inl h))⟩
    have hB' : B∈G := Finset.mem_filter.mpr ⟨hBF,fun h=>hnot (Finset.mem_union.mpr (Or.inr h))⟩
    rcases Finset.mem_union.mp hab.2 with h|h
    · exact Or.inl ⟨hA',h⟩
    · exact Or.inr ⟨hB',h⟩
  have hDv : column D v=D := by
    ext T
    simp only [column,Finset.mem_filter]
    exact ⟨And.left,fun ht=>⟨ht,(Finset.mem_filter.mp (hD ht)).2⟩⟩
  have hvcount := freq_sdiff_exact_v8 hsub v
  have hvcount' : freq S v+D.card=freq F v := by
    unfold freq at hvcount
    rw [hDv] at hvcount
    exact hvcount
  have hvS : freq S v≤R.k-D.card := by omega
  have hout : ∀ y, ¬Active G y → freq S y≤R.k+2-D.card := by
    intro y hy
    have hcol : column S y⊆column S v := by
      intro T hT
      obtain ⟨hTS,hyT⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_filter.mpr ⟨hTS,?_⟩
      apply Classical.byContradiction; intro hn
      exact hy ⟨T,Finset.mem_filter.mpr ⟨((hSiff T).mp hTS).1,hn⟩,hyT⟩
    have h := Finset.card_le_card hcol
    change freq S y≤freq S v at h
    omega
  have hav : ∀ x, freq S x=R.k-2 → D.card-4≤freq G x := by
    intro x hx
    have hcol : column S x⊆column G x∪column S v := by
      intro T hT
      obtain ⟨hTS,hxT⟩ := Finset.mem_filter.mp hT
      by_cases hvT : v∈T
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hTS,hvT⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨((hSiff T).mp hTS).1,hvT⟩,hxT⟩))
    have h := Finset.card_le_card hcol
    have h' := Finset.card_union_le (column G x) (column S v)
    change freq S x≤(column G x∪column S v).card at h
    change (column G x∪column S v).card≤freq G x+freq S v at h'
    omega
  by_cases hu6 : D.card≤6
  · exact sink_two_fibre_packet_v23 R.minimal R.size hk (root_cap R) hX hY hXN hYN
      hGX hGY hXY hsub ⟨hu5,hu6⟩ hS hGsub hop hout hav
  have hv35 : freq F v=35 := by omega
  have hc : C.card=5 := by omega
  have hX34 : 3≤X.card ∧ X.card≤4 := by omega
  have hY34 : 3≤Y.card ∧ Y.card≤4 := by omega
  have hD7 : 7≤X.card+Y.card := by omega
  clear hGsub hop hout hav hS h10 hCDsub hvS hvcount' hvcount hSiff
  exact sink_wide_v51 R hk35 hn11 hh26 hpq hp hq himp hjmp hv35 hc hX34 hY34
    hD7 hGX hGY


theorem root_pred_gap9_v51 (R : Root F) (hk : R.k=35)
    (hn : (activeGround F).card=11) (hh : R.h=26) (v : α) :
    (impPredV23 F v).card≤1 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp h
  obtain ⟨hp,hv⟩ := mem_impPred_v23.mp hp
  obtain ⟨hq,hw⟩ := mem_impPred_v23.mp hq
  exact root_no_shared_sink_v51 R hk hn hh hpq (mem_activeGround.mp hp) (mem_activeGround.mp hq) hv hw
#print axioms root_pred_gap9_v51
end Frankl78
