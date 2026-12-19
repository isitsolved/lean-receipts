import Frankl78.SinkWideV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem source_loss_v53 (R : Root F)
    (hs : ∀ p, Active F p → (impSuccV23 F p).card≤1)
    {p : α} (hp : Active F p) : 5*(impSuccV23 F p).card+freq F p≤R.k := by
  have h1 := hs p hp
  by_cases he : (impSuccV23 F p).Nonempty
  · obtain ⟨v,hv⟩ := he
    have hgap := root_imp_gap_v23 R hp (mem_impSucc_v23.mp hv).2
    have := root_cap R v
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
  simpa using root_cap R p

theorem shared_loss_v53 (R : Root F) (hk0 : 10≤R.k)
    (hs : ∀ p, Active F p → (impSuccV23 F p).card≤1)
    {p q v : α} (hpq : p≠q) (hp : Active F p) (hq : Active F q)
    (himp : ProperImpliesV23 F p v) (hjmp : ProperImpliesV23 F q v) :
    freq F p+freq F q+17≤2*R.k := by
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
  have hu : D.card=X.card+Y.card := Finset.card_union_of_disjoint hXY
  have hXN : X.Nonempty := by
    by_contra hn
    have hi : ProperImpliesV23 F p q := ⟨hpq,fun T ht hpt=>by
      by_contra hqt
      exact hn ⟨T,Finset.mem_filter.mpr ⟨ht,hpt,hqt⟩⟩⟩
    exact hjmp.1 (Finset.card_le_one.mp (hs p hp) q
      (mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hq,hi⟩) v
      (mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hv,himp⟩))
  have hYN : Y.Nonempty := by
    by_contra hn
    have hi : ProperImpliesV23 F q p := ⟨hpq.symm,fun T ht hqt=>by
      by_contra hpt
      exact hn ⟨T,Finset.mem_filter.mpr ⟨ht,hqt,hpt⟩⟩⟩
    exact himp.1 (Finset.card_le_one.mp (hs q hq) p
      (mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hp,hi⟩) v
      (mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hv,hjmp⟩))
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
  · exact False.elim (sink_two_fibre_packet_v23 R.minimal R.size hk (root_cap R) hX hY hXN hYN
      hGX hGY hXY hsub ⟨hu5,hu6⟩ hS hGsub hop hout hav)
  omega
#print axioms shared_loss_v53
end Frankl78
