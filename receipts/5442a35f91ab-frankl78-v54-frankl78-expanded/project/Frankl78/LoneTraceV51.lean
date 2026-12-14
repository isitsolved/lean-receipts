import Frankl78.TraceBonusV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 3000000

theorem two_light_heavy (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hs : 2≤(singles A J).card)
    (hc : 2≤(light (properUnselected A J Q) J (singles A J)).card) :
    1 ≤ (heavy (properUnselected A J Q) J (singles A J)).card := by
  let P := properUnselected A J Q
  let S := singles A J
  obtain ⟨B,hB,C,hC,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hb,hb2⟩ := Finset.mem_filter.mp hB
  obtain ⟨hc,hc2⟩ := Finset.mem_filter.mp hC
  obtain ⟨ho,hbz⟩ := Finset.mem_filter.mp hb
  obtain ⟨ho',hcz⟩ := Finset.mem_filter.mp hc
  obtain ⟨U,hu',he⟩ := Finset.mem_image.mp ho
  obtain ⟨V,hv',he'⟩ := Finset.mem_image.mp ho'
  have hUV := hu U (proper_mem_v17 hu').1 V (proper_mem_v17 hv').1
  have hh : traceOf J (U∪V)=B∪C := by rw [trace_union,he,he']
  have h3 : 3≤(B∪C).card := by
    by_contra! h
    exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (show (B∪C).card≤B.card by omega)).trans
       (Finset.eq_of_subset_of_card_le Finset.subset_union_right (show (B∪C).card≤C.card by omega)).symm)
  have hz : (B∪C)∩S=∅ := by rw [Finset.union_inter_distrib_right,hbz,hcz,Finset.empty_union]
  have hsj : S⊆J := Finset.filter_subset _ _
  have hz' : (U∪V)∩S=∅ := by rw [←hh] at hz; unfold traceOf at hz; rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj] at hz; exact hz
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
  have hd : ∀ i∈S, i∉traceOf J (U∪V) := by
    intro i hi hit
    have := Finset.mem_inter.mpr ⟨hit,hi⟩
    rw [hh,hz] at this
    simp at this
  have hn : U∪V ∉ selected J Q := by
    intro h
    obtain ⟨q,_,_,hq⟩ := selected_singleton hQ h
    exact hxy ((hq _ hx (hd _ hx)).trans (hq _ hy (hd _ hy)).symm)
  have hp : U∪V∈P := Finset.mem_filter.mpr ⟨hUV,Finset.card_pos.mp
    (show 0<(traceOf J (U∪V)).card by rw [hh];omega),fun h=>hd x hx
    (Finset.mem_inter.mpr ⟨h (hsj hx),hsj hx⟩),hn⟩
  exact Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hp,hz',show 3≤(traceOf J (U∪V)).card by rw [hh];exact h3⟩⟩

theorem lone (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : (singles A J).powersetCard 2 ⊆ occupied (properUnselected A J Q) J)
    (hpairs : ∀ i∈J, 5≤(physicalSources A i).card)
    (hs : (singles A J).card = 3)
    (hm : (outside (properUnselected A J Q) J (singles A J)).card=1) :
    (properUnselected A J Q).card+6≤4*t ∧
      (J.card=5 → (properUnselected A J Q).card+8≤4*t) := by
  let P := properUnselected A J Q
  let S := singles A J
  let K := P.filter (fun T=>T∩S=∅)
  let L := P \ K
  have hsj : S⊆J := Finset.filter_subset _ _
  have hl : L⊆P := Finset.sdiff_subset
  have hpart : L.card+K.card=P.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hK : P.card+3≤3*t+K.card := by
    have hs' : S.powersetCard 2 ⊆ occupied L J := by
      intro B hB
      obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (hp hB)
      obtain ⟨hbs,hc⟩ := Finset.mem_powersetCard.mp hB
      refine Finset.mem_image.mpr ⟨T,Finset.mem_sdiff.mpr ⟨ht,?_⟩,he⟩
      intro h
      have hz := (Finset.mem_filter.mp h).2
      have he' : B∩S=∅ := by rw [←he];unfold traceOf;rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj,hz]
      rw [Finset.inter_eq_left.mpr hbs] at he'
      rw [he',Finset.card_empty] at hc
      omega
    have hout : outside L J S = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro T ht
      obtain ⟨hT,hz⟩ := Finset.mem_filter.mp ht
      obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hT
      unfold traceOf at hz
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj] at hz
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hl hu,hz⟩)
    have hh := outside_budget hsj (P:=L) (fun _ hi=>(freq_mono hl _).trans (hb _ hi))
      (fun _ h=>(Finset.mem_filter.mp (hl h)).2.1) hs'
    change S.card=3 at hs
    rw [hout,Finset.card_empty,zero_mul,hs] at hh
    norm_num [Nat.choose] at hh
    omega
  obtain ⟨D,he⟩ := Finset.card_eq_one.mp hm
  have hD : D∈outside P J S := by rw [he];simp
  obtain ⟨hocc,hz⟩ := Finset.mem_filter.mp hD
  have hd := trace_mass (A:=A) (J:=J) (Q:=Q) hocc
  change 2≤D.card+(D∩S).card at hd
  rw [hz,Finset.card_empty] at hd
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1<D.card by omega)
  obtain ⟨B,hB,hbe⟩ := Finset.mem_image.mp hocc
  have hdj : D⊆J := by rw [←hbe]; exact Finset.inter_subset_right
  have hdis : Disjoint D S := Finset.disjoint_iff_inter_eq_empty.mpr hz
  have hDo : D∈occupied A J := Finset.mem_image.mpr ⟨B,(proper_mem_v17 hB).1,hbe⟩
  change S.card=3 at hs
  let W := P.filter (fun T=>D⊆T)
  have hW : K.card+3 ≤ W.card := by
    have hsub : K⊆W := by
      intro T ht
      obtain ⟨hT,hz⟩ := Finset.mem_filter.mp ht
      have htd : traceOf J T ∈ outside P J S := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hT,by unfold traceOf;rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj,hz]⟩
      rw [he] at htd
      exact Finset.mem_filter.mpr ⟨hT,by rw [←Finset.mem_singleton.mp htd]; exact Finset.inter_subset_left⟩
    have hi : S.image (fun i=>insert i D) ⊆ occupied (W \ K) J := by
      intro T ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      have hix : i≠x := fun e=> Finset.disjoint_left.mp hdis hx (e ▸ hi)
      have hU : S\insert i D = S.erase i := by
        ext a
        by_cases ha : a∈S
        · simp [ha,show a∉D from fun h=>Finset.disjoint_left.mp hdis h ha]
        · simp [ha]
      have hf := fee_two hQ (occ_insert hu hi hDo) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hx) hix (Finset.Subset.refl S)
        (by rw [hU];have := Finset.card_erase_add_one hi;omega)
      obtain ⟨C,hC,hce⟩ := Finset.mem_image.mp hf
      have hCp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).1
      have hct : insert i D⊆C := by rw [←hce];exact Finset.inter_subset_left
      refine Finset.mem_image.mpr ⟨C,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨hCp,Finset.Subset.trans (Finset.subset_insert _ _) hct⟩,?_⟩,hce⟩
      intro h
      have hmem := Finset.mem_inter.mpr ⟨hct (Finset.mem_insert_self _ _),hi⟩
      rw [(Finset.mem_filter.mp h).2] at hmem
      simp at hmem
    have h := (Finset.card_le_card hi).trans (show (occupied (W \ K) J).card ≤ (W \ K).card from Finset.card_image_le)
    rw [pair_count (fun i hi hd=>Finset.disjoint_left.mp hdis hd hi),hs] at h
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have cap : ∀ a∈D, W ⊆ column P a := by
    intro a ha T ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2 ha⟩
  have hmax := (Finset.card_le_card (cap x hx)).trans (hb x (hdj hx))
  change P.card+6≤4*t ∧ (J.card=5 → P.card+8≤4*t)
  refine ⟨by omega,?_⟩
  intro hj
  have hcard := Finset.card_le_card (Finset.union_subset hdj hsj)
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have bound : ∀ a∈D,∀ b∈D,a≠b → (oneSide A a b).card + W.card ≤ t+1 := by
    intro a ha b hb' hne
    have heq : D=({a,b}:Finset α) := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb'))
      rw [Finset.card_pair hne];omega
    have hsub : oneSide A a b ⊆ insert (Q b) (column P a \ W) := by
      intro T ht
      obtain ⟨hT,hTa,hTb⟩ := Finset.mem_filter.mp ht
      by_cases hsel : T∈selected J Q
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hsel
        by_cases hqb : q=b
        · subst q;exact Finset.mem_insert_self _ _
        have hqa : q≠a := fun e=>(hQ q hq).2.1 (e.symm ▸ hTa)
        have hqB : q∉B := by
          intro h
          have hmem : q∈traceOf J B := Finset.mem_inter.mpr ⟨h,hq⟩
          rw [hbe,heq] at hmem
          simp [hqb,hqa] at hmem
        exact False.elim (hTb ((hQ q hq).2.2 B (proper_mem_v17 hB).1 hqB
          (Finset.mem_inter.mp (show b∈traceOf J B by rw [hbe];exact hb')).1))
      have hP : T∈P := Finset.mem_filter.mpr ⟨hT,⟨a,Finset.mem_inter.mpr
        ⟨hTa,hdj ha⟩⟩,fun h=>hTb (h (hdj hb')),hsel⟩
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hP,hTa⟩,
        fun h=>hTb ((Finset.mem_filter.mp h).2 hb')⟩)
    have hh := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hh' := (Finset.card_sdiff_add_card_eq_card (cap a ha)).le.trans (hb a (hdj ha))
    omega
  have h1 := bound x hx y hy hxy
  have h2 := bound y hy x hx hxy.symm
  have h3 := (hpairs x (hdj hx)).trans (pair_side_count hxy)
  omega
end Frankl78.Low51
