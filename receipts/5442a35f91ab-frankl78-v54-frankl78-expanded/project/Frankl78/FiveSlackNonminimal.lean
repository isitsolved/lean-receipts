import Frankl78.FiveSlackAntichain


namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

noncomputable def nonminimalV17 (J : Finset α) (Q : α→Finset α) : Finset α := by
  classical
  exact J.filter (fun y=>∃ p∈J, p≠y ∧ Q p⊆Q y)

noncomputable def minimalV17 (J : Finset α) (Q : α→Finset α) : Finset α :=
  J \ nonminimalV17 J Q

theorem nonminimal_mem_v17 {J : Finset α} {Q : α→Finset α} {y : α} :
    y∈nonminimalV17 J Q ↔ y∈J ∧ ∃ p∈J, p≠y ∧ Q p⊆Q y := by
  classical
  simp [nonminimalV17]

theorem minimal_contains_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i)) {b q : α}
    (hb : b∈minimalV17 J Q) (hq : q∈J) (hne : b≠q) : b∈Q q := by
  classical
  have hb' := Finset.mem_sdiff.mp hb
  apply Classical.byContradiction; intro hn
  have hs := (hQ b hb'.1).2.2 (Q q) (hQ q hq).1 hn
  exact hb'.2 (nonminimal_mem_v17.mpr ⟨hb'.1,q,hq,Ne.symm hne,hs⟩)

theorem nonminimal_absent_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    {y : α} (hy : y∈nonminimalV17 J Q) {B : Finset α}
    (hB : B∈properUnselected A J Q) : y∉B := by
  obtain ⟨hy',p,hp,hne,hs⟩ := nonminimal_mem_v17.mp hy
  have hf := nonminimal_no_unselected_v17 hQ hcap hpair hp hy' (Ne.symm hne) hs
  intro h
  have hm : B∈column (properUnselected A J Q) y := Finset.mem_filter.mpr ⟨hB,h⟩
  have hc := Finset.card_pos.mpr ⟨B,hm⟩
  change (column (properUnselected A J Q) y).card=0 at hf
  omega

theorem nonminimal_source_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i)) {y : α} (hy : y∈nonminimalV17 J Q)
    {B : Finset α} (hB : B∈unselectedSources A J Q y) :
    B∈properUnselected A J Q := by
  obtain ⟨hy',p,hp,hne,hs⟩ := nonminimal_mem_v17.mp hy
  have hb := Finset.mem_filter.mp hB
  have h := Finset.mem_filter.mp hb.1
  have hpi : p∈insert y B := common_trace_ideal hQ hp hy' hs h.2.2 (by simp)
  have hpb : p∈B := (Finset.mem_insert.mp hpi).resolve_left hne
  exact Finset.mem_filter.mpr ⟨h.1,⟨p,Finset.mem_inter.mpr ⟨hpb,hp⟩⟩,
    fun hf=>h.2.1 (hf hy'),hb.2⟩

theorem selected_minimal_rank_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i)) {T : Finset α}
    (hT : T∈selected J Q) : (minimalV17 J Q).card-1≤traceRankV17 J T := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
  let M := minimalV17 J Q
  have hs : M.erase q⊆J.filter (fun b=>b∈Q q) := by
    intro b hb
    have hm := Finset.mem_erase.mp hb
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm.2).1,
      minimal_contains_v17 hQ hm.2 hq hm.1⟩
  have hc := Finset.card_le_card hs
  change M.card-1 ≤ traceRankV17 J (Q q)
  by_cases hqM : q∈M
  · have hh := Finset.card_erase_add_one hqM
    change (M.erase q).card+1=M.card at hh
    change (M.erase q).card≤traceRankV17 J (Q q) at hc
    omega
  · rw [Finset.erase_eq_of_not_mem hqM] at hc
    exact le_trans (Nat.sub_le _ _) hc

/-- A sum of ranks of actual U rows is at most four times the number of
minimal coordinates, since every nonminimal coordinate is absent. -/
theorem minimal_incidence_cap_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card) :
    (∑ B∈properUnselected A J Q, traceRankV17 J B)≤4*(minimalV17 J Q).card := by
  classical
  let U := properUnselected A J Q
  let N := nonminimalV17 J Q
  let M := minimalV17 J Q
  have hf : ∀ b∈N, freq U b=0 := by
    intro b hb
    obtain ⟨hbJ,p,hp,hne,hs⟩ := nonminimal_mem_v17.mp hb
    exact nonminimal_no_unselected_v17 hQ hcap hpair hp hbJ (Ne.symm hne) hs
  have hNJ : N⊆J := fun b hb=>(nonminimal_mem_v17.mp hb).1
  have hsplit : (∑ b∈M, freq U b)+(∑ b∈N, freq U b)=∑ b∈J, freq U b := by
    exact Finset.sum_sdiff hNJ
  have hzero : (∑ b∈N, freq U b)=0 := Finset.sum_eq_zero hf
  have hsum : (∑ b∈M, freq U b)≤∑ _b∈M, (4:ℕ) :=
    Finset.sum_le_sum (fun b hb=>hcap b (Finset.mem_sdiff.mp hb).1)
  have he := incidence_sum_v17 U J
  simp [Nat.mul_comm] at hsum
  change (∑ B∈U, traceRankV17 J B) ≤ 4*M.card; omega

/-- For one nonminimal coordinate, four physical sources each carry all
but at most one minimal coordinate. No target needs to be assumed selected:
full targets are allowed. -/
theorem one_nonminimal_source_rank_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    {y : α} (hy : y∈nonminimalV17 J Q) (hN : (nonminimalV17 J Q).card=1)
    {B : Finset α} (hB : B∈unselectedSources A J Q y) :
    J.card-2≤traceRankV17 J B := by
  classical
  let M := minimalV17 J Q
  let N := nonminimalV17 J Q
  change N.card = 1 at hN
  have hNJ : N⊆J := fun b hb=>(nonminimal_mem_v17.mp hb).1
  have hc := Finset.card_sdiff_add_card_eq_card hNJ
  change M.card+N.card=J.card at hc
  have hyJ := (nonminimal_mem_v17.mp hy).1
  have h := Finset.mem_filter.mp (Finset.mem_filter.mp hB).1
  let T := insert y B
  have hyT : y∈T := by simp [T]
  have hnotU : T∉properUnselected A J Q := fun hT=>nonminimal_absent_v17 hQ hcap hpair hy hT hyT
  by_cases hfull : J⊆T
  · have hs : M⊆J.filter (fun b=>b∈B) := by
      intro b hb
      have hm := Finset.mem_sdiff.mp hb
      have hne : b≠y := fun he=>hm.2 (he.symm ▸ hy)
      exact Finset.mem_filter.mpr ⟨hm.1,(Finset.mem_insert.mp (hfull hm.1)).resolve_left hne⟩
    have hh := Finset.card_le_card hs
    change M.card≤traceRankV17 J B at hh
    omega
  · have hS : T∈selected J Q := by
      apply Classical.byContradiction; intro hn
      exact hnotU (Finset.mem_filter.mpr ⟨h.2.2,
        ⟨y,Finset.mem_inter.mpr ⟨hyT,hyJ⟩⟩,hfull,hn⟩)
    obtain ⟨q,hq,hqt⟩ := Finset.mem_image.mp hS
    have hs : M.erase q⊆J.filter (fun b=>b∈B) := by
      intro b hb
      have hm := Finset.mem_erase.mp hb
      have hbM := Finset.mem_sdiff.mp hm.2
      have hne : b≠y := fun he=>hbM.2 (he.symm ▸ hy)
      have hbt : b∈T := hqt ▸ minimal_contains_v17 hQ hm.2 hq hm.1
      exact Finset.mem_filter.mpr ⟨hbM.1,(Finset.mem_insert.mp hbt).resolve_left hne⟩
    have hh := Finset.card_le_card hs
    change (M.erase q).card≤traceRankV17 J B at hh
    by_cases hqM : q∈M
    · have hMc := Finset.card_erase_add_one hqM
      omega
    · rw [Finset.erase_eq_of_not_mem hqM] at hh
      omega

/-- One nonminimal threshold: four partners contribute at most 20 charges;
all remaining rows have total rank at most four, hence at most 7 charges.
The 4+3 outside bound retains the j=7 rank-four outgoing boundary. -/
theorem one_nonminimal_slack_five_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    (hN : (nonminimalV17 J Q).card=1) : False := by
  classical
  let U := properUnselected A J Q
  let N := nonminimalV17 J Q
  let M := minimalV17 J Q
  change N.card = 1 at hN
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<N.card by omega)
  have hyJ := (nonminimal_mem_v17.mp hy).1
  have hNJ : N⊆J := fun b hb=>(nonminimal_mem_v17.mp hb).1
  have hMc := Finset.card_sdiff_add_card_eq_card hNJ
  change M.card+N.card=J.card at hMc
  have hsel : ∀ T∈selected J Q, J.card-2≤traceRankV17 J T := by
    intro T hT
    have h:=selected_minimal_rank_v17 hQ hT
    change M.card-1≤traceRankV17 J T at h
    omega
  have htotal := charged_count_v17 (by omega : 2≤J.card)
    (fun T hT=>by have h:=hsel T hT; omega) hpair hQ
  have hinc := minimal_incidence_cap_v17 hQ hcap hpair
  change (∑ B∈U, traceRankV17 J B)≤4*M.card at hinc
  obtain ⟨P,hP,hPc⟩ := select_card_subset_v6 (unselectedSources A J Q y) 4
    (four_unselected_sources hQ (hpair y hyJ))
  have hPU : P⊆U := fun B hB=>nonminimal_source_v17 hQ hy (hP hB)
  have hrank : ∀ B∈P, J.card-2≤traceRankV17 J B := fun B hB=>
    one_nonminimal_source_rank_v17 hQ hcap hpair hy hN (hP hB)
  have hPsum : 4*(J.card-2)≤∑ B∈P, traceRankV17 J B := by
    have h := Finset.sum_le_sum hrank
    simpa [hPc,Nat.mul_comm] using h
  have hsplit : (∑ B∈U\P, traceRankV17 J B)+(∑ B∈P, traceRankV17 J B)=
      ∑ B∈U, traceRankV17 J B := Finset.sum_sdiff hPU
  have houtside : (∑ B∈U\P, traceRankV17 J B)≤4 := by omega
  have hPr : ∀ B∈P, chargeV17 A J Q B≤5 := by
    intro B hB
    have hr:=hrank B hB
    have hi:=incoming_three_v17 hcap (hPU hB) (by omega)
    have ho:=outgoing_rank_v17 A J Q B
    unfold chargeV17
    omega
  have hPcharge : (∑ B∈P, chargeV17 A J Q B)≤20 := by
    have h := Finset.sum_le_sum hPr
    simpa [hPc] using h
  have hO : ∀ B∈U\P, 4*(outgoingV17 A J Q B).card≤3*traceRankV17 J B := by
    intro B hB
    have hR : traceRankV17 J B≤4 := le_trans (Finset.single_le_sum (fun _ _=>Nat.zero_le _) hB) houtside
    by_cases hz : (outgoingV17 A J Q B).card=0
    · omega
    · have hReq:=outgoing_requires_rank_v17 (Finset.mem_sdiff.mp hB).1 (J.card-2) (by omega) hsel
        (Finset.card_pos.mp (by omega))
      have ho:=outgoing_rank_v17 A J Q B
      omega
  have hOs := Finset.sum_le_sum hO
  rw [←Finset.mul_sum,←Finset.mul_sum] at hOs
  have hOsum : (∑ B∈U\P, (outgoingV17 A J Q B).card)≤3 := by omega
  have hIs := Finset.sum_le_sum (fun B (_ : B∈U\P)=>incoming_rank_v17 A J Q B)
  have hsplitc : (∑ B∈U\P, chargeV17 A J Q B)+(∑ B∈P, chargeV17 A J Q B)=
      ∑ B∈U, chargeV17 A J Q B := Finset.sum_sdiff hPU
  have hc' : (∑ B∈U\P, chargeV17 A J Q B)=
      (∑ B∈U\P, (incomingV17 A J Q B).card)+(∑ B∈U\P, (outgoingV17 A J Q B).card) := by
    simp only [chargeV17,Finset.sum_add_distrib]
  change 4*J.card≤∑ B∈U, chargeV17 A J Q B at htotal
  omega

/-- Arithmetic end of the multiple-nonminimal branch. The distinct minimal
selected-target partners must still be packed into U by the geometric bridge. -/
theorem several_nonminimal_arithmetic_v17 (j l b p : ℕ)
    (hl : 2≤l) (hj : 4*l≤j) (hb : b+l=j) (hp : 3*l≤p)
    (hinc : p*(b-1)≤4*b) : False := by
  have hb6 : 6≤b := by omega
  have hp6 : 6≤p := by omega
  have h := Nat.mul_le_mul_right (b-1) hp6
  have he : 6*(b-1)>4*b := by omega
  omega

/-- Multiple nonminimal thresholds. Targets in distinct directions are
separate physical rows because each contains exactly one nonminimal point.
A minimal selected target determines its source's unique missing minimum;
this also makes the source map injective on the minimal selected targets. -/
theorem several_nonminimal_slack_five_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    (hN : 2≤(nonminimalV17 J Q).card) : False := by
  classical
  let U := properUnselected A J Q
  let N := nonminimalV17 J Q
  let M := minimalV17 J Q
  change 2 ≤ N.card at hN
  let G := unselectedSources A J Q
  let T : α→Family α := fun y=>(G y).image (insert y)
  let V := N.biUnion T
  let S := selected J Q
  let SN := selected N Q
  have hNJ : N⊆J := fun b hb=>(nonminimal_mem_v17.mp hb).1
  have hMcard := Finset.card_sdiff_add_card_eq_card hNJ
  change M.card+N.card=J.card at hMcard
  have hsrc : ∀ y∈N, G y⊆U := fun y hy B hB=>nonminimal_source_v17 hQ hy hB
  have htgt : ∀ y∈N, ∀ C∈T y, C∈S ∧ y∈C ∧ ∀ q∈N, q≠y → q∉C := by
    intro y hy C hC
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hC
    have hBU := hsrc y hy hB
    have hB' := Finset.mem_filter.mp (Finset.mem_filter.mp hB).1
    have hnot : ∀ q∈N, q≠y → q∉insert y B := by
      intro q hq hne hqt
      exact nonminimal_absent_v17 hQ hcap hpair hq hBU ((Finset.mem_insert.mp hqt).resolve_left hne)
    have hfull : ¬ J⊆insert y B := by
      intro hf
      obtain ⟨q,hq,hqn⟩ := pickOutsideV13 (S:=N) (P:={y}) (by simp; omega)
      exact hnot q hq (by simpa using hqn) (hf (hNJ hq))
    have hU : insert y B∉U := fun hu=>nonminimal_absent_v17 hQ hcap hpair hy hu (by simp)
    have hS : insert y B∈S := by
      apply Classical.byContradiction; intro hn
      exact hU (Finset.mem_filter.mpr ⟨hB'.2.2,
        ⟨y,Finset.mem_inter.mpr ⟨by simp,hNJ hy⟩⟩,hfull,hn⟩)
    exact ⟨hS,by simp,hnot⟩
  have hTcard : ∀ y∈N, 4≤(T y).card := by
    intro y hy
    have hi : Set.InjOn (fun B : Finset α => insert y B) (↑(G y) : Set (Finset α)) := by
      intro B hB C hC he
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
      have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
      simpa [hb,hc] using congrArg (fun D:Finset α=>D.erase y) he
    change 4≤((G y).image (insert y)).card
    rw [Finset.card_image_of_injOn hi]
    exact four_unselected_sources hQ (hpair y (hNJ hy))
  have hTdis : ∀ y∈N, ∀ z∈N, y≠z → Disjoint (T y) (T z) := by
    intro y hy z hz hne
    apply Finset.disjoint_left.mpr
    intro C hyC hzC
    exact (htgt z hz C hzC).2.2 y hy hne (htgt y hy C hyC).2.1
  have hTV : ∀ y∈N, T y⊆V := by
    intro y hy C hC
    exact Finset.mem_biUnion.mpr ⟨y,hy,hC⟩
  have hVcard := four_packing N T V hTV hTdis hTcard
  have hVS : V⊆S := by
    intro C hC
    obtain ⟨y,hy,hcy⟩ := Finset.mem_biUnion.mp hC
    exact (htgt y hy C hcy).1
  have hSJ : S.card≤J.card := Finset.card_image_le
  have hj := le_trans hVcard (le_trans (Finset.card_le_card hVS) hSJ)
  let L := V\SN
  have hSN : SN.card≤N.card := Finset.card_image_le
  have hLC : 3*N.card≤L.card := by
    have he : V\(V∩SN)=L := by ext C; simp [L]
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : V∩SN⊆V)
    rw [he] at hcard
    have hI := Finset.card_le_card (Finset.inter_subset_right : V∩SN⊆SN)
    omega
  have hex : ∀ C∈L, ∃ B, B∈U ∧ ∃ q∈M, C=Q q ∧ q∉B ∧
      ∀ b∈M, b≠q → b∈B := by
    intro C hC
    have h := Finset.mem_sdiff.mp hC
    obtain ⟨y,hy,hyC⟩ := Finset.mem_biUnion.mp h.1
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp hyC
    obtain ⟨q,hq,hqC⟩ := Finset.mem_image.mp (hVS h.1)
    have hqM : q∈M := Finset.mem_sdiff.mpr ⟨hq,fun hn=>h.2
      (Finset.mem_image.mpr ⟨q,hn,hqC⟩)⟩
    have hne : ∀ b∈M, b≠y := fun b hb hby=>(Finset.mem_sdiff.mp hb).2 (hby.symm ▸ hy)
    refine ⟨B,hsrc y hy hB,q,hqM,hqC.symm,?_,?_⟩
    · intro hb
      have hCq : q∈C := he ▸ Finset.mem_insert.mpr (Or.inr hb)
      exact (hQ q hq).2.1 (hqC.symm ▸ hCq)
    · intro b hb hne'
      have hbC : b∈C := hqC ▸ minimal_contains_v17 hQ hb hq hne'
      exact (Finset.mem_insert.mp (he.symm ▸ hbC)).resolve_left (hne b hb)
  let f : {C // C∈L} → Finset α := fun C=>Classical.choose (hex C.val C.property)
  have hf : ∀ C : {C // C∈L}, f C∈U ∧ ∃ q∈M, C.val=Q q ∧ q∉f C ∧
      ∀ b∈M, b≠q → b∈f C := fun C=>Classical.choose_spec (hex C.val C.property)
  have hi : Set.InjOn f L.attach := by
    intro C hC D hD he
    obtain ⟨_,q,hq,hcq,hqn,hqall⟩ := hf C
    obtain ⟨_,r,hr,hdr,hrn,hrall⟩ := hf D
    have hqr : q=r := by
      apply Classical.byContradiction; intro hn
      exact hqn (he.symm ▸ hrall q hq hn)
    apply Subtype.ext
    rw [hcq,hdr,hqr]
  let P := L.attach.image f
  have hPc : P.card=L.card := by rw [Finset.card_image_of_injOn hi,Finset.card_attach]
  have hPU : P⊆U := by
    intro B hB
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hB
    exact (hf C).1
  have hPr : ∀ B∈P, M.card-1≤traceRankV17 J B := by
    intro B hB
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_,q,hq,hcq,hqn,hqall⟩ := hf C
    have hs : M.erase q⊆J.filter (fun b=>b∈f C) := by
      intro b hb
      have h := Finset.mem_erase.mp hb
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h.2).1,hqall b h.2 h.1⟩
    have hc := Finset.card_le_card hs
    have hm := Finset.card_erase_add_one hq
    change (M.erase q).card≤traceRankV17 J (f C) at hc
    omega
  have hPsum : P.card*(M.card-1)≤∑ B∈P, traceRankV17 J B := by
    have h:=Finset.sum_le_sum hPr
    simpa using h
  have hsubsum : (∑ B∈P, traceRankV17 J B)≤∑ B∈U, traceRankV17 J B :=
    Finset.sum_le_sum_of_subset_of_nonneg hPU (fun _ _ _=>Nat.zero_le _)
  have hcapSum := minimal_incidence_cap_v17 hQ hcap hpair
  change (∑ B∈U, traceRankV17 J B)≤4*M.card at hcapSum
  exact several_nonminimal_arithmetic_v17 J.card N.card M.card P.card hN hj hMcard
    (by omega) (by omega)

/-- Main local theorem: the three cases are exactly the possible counts of
nonminimal thresholds. No finite-search result is an extra hypothesis. -/
theorem slack_five_local_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hA : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card) : False := by
  classical
  let N := nonminimalV17 J Q
  let M := minimalV17 J Q
  have hNJ : N⊆J := fun b hb=>(nonminimal_mem_v17.mp hb).1
  have hMc := Finset.card_sdiff_add_card_eq_card hNJ
  change M.card+N.card=J.card at hMc
  by_cases h0 : N.card=0
  · have hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T := by
      intro T hT
      have h:=selected_minimal_rank_v17 hQ hT
      change M.card-1≤traceRankV17 J T at h
      omega
    exact antichain_slack_five_v17 hj hA hQ hcap hpair hsel
  · by_cases h1 : N.card=1
    · exact one_nonminimal_slack_five_v17 hj hQ hcap hpair h1
    · exact several_nonminimal_slack_five_v17 hQ hcap hpair (by change 2 ≤ N.card; omega)

/-- Actual Root bridge. Like V16, this uses the physical pair theorem and
actual common-coordinate budget of the parent, not hypothetical row counts. -/
theorem root_slack_five_v17 {F : Family α} (R : Root F) (t : ℕ)
    (hj : 7≤R.j) (ht : ActualSlack R t) : 5≤t := by
  classical
  apply Classical.byContradiction; intro hn
  let J := rootCommon F R.z
  let A := lower F R.z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hpairs : ∀ q∈J, 5≤(physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hbudget : ∀ q∈J, freq (properUnselected A J Q) q≤4 := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq (properUnselected A J Q) q≤R.k+1 at h
    unfold ActualSlack at ht
    omega
  exact slack_five_local_v17 hj (lower_UC R.minimal.1.1 R.z) hQ hbudget hpairs

/-- Candidate wrapper removes slackFive as well as slackFour. The other
obligations (including the large-dimension bridges) remain explicit. -/
theorem target78_from_v17_obligations
    (small : SmallGround12 α) (support : ThreeHitSupportV14 α)
    (geom : PoolExistenceV15 α) (terminals : MasterTerminalObligations α) : Target78 α := by
  exact target78_from_v16_obligations small support geom
    (fun F R t hj ht=>root_slack_five_v17 R t hj ht) terminals

#print axioms one_nonminimal_slack_five_v17
#print axioms several_nonminimal_slack_five_v17
#print axioms root_slack_five_v17
#print axioms target78_from_v17_obligations
end Frankl78
