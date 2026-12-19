import Frankl78.FiveSlackCharge

/-! V17: equality obstruction in the antichain. This includes the rank-five
boundary when j=7, rather than assuming that its local bound is strict. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

/-- All directions of a row of rank ≤4 must be incoming at equality. -/
theorem saturated_incoming_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T)
    {B : Finset α} (hB : B∈properUnselected A J Q)
    (heq : chargeV17 A J Q B=traceRankV17 J B) (hr : traceRankV17 J B≤4) :
    incomingV17 A J Q B=J.filter (fun i=>i∈B) := by
  have hz := outgoing_zero_v17 hB (J.card-1) (by omega) hsel (by omega)
  have hcard : (incomingV17 A J Q B).card=traceRankV17 J B := by
    unfold chargeV17 at heq
    omega
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
  simpa [traceRankV17] using hcard.symm.le

/-- Rank four with equality would force its four rank-three predecessors.
Any further rank-two row below it violates a column budget. -/
theorem rank_four_no_lower_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    {B C : Finset α} (hB : B∈properUnselected A J Q)
    (hC : C∈properUnselected A J Q) (hCB : C⊆B)
    (hr : traceRankV17 J B=4) (hc : traceRankV17 J C≤2)
    (hin : incomingV17 A J Q B=J.filter (fun i=>i∈B)) : False := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (proper_rank_pos_v17 hC)
  have hb' := Finset.mem_filter.mp hb
  let R := J.filter (fun i=>i∈B)
  have hbR : b∈R := Finset.mem_filter.mpr ⟨hb'.1,hCB hb'.2⟩
  let D := R.erase b
  have hDc : D.card=3 := by
    have h := Finset.card_erase_add_one hbR
    change D.card+1=R.card at h
    change R.card=4 at hr
    omega
  have hDB : D⊆B := fun i hi=>(Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
  let P := D.image (fun i=>B.erase i)
  have hPc : P.card=3 := by rw [Finset.card_image_of_injOn (erase_injective_v17 hDB),hDc]
  have hBP : B∉P := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact (by simp : i∉B.erase i) (he.symm ▸ hDB hi)
  have hCP : C∉P := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hiJ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).1
    have h := rank_erase_v17 hiJ (hDB hi)
    rw [he] at h
    omega
  have hCBne : C≠B := by intro he; rw [he,hr] at hc; omega
  have hCnot : C∉insert B P := by simpa [Finset.mem_insert,hCBne,hCP]
  have hs : insert C (insert B P)⊆column (properUnselected A J Q) b := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl|hT
    · exact Finset.mem_filter.mpr ⟨hC,hb'.2⟩
    rcases Finset.mem_insert.mp hT with rfl|hT
    · exact Finset.mem_filter.mpr ⟨hB,hCB hb'.2⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    have hiR := (Finset.mem_erase.mp hi).2
    have hii : i∈incomingV17 A J Q B := hin.symm ▸ hiR
    refine Finset.mem_filter.mpr ⟨incoming_erase_mem_v17 hB hii (by omega),?_⟩
    exact Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hi).1,hCB hb'.2⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_insert_of_not_mem hCnot,Finset.card_insert_of_not_mem hBP,hPc] at h
  have hcapb := hcap b hb'.1
  change (column (properUnselected A J Q) b).card≤4 at hcapb
  omega

/-- Global equality excludes rank four and then rank five. -/
theorem antichain_ranks_small_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T)
    (heq : ∀ B∈properUnselected A J Q, chargeV17 A J Q B=traceRankV17 J B) :
    ∀ B∈properUnselected A J Q, traceRankV17 J B≤3 := by
  classical
  have nofour : ∀ B∈properUnselected A J Q, traceRankV17 J B≠4 := by
    intro B hB hr
    have hin := saturated_incoming_v17 hj hsel hB (heq B hB) (by omega)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<traceRankV17 J B by omega)
    have hi' := Finset.mem_filter.mp hi
    have hiin : i∈incomingV17 A J Q B := hin.symm ▸ hi
    let D := B.erase i
    have hD := incoming_erase_mem_v17 hB hiin (by omega)
    have hDr := rank_erase_v17 hi'.1 hi'.2
    change traceRankV17 J (B.erase i)+1=traceRankV17 J B at hDr
    have hd := saturated_incoming_v17 hj hsel hD (heq D hD) (by omega)
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<traceRankV17 J (B.erase i) by omega)
    have hq' := Finset.mem_filter.mp hq
    have hqin : q∈incomingV17 A J Q (B.erase i) := hd.symm ▸ hq
    have hC := incoming_erase_mem_v17 hD hqin (by omega)
    have hCr := rank_erase_v17 hq'.1 hq'.2
    exact rank_four_no_lower_v17 hcap hB hC
      (fun a ha=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)) hr (by omega) hin
  intro B hB
  apply Classical.byContradiction; intro hn
  have hBound := (antichain_charge_bound_v17 hj hcap hsel hB).2
  have hb := heq B hB
  have hr6 : traceRankV17 J B<6 := by
    apply Classical.byContradiction; intro h
    exact (Nat.ne_of_lt (hBound (by omega))) hb
  have hr4 := nofour B hB
  have hr5 : traceRankV17 J B=5 := by omega
  have hpositive : 0<(incomingV17 A J Q B).card := by
    apply Classical.byContradiction; intro hn'
    have hz : (incomingV17 A J Q B).card=0 := by omega
    have ho : (outgoingV17 A J Q B).card≤2 := by
      by_cases h : (outgoingV17 A J Q B).card=0
      · omega
      · have hreq := outgoing_requires_rank_v17 hB (J.card-1) (by omega) hsel
          (Finset.card_pos.mp (by omega))
        have hmax := outgoing_rank_v17 A J Q B
        omega
    unfold chargeV17 at hb
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpositive
  have hm := Finset.mem_filter.mp (Finset.mem_filter.mp hi).1
  have hD := incoming_erase_mem_v17 hB hi (by omega)
  have hDr := rank_erase_v17 hm.1 hm.2
  exact nofour _ hD (by omega)

/-- A physical minimum in each nonempty column must have singleton trace. -/
theorem antichain_singletons_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T)
    (heq : ∀ B∈properUnselected A J Q, chargeV17 A J Q B=traceRankV17 J B)
    (hr : ∀ B∈properUnselected A J Q, traceRankV17 J B≤3)
    (hf : ∀ i∈J, freq (properUnselected A J Q) i=4) :
    ∀ i∈J, ∃ B∈properUnselected A J Q, i∈B ∧ traceRankV17 J B=1 := by
  classical
  intro i hi
  let U := properUnselected A J Q
  have hpos : 0<(column U i).card := by have h:=hf i hi; change (column U i).card=4 at h; omega
  obtain ⟨B,hB,hmin⟩ := exists_min_rank (column U i) (Finset.card_pos.mp hpos)
  have hB' := Finset.mem_filter.mp hB
  refine ⟨B,hB'.1,hB'.2,?_⟩
  have hp := proper_rank_pos_v17 hB'.1
  apply Classical.byContradiction; intro hn
  have hr2 : 2≤traceRankV17 J B := by omega
  let R := J.filter (fun q=>q∈B)
  obtain ⟨q,hq,hne⟩ := pickOutsideV13 (S:=R) (P:={i}) (by simp; change 1<traceRankV17 J B; omega)
  have hqi : q≠i := by simpa using hne
  have hq' := Finset.mem_filter.mp hq
  have hin := saturated_incoming_v17 hj hsel hB'.1 (heq B hB'.1) (by have h:=hr B hB'.1; omega)
  have hD := incoming_erase_mem_v17 hB'.1 (by rw [hin]; exact hq) hr2
  have hDi : i∈B.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqi,hB'.2⟩
  have hDC : B.erase q∈column U i := Finset.mem_filter.mpr ⟨hD,hDi⟩
  have hm := hmin _ hDC
  have hc := Finset.card_erase_add_one hq'.2
  omega

/-- Actual antichain exclusion. All assumptions are the V21 structural
hypotheses, not computational results or assumed trace-shape infeasibility. -/
theorem antichain_slack_five_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hA : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    (hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T) : False := by
  classical
  obtain ⟨heq,hf⟩ := antichain_saturation_v17 hj hQ hcap hpair hsel
  have hr := antichain_ranks_small_v17 hj hcap hsel heq
  have hs := antichain_singletons_v17 hj hsel heq hr hf
  let U := properUnselected A J Q
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
  obtain ⟨B,hB,hbi,hbr⟩ := hs i hi
  have hx : ∀ q∈J, ∃ T : Finset α, T∈U ∧ q∈T ∧ traceRankV17 J T=1 := fun q hq=>hs q hq
  let f : {q // q∈J} → Finset α := fun q=>Classical.choose (hx q.val q.property)
  have hfs : ∀ q : {q // q∈J}, f q∈U ∧ q.val∈f q ∧ traceRankV17 J (f q)=1 :=
    fun q=>Classical.choose_spec (hx q.val q.property)
  have only : ∀ {T : Finset α} {q : α}, q∈J → q∈T → traceRankV17 J T=1 →
      ∀ b∈J, b∈T → b=q := by
    intro T q hq hqt ht b hb hbt
    have hs : ({b,q}:Finset α)⊆J.filter (fun z=>z∈T) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact Finset.mem_filter.mpr ⟨hb,hbt⟩
      · have hzq := Finset.mem_singleton.mp hz
        subst z
        exact Finset.mem_filter.mpr ⟨hq,hqt⟩
    have hc := Finset.card_le_card hs
    apply Classical.byContradiction; intro hn
    simp [hn] at hc
    unfold traceRankV17 at ht
    omega
  let C := J.attach.filter (fun q=>q.val≠i)
  let g : {q // q∈J}→Finset α := fun q=>B∪f q
  have hg : ∀ q∈C, g q∈column U i := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    have hqJ := q.property
    have hqT := hfs q
    have htrace : J.filter (fun z=>z∈g q)={i,q.val} := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,g,Finset.mem_union]
      constructor
      · rintro ⟨hz,hz'|hz'⟩
        · exact Or.inl (only hi hbi hbr z hz hz')
        · exact Or.inr (only hqJ hqT.2.1 hqT.2.2 z hz hz')
      · rintro (rfl|rfl)
        · exact ⟨hi,Or.inl hbi⟩
        · exact ⟨hqJ,Or.inr hqT.2.1⟩
    have hgr : traceRankV17 J (g q)=2 := by
      unfold traceRankV17; rw [htrace]; simp [Ne.symm hn]
    have hGA : g q∈A := hA B (proper_mem_v17 hB).1 (f q) (proper_mem_v17 hqT.1).1
    have hnsel : g q∉selected J Q := by intro h; have hh:=hsel _ h; omega
    have hnf : ¬ J⊆g q := by
      intro hf
      have he : J.filter (fun z=>z∈g q)=J := by
        ext z; simp only [Finset.mem_filter]; exact ⟨And.left,fun hz=>⟨hz,hf hz⟩⟩
      unfold traceRankV17 at hgr
      rw [he] at hgr
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hGA,
      ⟨i,Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hbi),hi⟩⟩,hnf,hnsel⟩,
      Finset.mem_union.mpr (Or.inl hbi)⟩
  have hginj : Set.InjOn g C := by
    intro q hq r hr he
    apply Subtype.ext
    have hqf := hfs q
    have hrf := hfs r
    have hqg : q.val∈g r := he ▸ (Finset.mem_union.mpr (Or.inr hqf.2.1) : q.val∈g q)
    rcases Finset.mem_union.mp hqg with h|h
    · exact False.elim ((Finset.mem_filter.mp hq).2 (only hi hbi hbr q.val q.property h))
    · exact only r.property hrf.2.1 hrf.2.2 q.val q.property h
  have hcard := Finset.card_le_card_of_injOn g hg hginj
  have hC : C=J.attach.erase ⟨i,hi⟩ := by
    ext q; simp [C,Subtype.ext_iff]
  rw [hC,Finset.card_erase_of_mem (by simp),Finset.card_attach] at hcard
  have hfi := hf i hi
  change (column U i).card=4 at hfi
  omega

#print axioms antichain_slack_five_v17
end Frankl78
