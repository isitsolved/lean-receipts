import Frankl78.CoverWitnessV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J C : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2800000

theorem TraceCover.edge_budget (c : TraceCover A J Q C) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hc : C.card=4) {y : α} (hy : y∉C) :
    let P := properUnselected A J Q
    P.card + 6 + (many P C 2 ∩ physicalSources A y).card + (many P C 3).card ≤ 4*t := by
  intro P
  let K := many P C 2
  let L := K \ physicalSources A y
  have hsub : C.powersetCard 2 ⊆ occupied L C := by
    intro D hD
    obtain ⟨T,ht,he⟩ := Finset.mem_image.mp
      (c.realize hu h0 (by decide : 0<2) (by omega) hD)
    have h2 := (Finset.mem_powersetCard.mp hD).2
    have hr : (T∩C).card=2 := by change (traceOf C T).card=2; rw [he,h2]
    by_cases hs : T∈physicalSources A y
    · have htr : traceOf C (insert y T)=D := by
        unfold traceOf
        rw [Finset.insert_inter_of_not_mem hy]
        exact he
      have hc' : ((insert y T)∩C).card=2 := by rw [Finset.insert_inter_of_not_mem hy,hr]
      have hp := c.proper (Finset.mem_filter.mp hs).2.2 (by omega) (by omega)
      refine Finset.mem_image.mpr ⟨insert y T,Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hp,hc'.ge⟩,?_⟩,htr⟩
      intro hs'
      exact (Finset.mem_filter.mp hs').2.1 (Finset.mem_insert_self _ _)
    exact Finset.mem_image.mpr ⟨T,Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨ht,hr.ge⟩,hs⟩,he⟩
  have hl := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_powersetCard,hc] at hl
  have hl' : 6≤L.card := hl
  have hk : L.card+(K∩physicalSources A y).card=K.card :=
    Finset.card_sdiff_add_card_inter _ _
  have he := c.sum hb
  change P.card+K.card+(many P C 3).card ≤ C.card*t at he
  rw [hc] at he
  change P.card+6+(K∩physicalSources A y).card+(many P C 3).card ≤ 4*t
  omega

theorem TraceCover.source_one (c : TraceCover A J Q C) {t : ℕ}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hc : C.card=4) (hp : 4*t<(properUnselected A J Q).card+10)
    {y : α} (hy : y∈J) (hn : y∉C) (hs : 5≤(physicalSources A y).card) :
    ∃ B∈physicalSources A y, ∃ x∈C, B∩C={x} := by
  let P := properUnselected A J Q
  have he := c.edge_budget hb hu h0 hc hn
  dsimp only at he
  have hh := four_unselected_sources hQ hs
  have hlt : (many P C 2 ∩ physicalSources A y).card < (unselectedSources A J Q y).card := by
    unfold P;omega
  obtain ⟨B,hB,hnot⟩ := pickOutsideV13 hlt
  obtain ⟨hsrc,hns⟩ := Finset.mem_filter.mp hB
  obtain ⟨ha,hyB,hya⟩ := Finset.mem_filter.mp hsrc
  have hpos : (B∩J).Nonempty := by
    by_contra hz
    have heq : insert y B ∩ C = ∅ := by
      rw [Finset.insert_inter_of_not_mem hn]
      exact Finset.not_nonempty_iff_eq_empty.mp (fun ⟨i,hi⟩=>hz ⟨i,Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hi).1,c.sub (Finset.mem_inter.mp hi).2⟩⟩)
    have hnot' : insert y B ∉ selected J Q := by
      intro h
      obtain ⟨q,hq,hq'⟩ := Finset.mem_image.mp h
      have hle : C.card≤1 := Finset.card_le_one.mpr (by
        have hqz : ∀ i∈C,i=q := by
          intro i hi
          apply c.miss i hi q hq
          rw [hq']
          intro h
          have hm := Finset.mem_inter.mpr ⟨h,hi⟩
          rw [heq] at hm
          simp at hm
        exact fun i hi j hj=>(hqz i hi).trans (hqz j hj).symm)
      omega
    have hnotfull : ¬J⊆insert y B := by
      intro h
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<C.card by omega)
      have hm := Finset.mem_inter.mpr ⟨h (c.sub hi),hi⟩
      rw [heq] at hm
      simp at hm
    have hit := c.hit _ (Finset.mem_filter.mpr ⟨hya,
      ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hy⟩⟩,hnotfull,hnot'⟩)
    rw [heq] at hit
    simp at hit
  have hpB : B∈P := Finset.mem_filter.mpr ⟨ha,hpos,fun h=>hyB (h hy),hns⟩
  have hsmall : ¬ 2≤(B∩C).card := fun h=>hnot (Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨hpB,h⟩,hsrc⟩)
  have hp' := Finset.card_pos.mpr (c.hit B hpB)
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (B∩C).card=1 by omega)
  exact ⟨B,hsrc,x,(Finset.mem_inter.mp (show x∈B∩C by rw [hx];simp)).2,hx⟩

theorem TraceCover.source_proper (c : TraceCover A J Q C)
    (hQ : ∀ i∈J, Threshold A i (Q i)) {y : α} (hy : y∈J) (hn : y∉C)
    {T : Finset α} (hs : T∈physicalSources A y) (hp : 0<(T∩C).card) (hlt : (T∩C).card<C.card) :
    T∈properUnselected A J Q := by
  obtain ⟨ha,hyT,hya⟩ := Finset.mem_filter.mp hs
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  refine Finset.mem_filter.mpr ⟨ha,⟨i,Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hi).1,c.sub (Finset.mem_inter.mp hi).2⟩⟩,
    fun h=>hyT (h hy),?_⟩
  intro h
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
  have hqy : q=y := by
    by_contra h
    have hqt : q∉T := by rw [← he];exact (hQ _ hq).2.1
    have hsub := (hQ q hq).2.2 _ hya (by simp [h,hqt])
    rw [he] at hsub
    exact hyT (hsub (Finset.mem_insert_self _ _))
  have hsub : C⊆T := by
    intro x hx
    rw [← he]
    exact Classical.byContradiction (fun h=>hn ((c.miss x hx q hq h).trans hqy ▸ hx))
  rw [Finset.inter_eq_right.mpr hsub] at hlt
  omega
end Frankl78.Low51
