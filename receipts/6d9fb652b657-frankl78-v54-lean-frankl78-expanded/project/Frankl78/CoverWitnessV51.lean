import Frankl78.MinCoverV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J C : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

def fibreOne (P : Family α) (C : Finset α) (x : α) := P.filter (fun T=>T∩C={x})

theorem TraceCover.fibre (c : TraceCover A J Q C) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hc : C.card=4) {x : α} (hx : x∈C) :
    (properUnselected A J Q).card + 3 ≤ 3*t + (fibreOne (properUnselected A J Q) C x).card := by
  let P := properUnselected A J Q
  let D := C.erase x
  have hd : D.card=3 := by simp [D,Finset.card_erase_of_mem hx,hc]
  have hs : D⊆C := Finset.erase_subset _ _
  have hh : D.powersetCard 2 ⊆ occupied (many P D 2) D := by
    intro B hB
    obtain ⟨hbs,hc'⟩ := Finset.mem_powersetCard.mp hB
    apply lift_many _ hc'.ge
    obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (c.realize hu h0 (by decide : 0<2)
      (by omega) (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hbs hs,hc'⟩))
    exact Finset.mem_image.mpr ⟨T,ht,by
      change T∩D=B
      rw [← Finset.inter_eq_left.mpr hbs,←he]
      unfold traceOf
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs]⟩
  have hm := (Finset.card_le_card hh).trans Finset.card_image_le
  rw [Finset.card_powersetCard,hd] at hm
  have hm' : 3 ≤ (many P D 2).card := hm
  have h : (∑ T∈P, (1+(if 2≤(T∩D).card then 1 else 0) : ℕ)) ≤
      ∑ T∈P,((T∩D).card+(if T∩C={x} then 1 else 0) : ℕ) := by
    apply Finset.sum_le_sum
    intro T ht
    by_cases h : (T∩D).Nonempty
    · have := Finset.card_pos.mpr h
      split_ifs <;> omega
    have he : T∩C={x} := by
      have hh : ∀ i∈T∩C,i=x := by
        intro i hi
        by_contra hn
        obtain ⟨hiT,hic⟩ := Finset.mem_inter.mp hi
        exact h ⟨i,Finset.mem_inter.mpr ⟨hiT,Finset.mem_erase.mpr ⟨hn,hic⟩⟩⟩
      obtain ⟨i,hi⟩ := c.hit T ht
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hh i hi ▸ hi,hh⟩
    rw [if_pos he]
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
    Nat.cast_id,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  change P.card + (many P D 2).card ≤ (∑ T∈P,(T∩D).card)+(fibreOne P C x).card at h
  have hf : (∑ T∈P,(T∩D).card)≤D.card*t := budget_sum (J:=D) (fun _ hi=>hb _ (c.sub (hs hi)))
  rw [hd] at hf
  change P.card+3 ≤ 3*t+(fibreOne P C x).card
  omega

theorem TraceCover.witness (c : TraceCover A J Q C) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hc : C.card=4) (hp : 3*t<(properUnselected A J Q).card) (hbig : 7*t<2*(properUnselected A J Q).card+8)
    {y x : α} (hy : y∈J) (hx : x∈C) :
    ∃ u∈C.erase x, ∃ v∈C.erase x, u≠v ∧
      (∃ U∈A, y∉U ∧ U∩C={u}) ∧ (∃ V∈A, y∉V ∧ V∩C={v}) := by
  classical
  let P := properUnselected A J Q
  let D := (C.erase x).filter (fun z=>∃ T∈A,y∉T ∧ T∩C={z})
  suffices h : 1<D.card by
    obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hu
    obtain ⟨hc,hd⟩ := Finset.mem_filter.mp hv
    exact ⟨u,ha,v,hc,hn,hb,hd⟩
  by_contra! h
  have hd : D⊆C.erase x := Finset.filter_subset _ _
  have he := Finset.card_sdiff_add_card_eq_card hd
  have hx' := Finset.card_erase_add_one hx
  obtain ⟨u,hu',v,hv',hn⟩ := Finset.one_lt_card.mp
    (show 1<(C.erase x \ D).card by omega)
  let L := fibreOne P C u
  let R := fibreOne P C v
  obtain ⟨huc,hud⟩ := Finset.mem_sdiff.mp hu'
  obtain ⟨hvc,hvd⟩ := Finset.mem_sdiff.mp hv'
  obtain ⟨hux,huC⟩ := Finset.mem_erase.mp huc
  obtain ⟨hvx,hvC⟩ := Finset.mem_erase.mp hvc
  have hforced : ∀ z∈C.erase x, z∉D → fibreOne P C z ⊆ column P y := by
    intro z hz hn T ht
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    by_contra hyT
    exact hn (Finset.mem_filter.mpr ⟨hz,T,(Finset.mem_filter.mp hp).1,hyT,he⟩)
  have hl : L⊆column P y := hforced u huc hud
  have hr : R⊆column P y := hforced v hvc hvd
  have hlr : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    exact hn (Finset.singleton_injective ((Finset.mem_filter.mp hT).2.symm.trans
      (Finset.mem_filter.mp hT').2))
  have hf := c.fibre hb hu h0 hc huC
  have hf' := c.fibre hb hu h0 hc hvC
  change P.card+3≤3*t+L.card at hf
  change P.card+3≤3*t+R.card at hf'
  have hyc : (column P y).card≤t := hb y hy
  have hrl := (Finset.card_le_card hr).trans hyc
  change 7*t<2*P.card+8 at hbig
  change 3*t<P.card at hp
  obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<L.card by omega)
  have hyU := (Finset.mem_filter.mp (hl hU)).2
  have hxpair : ∀ z∈C, z≠u → ∃ T∈column P y,T∩C={u,z} := by
    intro z hz hzu
    obtain ⟨Z,hZ,hZe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (c.pure hz)).2
    have heq : (U∪Z)∩C={u,z} := by
      change Z∩C={z} at hZe
      rw [Finset.union_inter_distrib_right,(Finset.mem_filter.mp hU).2,hZe]
      rfl
    have hrk : ((U∪Z)∩C).card=2 := by rw [heq]; simp [Ne.symm hzu]
    have ht := hu U (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).1 Z hZ
    exact ⟨U∪Z,Finset.mem_filter.mpr ⟨c.proper ht (by omega) (by omega),
      Finset.mem_union_left _ hyU⟩,heq⟩
  obtain ⟨B,hB,hBe⟩ := hxpair x hx (Ne.symm hux)
  obtain ⟨E,hE,hEe⟩ := hxpair v hvC (Ne.symm hn)
  have hne : B≠E := by
    intro e
    have hm : x∈B∩C := by rw [hBe];simp
    rw [e,hEe] at hm
    simp [Ne.symm hux,Ne.symm hvx] at hm
  have hdis : Disjoint ({B,E} : Family α) (L∪R) := by
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    have h2 : (T∩C).card=2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hT
      rcases hT with rfl|rfl <;> simp [hBe,hEe,hux,hn]
    rcases Finset.mem_union.mp hT' with h|h <;> rw [(Finset.mem_filter.mp h).2] at h2 <;> simp at h2
  have hsub : ({B,E} : Family α) ∪ (L∪R) ⊆ column P y :=
    Finset.union_subset (Finset.insert_subset hB (Finset.singleton_subset_iff.mpr hE))
      (Finset.union_subset hl hr)
  have hh := (Finset.card_le_card hsub).trans hyc
  rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hlr] at hh
  simp only [Finset.card_insert_of_not_mem (show B∉({E}:Family α) by simp [hne]),Finset.card_singleton] at hh
  omega
end Frankl78.Low51
