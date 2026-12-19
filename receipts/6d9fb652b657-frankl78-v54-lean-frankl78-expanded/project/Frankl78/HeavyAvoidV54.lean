import Frankl78.TenFibreV53
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2500000
theorem heavy_avoid_v54 {M : Finset α} {W Z : Family α} {q : ℕ}
    (hm : M∈Z) (hmax : ∀ B∈Z,B⊆M) (ha : Absorbs Z W) (hw : W.Nonempty)
    (hav : ∀ x∈M,∃ B∈Z,x∉B ∧ q≤B.card)
    (h4 : ∀ T∈W,4≤(T∩M).card) (hq : q=5 ∨ q=6) (h6 : 6≤M.card) :
    4*W.card + (M.card-4) + min 3 (W.card-1-(if W.card≤3 then 0 else 1))*(q-4)
      ≤ ∑ T∈W,(T∩M).card := by
  let H := W.filter (fun B=> q≤(B∩M).card ∧ ¬M⊆B)
  let L := W.filter (fun B=> (B∩M).card<q)
  let K := W.filter (fun B=> q≤(B∩M).card)
  have hk : K.card+L.card=W.card := by
    have := Finset.card_filter_add_card_filter_not (s:=W) (fun B=>q≤(B∩M).card)
    simpa only [not_le] using this
  obtain ⟨T0,hT0⟩ := hw
  have hm0 := ha M hm T0 hT0
  have htop : M∪T0∈K := Finset.mem_filter.mpr ⟨hm0,by
    rw [Finset.inter_eq_right.mpr Finset.subset_union_left];omega⟩
  have hle : H.card+1≤K.card := by
    have hs : H ⊆ K.erase (M∪T0) := by
      intro B hB
      obtain ⟨hb,hbq,hb'⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_erase.mpr ⟨fun e=>hb' (e.symm ▸ Finset.subset_union_left),Finset.mem_filter.mpr ⟨hb,hbq⟩⟩
    have:=Finset.card_le_card hs
    have:=Finset.card_erase_add_one htop
    omega
  have hex : ∀ T∈L,∀ x∈M,x∉T → ∃ B∈H,T⊆B ∧ B⊆M∪T ∧ x∉B := by
    intro T ht x hx hxt
    obtain ⟨B,hB,hxb,hb⟩ := hav x hx
    have hnot : x∉B∪T := by simp [hxb,hxt]
    have hcard := Finset.card_le_card (Finset.subset_inter (Finset.subset_union_left : B⊆B∪T) (hmax B hB))
    exact ⟨B∪T,Finset.mem_filter.mpr ⟨ha B hB T (Finset.mem_filter.mp ht).1,by omega,fun h=>hnot (h hx)⟩,
      Finset.subset_union_right,Finset.union_subset_union (hmax B hB) (Finset.Subset.refl _),hnot⟩
  have h2 : ∀ T∈L,2≤(H.filter (fun B=>T⊆B)).card := by
    intro T ht
    have hlt := (Finset.mem_filter.mp ht).2
    obtain ⟨x,hx,hxt⟩ := Finset.not_subset.mp (show ¬M⊆T from fun h=>by
      rw [Finset.inter_eq_right.mpr h] at hlt;omega)
    obtain ⟨B,hB,hTB,hBT,_⟩:=hex T ht x hx hxt
    obtain ⟨y,hy,hyt⟩ := Finset.not_subset.mp (show ¬B⊆T from fun h=>by
      have := Finset.card_le_card (show B∩M ⊆ T∩M from Finset.inter_subset_inter_right h)
      have := (Finset.mem_filter.mp hB).2.1
      omega)
    obtain ⟨C,hC,hTC,_,hyc⟩:=hex T ht y ((Finset.mem_union.mp (hBT hy)).resolve_right hyt) hyt
    exact Finset.one_lt_card.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,hTB⟩,C,
      Finset.mem_filter.mpr ⟨hC,hTC⟩,fun he=>hyc (he ▸ hy)⟩
  have h3 : H.card≤2 → L.card≤1 := by
    intro he
    have hs : ∀ T∈L,∀ B∈H,T⊆B := by
      intro T ht B hb
      have heq := Finset.eq_of_subset_of_card_le
        (show H.filter (fun D=>T⊆D) ⊆ H from Finset.filter_subset _ _) (he.trans (h2 T ht))
      exact (Finset.mem_filter.mp (show B∈H.filter (fun D=>T⊆D) by rw [heq];exact hb)).2
    have hi : ∀ T∈L,∀ U∈L,U⊆T := by
      intro T ht U hu x hx
      apply Classical.byContradiction;intro hxt
      by_cases hxM : x∈M
      · obtain ⟨B,hb,_,_,hn⟩ := hex T ht x hxM hxt
        exact hn (hs U hu B hb hx)
      have hlt := (Finset.mem_filter.mp ht).2
      obtain ⟨y,hy,hyt⟩ := Finset.not_subset.mp (show ¬M⊆T from fun h=>by
        rw [Finset.inter_eq_right.mpr h] at hlt;omega)
      obtain ⟨B,hb,_,hb',_⟩ := hex T ht y hy hyt
      exact hxt ((Finset.mem_union.mp (hb' (hs U hu B hb hx))).resolve_left hxM)
    exact Finset.card_le_one.mpr (fun _ h _ g=>Finset.Subset.antisymm (hi _ g _ h) (hi _ h _ g))
  have h4' : L.Nonempty → 2≤H.card := by
    rintro ⟨T,ht⟩
    exact (h2 T ht).trans (Finset.card_filter_le _ _)
  have hcost : ∀ B∈W,4+(if q≤(B∩M).card then q-4 else 0)+(if M∪T0=B then M.card-q else 0)≤(B∩M).card := by
    intro B hB
    have := h4 B hB
    by_cases he : M∪T0=B
    · subst B
      rw [if_pos rfl,Finset.inter_eq_right.mpr Finset.subset_union_left]
      split <;> omega
    rw [if_neg he]
    split <;> omega
  have hsum := Finset.sum_le_sum hcost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_ite_eq,if_pos hm0] at hsum
  change W.card*4+K.card*(q-4)+(M.card-q)≤_ at hsum
  rw [←Finset.card_pos] at h4'
  rcases hq with rfl|rfl <;> split <;> omega
#print axioms heavy_avoid_v54
end Frankl78
