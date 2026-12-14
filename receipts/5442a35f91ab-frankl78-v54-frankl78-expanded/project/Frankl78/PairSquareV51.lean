import Frankl78.PhysicalBudgetV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 3000000

theorem lift_credit {t : ℕ} (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    {M : Family α} (hm : M ⊆ occupied (properUnselected A J Q) J)
    (hne : ∀ B∈M,(B∩singles A J).Nonempty) :
    let P := properUnselected A J Q
    let S := singles A J
    2*P.card + (∑ B∈M,credit S B)+(heavy P J S).card ≤ (J.card+S.card)*t := by
  intro P S
  let H := heavy P J S
  let L := P \ H
  have hs : S⊆J := Finset.filter_subset _ _
  have he : M ⊆ occupied L J := by
    intro B hB
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp (hm hB)
    refine Finset.mem_image.mpr ⟨T,Finset.mem_sdiff.mpr ⟨ht,?_⟩,rfl⟩
    intro h
    have hn := hne _ hB
    change ((T∩J)∩S).Nonempty at hn
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs,(Finset.mem_filter.mp h).2.1] at hn
    simp at hn
  have hc : (∑ B∈M,credit S B) ≤ ∑ T∈L,credit S (traceOf J T) :=
    le_trans (Finset.sum_le_sum_of_subset he)
      (Finset.sum_image_le_of_nonneg (fun _ _=>Nat.zero_le _))
  have hcH : H.card ≤ ∑ T∈H,credit S (traceOf J T) := by
    have hle : (∑ _T∈H,(1:ℕ)) ≤ ∑ T∈H,credit S (traceOf J T) := by
      apply Finset.sum_le_sum
      intro T ht
      have h : 3 ≤ (traceOf J T).card := (Finset.mem_filter.mp ht).2.2
      unfold credit;omega
    simpa using hle
  have heq : (∑ T∈L,credit S (traceOf J T)) + (∑ T∈H,credit S (traceOf J T)) =
      ∑ T∈P,credit S (traceOf J T) := Finset.sum_sdiff (show H⊆P from Finset.filter_subset _ _)
  have htot : (∑ T∈P,(2+credit S (traceOf J T))) = ∑ T∈P, ((T∩J).card+(T∩S).card) := by
    apply Finset.sum_congr rfl
    intro T ht
    have h := trace_mass (A:=A) (J:=J) (Q:=Q)
      (show traceOf J T ∈ occupied P J from Finset.mem_image_of_mem _ ht)
    unfold credit traceOf
    change 2≤(T∩J).card+((T∩J)∩S).card at h
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at h
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs]
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_add_distrib] at htot
  have h1 : (∑ T∈P,(T∩J).card) ≤ J.card*t := budget_sum hb
  have h2 : (∑ T∈P,(T∩S).card) ≤ S.card*t := budget_sum (J:=S) (fun _ hi=>hb _ (hs hi))
  change 2*P.card + (∑ B∈M,credit S B)+H.card ≤ _
  rw [Nat.add_mul]
  omega

theorem light_square (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hu : UC A) (h0 : ∅∈A) (hj : 5≤J.card)
    (hs : (singles A J).card=2)
    (hw : 7*t<2*(properUnselected A J Q).card)
    (hw' : 8*t<2*(properUnselected A J Q).card+6) :
    let P := properUnselected A J Q
    let S := singles A J
    2*P.card + 2 + 8*(light P J S).card+(heavy P J S).card ≤ (J.card+S.card)*t := by
  intro P S
  let L := light P J S
  change S.card=2 at hs
  have hp : S∈occupied P J := pure_pairs hu h0 hQ hb (by omega)
    (Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl S,hs⟩)
  have hL : ∀ B∈L, B.card=2 ∧ Disjoint B S ∧ B∈occupied A J := by
    intro B hB
    obtain ⟨ho,hc⟩ := Finset.mem_filter.mp hB
    obtain ⟨hh,he⟩ := Finset.mem_filter.mp ho
    obtain ⟨U,hu',he'⟩ := Finset.mem_image.mp hh
    exact ⟨hc,Finset.disjoint_iff_inter_eq_empty.mpr he,
      Finset.mem_image.mpr ⟨U,(proper_mem_v17 hu').1,he'⟩⟩
  obtain ⟨x,y,hxy,hS⟩ := Finset.card_eq_two.mp hs
  have hx : x∈S := by rw [hS];simp
  have hy : y∈S := by rw [hS];simp
  let f := fun B : Finset α=>({insert x B,insert y B,S∪B}:Family α)
  have hlocal : ∀ B∈L, f B ⊆ occupied P J ∧
      (∀ T∈f B, (T∩S).Nonempty ∧ T\S=B) ∧ ∑ T∈f B,credit S T=8 := by
    intro B hB
    obtain ⟨hc,hd,ho⟩ := hL B hB
    have hxb : x∉B := fun h=>Finset.disjoint_left.mp hd h hx
    have hyb : y∉B := fun h=>Finset.disjoint_left.mp hd h hy
    have h3x : (insert x B).card=3 := by rw [Finset.card_insert_of_not_mem hxb,hc]
    have h3y : (insert y B).card=3 := by rw [Finset.card_insert_of_not_mem hyb,hc]
    have h4 : (S∪B).card=4 := by rw [Finset.card_union_of_disjoint hd.symm,hs,hc]
    have hi : (insert x B)∩S={x} := by
      rw [Finset.insert_inter_of_mem hx,Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
    have hj' : (insert y B)∩S={y} := by
      rw [Finset.insert_inter_of_mem hy,Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
    have hk : (S∪B)∩S=S := Finset.inter_eq_right.mpr Finset.subset_union_left
    have hX : insert x B∈occupied P J :=
      occthree hQ hb (by change (S.card+5)*t < _;rw [hs];exact hw)
        (by omega) (occ_insert hu hx ho) h3x
    have hY : insert y B∈occupied P J :=
      occthree hQ hb (by change (S.card+5)*t < _;rw [hs];exact hw)
        (by omega) (occ_insert hu hy ho) h3y
    have hxy' : insert x B ≠ insert y B := by
      intro e
      have := Finset.mem_insert_self x B
      rw [e] at this
      simp [hxy,hxb] at this
    have hXS : insert x B ≠ S := fun e=> by rw [e] at h3x;omega
    have hYS : insert y B ≠ S := fun e=> by rw [e] at h3y;omega
    have hXU : insert x B ≠ S∪B := fun e=> by rw [e] at h3x;omega
    have hYU : insert y B ≠ S∪B := fun e=> by rw [e] at h3y;omega
    have hcx : credit S (insert x B)=2 := by unfold credit;rw [h3x,hi,Finset.card_singleton]
    have hcy : credit S (insert y B)=2 := by unfold credit;rw [h3y,hj',Finset.card_singleton]
    have hcs : credit S S=2 := by simp [credit,hs]
    have hcu : credit S (S∪B)=4 := by unfold credit;rw [h4,hk,hs]
    have hU : S∪B∈occupied P J := by
      obtain ⟨T,hT,he⟩ := Finset.mem_image.mp (occ_join hu (occ_pure hu h0 (Finset.Subset.refl S)) ho)
      have hn : T∉selected J Q := by
        intro h
        have hm : ({insert x B,insert y B,S} : Family α) ⊆ occupied P J :=
          Finset.insert_subset hX (Finset.insert_subset hY (Finset.singleton_subset_iff.mpr hp))
        have hh := selected_cost hQ hb h hm (by
          intro U hU
          rw [he]
          simp only [Finset.mem_insert,Finset.mem_singleton] at hU
          rcases hU with rfl|rfl|rfl
          · exact Finset.insert_subset (Finset.mem_union_left _ hx) Finset.subset_union_right
          · exact Finset.insert_subset (Finset.mem_union_left _ hy) Finset.subset_union_right
          · exact Finset.subset_union_left)
        change 2*P.card+(∑ T∈({insert x B,insert y B,S}: Family α),credit S T)
          ≤ ((traceOf J T).card+S.card+2)*t at hh
        rw [he,h4,hs] at hh
        simp [hxy',hXS,hYS,hcx,hcy,hcs] at hh
        change 8*t<2*P.card+6 at hw'
        omega
      have hpr : ¬ J⊆T := by
        intro h
        unfold traceOf at he
        rw [Finset.inter_eq_right.mpr h] at he
        rw [←he] at h4
        omega
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,
        Finset.card_pos.mp (show 0<(traceOf J T).card by rw [he,h4];decide),hpr,hn⟩,he⟩
    refine ⟨Finset.insert_subset hX (Finset.insert_subset hY (Finset.singleton_subset_iff.mpr hU)),?_,?_⟩
    · intro T ht
      have hsd : T⊆S∪B ∧ B⊆T ∧ (T∩S).Nonempty := by
        simp only [f,Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl
        · exact ⟨Finset.insert_subset (Finset.mem_union_left _ hx) Finset.subset_union_right,
            Finset.subset_insert _ _,⟨x,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hx⟩⟩⟩
        · exact ⟨Finset.insert_subset (Finset.mem_union_left _ hy) Finset.subset_union_right,
            Finset.subset_insert _ _,⟨y,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hy⟩⟩⟩
        · exact ⟨Finset.Subset.refl _,Finset.subset_union_right,by rw [hk];exact ⟨x,hx⟩⟩
      refine ⟨hsd.2.2,Finset.Subset.antisymm (fun i h=>
        (Finset.mem_union.mp (hsd.1 (Finset.mem_sdiff.mp h).1)).resolve_left (Finset.mem_sdiff.mp h).2) ?_⟩
      exact fun i h=> Finset.mem_sdiff.mpr ⟨hsd.2.1 h,Finset.disjoint_left.mp hd h⟩
    · simp [f,hxy',hXU,hYU,hcx,hcy,hcu]
  have hn : S∉L.biUnion f := by
    intro h
    obtain ⟨B,hB,hf⟩ := Finset.mem_biUnion.mp h
    have he := ((hlocal B hB).2.1 _ hf).2
    have := (hL B hB).1
    rw [←he] at this
    simp at this
  have hdis : Set.PairwiseDisjoint (↑L : Set (Finset α)) f := by
    intro B hB C hC hne
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    exact hne (((hlocal B hB).2.1 T hT).2.symm.trans (((hlocal C hC).2.1 T hT').2))
  have hsub : insert S (L.biUnion f) ⊆ occupied P J := by
    apply Finset.insert_subset hp
    intro T ht
    obtain ⟨B,hB,hf⟩ := Finset.mem_biUnion.mp ht
    exact (hlocal B hB).1 hf
  have h := lift_credit hb hsub (by
    intro T ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
    obtain ⟨B,hB,hf⟩ := Finset.mem_biUnion.mp ht
    exact ((hlocal B hB).2.1 _ hf).1)
  dsimp only at h
  rw [Finset.sum_insert hn,Finset.sum_biUnion hdis,
    Finset.sum_const_nat (m:=8) (fun B hB=>(hlocal B hB).2.2)] at h
  have hcs : credit S S=2 := by simp [credit,hs]
  change 2*P.card + (credit S S+L.card*8)+(heavy P J S).card ≤ (J.card+S.card)*t at h
  rw [hcs] at h
  change 2*P.card + 2 + 8*L.card + _ ≤ _
  omega
end Frankl78.Low51
