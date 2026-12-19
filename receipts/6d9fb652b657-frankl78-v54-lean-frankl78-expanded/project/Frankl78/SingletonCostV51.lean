import Frankl78.TraceFeeV51

namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2000000

theorem pair_count {U B : Finset α} (h : ∀ i∈U, i∉B) :
    (U.image (fun y => insert y B)).card = U.card := by
  apply Finset.card_image_iff.mpr
  intro y hy z _ he
  change insert y B = insert z B at he
  have hm : y ∈ insert z B := he ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hm).resolve_right (h y hy)

theorem two_avoids {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 4*t < (properUnselected A J Q).card)
    {W : Finset α} (hw : W ⊆ J) (hc : W.card ≤ 3) :
    ∃ D∈occupied A J, ∃ E∈occupied A J, (∀ i∈W, i∉D) ∧ (∀ i∈W, i∉E) ∧
      (∃ a∈D,a∉E) ∧ E.Nonempty := by
  obtain ⟨D,hd,hwD,a,ha,haj⟩ := avoid hb hp W hw (by omega)
  obtain ⟨E,he,hwE,b,hb,_⟩ := avoid hb hp (insert a W) (Finset.insert_subset haj hw)
    ((Finset.card_insert_le _ _).trans (by omega))
  exact ⟨D,hd,E,he,hwD,fun _ h=>hwE _ (Finset.mem_insert_of_mem h),
    ⟨a,ha,hwE _ (Finset.mem_insert_self _ _)⟩,b,hb⟩

theorem singleton_two (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 4*t < (properUnselected A J Q).card)
    (hs : (singles A J).card = 2) {x : α} (hx : x∈singles A J) :
    freq (low (properUnselected A J Q) J) x + 1 ≤ t := by
  obtain ⟨D,hd,E,he,hd',he',⟨a,ha,hae⟩,b,hb'⟩ := two_avoids hb hp
    (show singles A J ⊆ J from Finset.filter_subset _ _) (by omega)
  have hc := Finset.card_erase_add_one hx
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<((singles A J).erase x).card by omega)
  obtain ⟨hne,hqs⟩ := Finset.mem_erase.mp hq
  have hxa : a≠x := fun e => hd' _ hx (e ▸ ha)
  have hxb : x≠b := fun e => he' _ hx (e.symm ▸ hb')
  have hf := fee hQ (occ_insert hu hx he) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hb') hxb hqs
    (by simp [hne,he' q hqs]) hd (hd' q hqs) ha (by simp [hxa,hae])
  exact pay (hb x (Finset.mem_filter.mp hx).1) (Finset.card_pos.mpr ⟨_,hf⟩)

/-- The singleton at x forces all pure pairs with U. A trace outside
U and x excludes selection even when only one singleton is missed. -/
theorem pairs_fee (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {x : α} (hx : x∈singles A J) {U : Finset α} (hs : U ⊆ (singles A J).erase x)
    (hc : 2≤U.card) {D : Finset α} (hd : D∈occupied A J)
    (havoid : ∀ i∈insert x U,i∉D) (hne : D.Nonempty) :
    U.image (fun y => insert y ({x}:Finset α)) ⊆ fees (properUnselected A J Q) J x := by
  intro B hB
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨hne',hys⟩ := Finset.mem_erase.mp (hs hy)
  have h := Finset.card_erase_add_one hy
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<(U.erase y).card by omega)
  obtain ⟨hqy,hqu⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqx,hqs⟩ := Finset.mem_erase.mp (hs hqu)
  obtain ⟨a,ha⟩ := hne
  have hax : a≠x := fun e => havoid x (Finset.mem_insert_self _ _) (e ▸ ha)
  have hay : a≠y := fun e => havoid y (Finset.mem_insert_of_mem hy) (e ▸ ha)
  exact fee hQ (occ_insert hu hys (Finset.mem_filter.mp hx).2) (by simp)
    (Finset.mem_insert_self _ _) hne'.symm hqs (by simp [hqy,hqx])
    hd (havoid _ (Finset.mem_insert_of_mem hqu)) ha (by simp [hax,hay])

theorem singleton_three (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 4*t < (properUnselected A J Q).card)
    (hs : (singles A J).card = 3) {x : α} (hx : x∈singles A J) :
    freq (low (properUnselected A J Q) J) x + 4 ≤ t := by
  let U := (singles A J).erase x
  have hc : U.card=2 := by unfold U; have := Finset.card_erase_add_one hx; omega
  have hsub : U ⊆ singles A J := Finset.erase_subset _ _
  obtain ⟨D,hd,E,he,hd',he',⟨a,ha,hae⟩,hE⟩ := two_avoids hb hp
    (show singles A J ⊆ J from Finset.filter_subset _ _) (by omega)
  let B := U.image (fun y => insert y ({x}:Finset α))
  let K := fees (properUnselected A J Q) J x
  have hB : B ⊆ K := pairs_fee hu hQ hx (Finset.Subset.refl U) (by omega) hd
    (fun _ hi=>hd' _ (Finset.insert_subset hx hsub hi)) ⟨a,ha⟩
  have hbc : B.card=U.card := pair_count (fun y hy => by
    simpa using (Finset.mem_erase.mp hy).1)
  have hsingle : ∀ M∈occupied A J,(∀ i∈singles A J,i∉M) → M.Nonempty →
      insert x M ∈ K ∧ insert x M ∉ B := by
    intro M hm hn hm'
    obtain ⟨z,hz⟩ := hm'
    have hxz : x≠z := fun e => hn x hx (e.symm ▸ hz)
    have hmiss : U\insert x M = U := by
      ext i
      rw [Finset.mem_sdiff]
      exact and_iff_left_of_imp (fun hi => by
        have he' := (Finset.mem_erase.mp hi).1
        simp [he',hn _ (hsub hi)])
    refine ⟨fee_two hQ (occ_insert hu hx hm) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hz) hxz hsub (by rw [hmiss,hc];decide),?_⟩
    intro h
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp h
    have hy' : y∈insert x M := heq ▸ Finset.mem_insert_self _ _
    exact hn y (hsub hy) ((Finset.mem_insert.mp hy').resolve_left (Finset.mem_erase.mp hy).1)
  obtain ⟨hdK,hdB⟩ := hsingle D hd hd' ⟨a,ha⟩
  obtain ⟨heK,heB⟩ := hsingle E he he' hE
  have hne : insert x D ≠ insert x E := by
    intro e
    have hm : a∈insert x E := e ▸ Finset.mem_insert_of_mem ha
    exact hae ((Finset.mem_insert.mp hm).resolve_left (fun h => hd' x hx (h ▸ ha)))
  have hl := Finset.card_le_card (Finset.insert_subset hdK (Finset.insert_subset heK hB))
  rw [Finset.card_insert_of_not_mem (by simp [hne,hdB]),Finset.card_insert_of_not_mem heB,hbc,hc] at hl
  exact pay (hb x (Finset.mem_filter.mp hx).1) hl

theorem singleton_four (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 4*t < (properUnselected A J Q).card)
    (hs : 4≤(singles A J).card) {x : α} (hx : x∈singles A J) :
    freq (low (properUnselected A J Q) J) x + 6 ≤ t := by
  have := Finset.card_erase_add_one hx
  obtain ⟨U,hsub,hc⟩ := Finset.exists_subset_card_eq
    (show 3≤((singles A J).erase x).card by omega)
  have hus : U ⊆ singles A J := Finset.Subset.trans hsub (Finset.erase_subset _ _)
  obtain ⟨D,hd,hd',a,ha,_⟩ := avoid hb hp (insert x U)
    (Finset.Subset.trans (Finset.insert_subset hx hus) (Finset.filter_subset _ _))
    ((Finset.card_insert_le _ _).trans (by omega))
  let B := U.image (fun y => insert y ({x}:Finset α))
  let C := U.image (fun y => insert y (insert x D))
  let K := fees (properUnselected A J Q) J x
  have hB : B ⊆ K := pairs_fee hu hQ hx hsub (by omega) hd hd' ⟨a,ha⟩
  have hbc : B.card=U.card := pair_count (fun y hy => by
    simpa using (Finset.mem_erase.mp (hsub hy)).1)
  have hm : ∀ i∈U, i∉insert x D := fun i hi => by
    simp [(Finset.mem_erase.mp (hsub hi)).1,hd' i (Finset.mem_insert_of_mem hi)]
  have hcc : C.card=U.card := pair_count hm
  have hC : C ⊆ K := by
    intro M hM
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hM
    have hmiss : U\insert y (insert x D) = U.erase y := by
      ext i
      by_cases hi : i∈U
      · simp [hi,hm i hi]
      · simp [hi]
    have he := Finset.card_erase_add_one hy
    exact fee_two hQ (occ_insert hu (hus hy) (occ_insert hu hx hd)) (by simp)
      (Finset.mem_insert_self _ _) (Finset.mem_erase.mp (hsub hy)).1.symm hus
      (by rw [hmiss];omega)
  have hdis : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro M hM hM'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hM'
    have hax : a≠x := fun e=>hd' x (Finset.mem_insert_self _ _) (e ▸ ha)
    have hay : a≠y := fun e=>hd' y (Finset.mem_insert_of_mem hy) (e ▸ ha)
    have hm' : a∈insert y ({x}:Finset α) := by rw [←he];simp [ha]
    simp [hax,hay] at hm'
  have hl := Finset.card_le_card (Finset.union_subset hB hC)
  rw [Finset.card_union_of_disjoint hdis,hbc,hcc,hc] at hl
  exact pay (hb x (Finset.mem_filter.mp hx).1) hl
end Frankl78.Low51
