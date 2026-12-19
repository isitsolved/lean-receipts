import Frankl78.NineTransferV49

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- Triple rows in a region of size at most four. -/
theorem tiny_triples_v50 (R : Root F) (D : Finset α) (hd : D.card≤4) :
    ((crownTriplesV22 F).filter (fun A=>A⊆D)).card ≤ 2 := by
  by_cases he : D.card=4
  · exact no_three_in_four_v49 R he
  have sub : ((crownTriplesV22 F).filter (fun A=>A⊆D)) ⊆ {D} := by
    intro A ha
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp ha
    have h3 := (Finset.mem_filter.mp hm).2
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hs (by omega))
  exact (Finset.card_le_card sub).trans (by simp)

/-- Count the three omissions of each triple on a six-point maximum.
An omitted point allows two triples, plus at most three more if the
corresponding five-set is present. -/
theorem tail_six_v50 (R : Root F) {T : Family α} (hsub : T ⊆ F) (hU : UC T)
    (h0 : ∅ ∈ T) {M : Finset α} (hM : M ∈ T) (hmax : ∀ A ∈ T, A ⊆ M)
    (h6 : M.card=6) :
    (crownTriplesV22 T).card ≤ (T.filter (fun A=>5≤A.card)).card + 3 := by
  classical
  let C := crownTriplesV22 T
  let S := M.filter (fun x=>M.erase x ∈ T)
  have hsum : ∀ A∈C, 3 = ∑ x∈M, (if x∉A then 1 else 0 : ℕ) := by
    intro A ha
    obtain ⟨ht,h3⟩ := Finset.mem_filter.mp ha
    have hc := Finset.card_sdiff_add_card_eq_card (hmax A ht)
    have he : M.filter (fun x=>x∉A) = M\A := by ext; simp
    rw [Finset.sum_boole,Nat.cast_id,he]; omega
  have hu : ∀ x∈M, (∑ A∈C, (if x∉A then 1 else 0 : ℕ)) ≤
      2 + 3*(if M.erase x∈T then 1 else 0) := by
    intro x hx
    rw [Finset.sum_boole,Nat.cast_id]
    obtain ⟨D,hd⟩ := exists_threshold hU x ⟨∅,h0,by simp⟩
    have hs : D⊆M.erase x := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun e=>hd.2.1 (e ▸ hz),hmax D hd.1 hz⟩
    have hx5 := Finset.card_erase_add_one hx
    have hle := Finset.card_le_card hs
    have hsub' : C.filter (fun A => x∉A) ⊆ (crownTriplesV22 F).filter (fun A=>A⊆D) := by
      intro A ha
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ha
      obtain ⟨ht,h3⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub ht,h3⟩,hd.2.2 A ht hn⟩
    apply (Finset.card_le_card hsub').trans
    by_cases h5 : D.card=5
    · have hE := Finset.eq_of_subset_of_card_le hs (by omega)
      rw [if_pos (hE ▸ hd.1 : M.erase x∈T)]
      have h := triple_four_incidence_v49 (fun _ h => no_three_in_four_v49 R h) D
      rw [h5] at h
      norm_num [Nat.choose] at h
      omega
    · exact (tiny_triples_v50 R D (by omega)).trans (by omega)
  have hl := Finset.sum_congr (s₁:=C) rfl hsum
  rw [Finset.sum_comm] at hl
  have hh := Finset.sum_le_sum hu
  rw [←hl,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,h6] at hh
  let H := T.filter (fun A=>5≤A.card)
  have hm : M∈H := Finset.mem_filter.mpr ⟨hM,by omega⟩
  have hs : S.card ≤ (H.erase M).card := by
    apply Finset.card_le_card_of_injOn (fun x=>M.erase x)
    · intro x hx
      obtain ⟨hxM,hxT⟩ := Finset.mem_filter.mp hx
      have h := Finset.card_erase_add_one hxM
      exact Finset.mem_erase.mpr ⟨fun e=>by rw [e] at h;omega,Finset.mem_filter.mpr ⟨hxT,by omega⟩⟩
    · exact fun _ hx _ hy e => crown_erase_injective M (Finset.mem_filter.mp hx).1
        (Finset.mem_filter.mp hy).1 e
  have := Finset.card_erase_add_one hm
  change C.card ≤ H.card+3
  change C.card * 3 ≤ 6 * 2 + 3 * S.card at hh
  omega

#print axioms tail_six_v50
end Frankl78
