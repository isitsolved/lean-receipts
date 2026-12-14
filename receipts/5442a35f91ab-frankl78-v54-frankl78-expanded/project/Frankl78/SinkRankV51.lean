import Frankl78.EightFlexibleV51
import Frankl78.TripleIncidenceV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

/-- A 36-row zero trace has top rank at least seven. Each small
absorbing fibre contributes at least three extra incidences. -/
theorem sink_rank_v51 (R : Root F) {G C X Y : Family α} {W : Finset α}
    (hg : G⊆F) (hu : UC G) (h0 : ∅∈G) (hw : ∀ A∈G,A⊆W)
    (h8 : W.card=8) (hl : G.card=36) (hc : C.card=5)
    (hx : 3≤X.card ∧ X.card≤4) (hy : 3≤Y.card ∧ Y.card≤4)
    (ha : Absorbs G C) (hb : Absorbs G X) (hd : Absorbs G Y) :
    4*(36+C.card+X.card+Y.card)+1 ≤
      (∑ A∈G,(A∩W).card)+(∑ A∈C,(A∩W).card)+(∑ A∈X,(A∩W).card)+(∑ A∈Y,(A∩W).card) := by
  obtain ⟨M,hm,_,hmx⟩ := exists_join_bound hu ∅ h0 G (fun _ h=>h)
  have hMW := hw M hm
  have hr : ∀ B∈G,B≠∅→3≤B.card := fun _ h=>root_nonempty_rank_three R (hg h)
  have h6 := Rank50.tail_min_top R hg hr hmx (by omega)
  obtain ⟨hcnt,hstat⟩ := Rank50.tail_stats h0 hr hm
  have h78 : 7≤M.card ∧ M.card≤8 := by
    refine ⟨?_,(Finset.card_le_card hMW).trans h8.le⟩
    by_contra! h
    have h6' : M.card=6 := by omega
    have hsix := tail_six_v50 R hg hu h0 hm hmx h6'
    have h4 : G.filter (fun A=>A.card=4) ⊆ M.powersetCard 4 := by
      intro A hA
      obtain ⟨ha,h4⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_powersetCard.mpr ⟨hmx A ha,h4⟩
    have h5 : G.filter (fun A=>5≤A.card) ⊆ insert M (M.powersetCard 5) := by
      intro A hA
      obtain ⟨ha,h5⟩ := Finset.mem_filter.mp hA
      by_cases he : A.card=5
      · exact Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr ⟨hmx A ha,he⟩)
      exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le (hmx A ha) (by omega)))
    have hl4 := Finset.card_le_card h4
    have hl5 := (Finset.card_le_card h5).trans (Finset.card_insert_le _ _)
    rw [Finset.card_powersetCard,h6'] at hl4 hl5
    norm_num [Nat.choose] at hl4 hl5
    omega
  have h7 := h78.1
  have hsumG : 4*G.card ≤ (∑ A∈G,(A∩W).card)+8 := by
    have he : (∑ A∈G,(A∩W).card)=crownRankSum G :=
      Finset.sum_congr rfl (fun A hA=>by rw [Finset.inter_eq_left.mpr (hw A hA)])
    have hp := Rank50.tail_pair R hg hu hm h7
    have ht := discrete_square_v51 (crownTriplesV22 G).card 7
    have h1 : 1≤(G.filter (fun A=>5≤A.card)).card :=
      Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
    omega
  have hf : ∀ T : Family α, 1≤T.card → T.card≤5 → Absorbs G T →
      4*T.card+3 ≤ ∑ A∈T,(A∩W).card := by
    intro T ht ht5 hT
    have hjoin : ∀ A∈T,∀ B∈G,B∪A∈T := fun A hA B hB=>hT B hB A hA
    have h := Eight51.flexible_fibre h6 (e:=4) (Y:=T) (Z:=G)
      (by decide) (by omega) (by omega) (by omega) h0 hm hmx hr hjoin (Finset.card_pos.mp ht)
    have hle : (∑ A∈T,(A∩M).card) ≤ ∑ A∈T,(A∩W).card :=
      Finset.sum_le_sum (fun A _=> Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl A) hMW))
    omega
  have hC := hf C (by omega) (by omega) ha
  have hX := hf X (by omega) (by omega) hb
  have hY := hf Y (by omega) (by omega) hd
  omega

#print axioms sink_rank_v51
end Frankl78
