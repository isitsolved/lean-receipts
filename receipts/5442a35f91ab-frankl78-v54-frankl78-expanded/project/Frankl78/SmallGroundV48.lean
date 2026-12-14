import Frankl78.CrownOrdinary

/-! Direct size and incidence bounds for normalized roots on at most
seven active coordinates. No small-ground transfer assumption. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_top_v48 (R : Root F) : activeGround F ∈ F := by
  obtain ⟨M,hM,_,hmax⟩ := exists_join_bound R.minimal.1.1 ∅ R.emptyMember F (fun _ h => h)
  have he : M = activeGround F := by
    apply Finset.Subset.antisymm (crown_member_ground hM)
    intro q hq
    obtain ⟨B,hB,hqB⟩ := mem_activeGround.mp hq
    exact hmax B hB hqB
  exact he ▸ hM

theorem root_rank_cap_v48 (R : Root F) :
    crownRankSum F ≤ (activeGround F).card * R.k := by
  rw [crown_incidence_identity (U:=activeGround F) (fun _ ht => crown_member_ground ht)]
  calc
    _ ≤ ∑ _x ∈ activeGround F, R.k := Finset.sum_le_sum (fun x _ => root_cap R x)
    _ = _ := by simp

/-- Remove the empty set and a prescribed subfamily of high ranks.
The cost of having rank three instead of four is paid once per triple. -/
theorem root_cut_rank_v48 (R : Root F) (B : Family α)
    (hb : B ⊆ F.erase ∅) :
    ∃ G : Family α, G ⊆ F ∧ G.card + B.card = 2*R.k ∧
      crownRankSum G + crownRankSum B = crownRankSum F ∧
      3*G.card ≤ crownRankSum G ∧
      4*G.card ≤ crownRankSum G + (G.filter (fun T => T.card = 3)).card := by
  let S := F.erase (∅ : Finset α)
  let G := S \ B
  have sub : G ⊆ S := Finset.sdiff_subset
  have small : ∀ T ∈ G, 3 ≤ T.card := by
    intro T hT
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp (sub hT)
    exact root_nonempty_rank_three R hf hne
  have hc : S.card + 1 = F.card := Finset.card_erase_add_one R.emptyMember
  have hr : crownRankSum S = crownRankSum F := by
    simpa [crownRankSum,S] using Finset.sum_erase_add F Finset.card R.emptyMember
  refine ⟨G, Finset.Subset.trans sub (Finset.erase_subset _ _),?_,?_,
    crown_rank_sum_ge small, crown_rank_sum_minima small⟩
  · have hsize := R.size
    have eq : G.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hb
    omega
  · rw [←hr]
    exact Finset.sum_sdiff hb

theorem triple_cap_v48 {G : Family α} (sub : G ⊆ F) :
    (G.filter (fun T => T.card = 3)).card ≤ (activeGround F).card.choose 3 := by
  rw [←Finset.card_powersetCard]
  apply Finset.card_le_card
  intro T ht
  obtain ⟨hg,he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_powersetCard.mpr ⟨crown_member_ground (sub hg),he⟩

theorem root_ge_seven_v48 (R : Root F) : 7 ≤ (activeGround F).card := by
  by_contra! hn
  obtain ⟨G,hg,hsize,hr,_,h4⟩ := root_cut_rank_v48 R ∅ (Finset.empty_subset _)
  have hinc := le_trans (root_rank_cap_v48 R)
    (Nat.mul_le_mul_right R.k (show (activeGround F).card ≤ 6 by omega))
  have htr := le_trans (triple_cap_v48 hg)
    (Nat.choose_le_choose 3 (show (activeGround F).card ≤ 6 by omega))
  have h13 := root_min_frequency R
  have hhk := root_h_bounds R
  rw [Finset.card_empty] at hsize
  change _ ≤ 20 at htr
  omega

/-- A proper implication on seven points removes all ten triples
    with the source, without the sink. -/
theorem triple_cap_imp_v48 {G : Family α} (sub : G ⊆ F)
    (hn : (activeGround F).card = 7) {p v : α} (hp : p ∈ activeGround F)
    (hv : v ∈ activeGround F) (hne : p ≠ v) (hi : ∀ T ∈ F, p∈T → v∈T) :
    (G.filter (fun T => T.card = 3)).card ≤ 25 := by
  let U := activeGround F
  let W := (U.erase v).erase p
  let T := G.filter (fun M => M.card = 3)
  let Z := U.powersetCard 3
  have he : W.card = 5 := by
    have h := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne,hp⟩)
    have h' := Finset.card_erase_add_one hv
    dsimp [W,U]; omega
  have ht : T ⊆ Z := by
    intro M hm
    obtain ⟨hg,h3⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_powersetCard.mpr ⟨crown_member_ground (sub hg),h3⟩
  have hc : (W.powersetCard 2).card ≤ (Z \ T).card := by
    apply Finset.card_le_card_of_injOn (fun M => insert p M)
    · intro M hm
      obtain ⟨hw,h2⟩ := Finset.mem_powersetCard.mp hm
      have hpm : p ∉ M := fun h => (Finset.mem_erase.mp (hw h)).1 rfl
      have hvm : v ∉ M := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hw h)).2).1 rfl
      apply Finset.mem_sdiff.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        refine ⟨Finset.insert_subset hp ?_,?_⟩
        · exact fun _ h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hw h)).2).2
        · rw [Finset.card_insert_of_not_mem hpm,h2]
      · intro h
        have hh := hi _ (sub (Finset.mem_filter.mp h).1) (Finset.mem_insert_self p M)
        exact (Finset.mem_insert.mp hh).elim (Ne.symm hne) hvm
    · intro M hm N hn' h
      have h1 : p ∉ M := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hm).1 h)).1 rfl
      have h2 : p ∉ N := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hn').1 h)).1 rfl
      have h3 := congrArg (fun S : Finset α => S.erase p) h
      simpa [h1,h2] using h3
  have heq := Finset.card_sdiff_add_card_eq_card ht
  have hz : Z.card = 35 := by unfold Z U; rw [Finset.card_powersetCard,hn]; decide
  rw [Finset.card_powersetCard,he] at hc
  change 10 ≤ _ at hc
  change T.card ≤ 25
  omega

theorem root_ge_eight_v48 (R : Root F) : 8 ≤ (activeGround F).card := by
  by_contra! h
  have hn : (activeGround F).card = 7 := by have := root_ge_seven_v48 R; omega
  let U := activeGround F
  have htop : U ∈ F := root_top_v48 R
  have hnu : U.card = 7 := hn
  have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  have hcap := root_rank_cap_v48 R
  rw [hn] at hcap
  by_cases hh : ordinaryCrown U ⊆ F
  · have hsub : ordinaryCrown U ⊆ F.erase ∅ := by
      intro T ht
      apply Finset.mem_erase.mpr
      refine ⟨?_,hh ht⟩
      rcases Finset.mem_insert.mp ht with h | h
      · exact h ▸ hne
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        have he := Finset.card_erase_add_one hx
        exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    obtain ⟨G,hg,hsize,hr,h3,h4⟩ := root_cut_rank_v48 R _ hsub
    have htr := triple_cap_v48 hg
    rw [hn] at htr
    change _ ≤ 35 at htr
    have hsum : crownRankSum (ordinaryCrown U) = 49 := by
      rw [crown_incidence_identity (U:=U) (fun T ht => crown_member_ground (hh ht))]
      calc
        _ = ∑ _x ∈ U, U.card := Finset.sum_congr rfl (fun _ hx => ordinary_crown_freq hx)
        _ = 49 := by simp [hnu]
    rw [ordinary_crown_card,hnu] at hsize
    omega
  · have hspan : R.h + 5 ≤ R.k := by
      by_contra! hu
      exact hh (root_ordinary_crown_subset R (by omega))
    have h13 := root_min_frequency R
    obtain ⟨y,hy,hmiss⟩ : ∃ y ∈ U, U.erase y ∉ F := by
      by_contra! hfull
      apply hh
      intro T ht
      rcases Finset.mem_insert.mp ht with e | h
      · exact e.symm ▸ htop
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        exact hfull y hy
    obtain ⟨M,hm⟩ := exists_threshold R.minimal.1.1 y ⟨∅,R.emptyMember,by simp⟩
    have hs : M ⊆ U.erase y := by
      intro q hq
      exact Finset.mem_erase.mpr ⟨fun he => hm.2.1 (he ▸ hq),crown_member_ground hm.1 hq⟩
    have ns : ¬ U.erase y ⊆ M := fun h => hmiss ((Finset.Subset.antisymm hs h) ▸ hm.1)
    obtain ⟨p,hp,hpm⟩ := Finset.not_subset.mp ns
    obtain ⟨hpy,hpu⟩ := Finset.mem_erase.mp hp
    have hi : ∀ T ∈ F, p ∈ T → y ∈ T := by
      intro T ht hpt
      by_contra hyT
      exact hpm (hm.2.2 T ht hyT hpt)
    have hB : ({U} : Family α) ⊆ F.erase ∅ :=
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne,htop⟩)
    obtain ⟨G,hg,hsize,hr,_,h4⟩ := root_cut_rank_v48 R _ hB
    have htr := triple_cap_imp_v48 hg hn hpu hy hpy hi
    rw [Finset.card_singleton] at hsize
    have ht : crownRankSum ({U} : Family α) = 7 := by simp [crownRankSum,hnu]
    have hz : R.z ∈ U := mem_activeGround.mpr R.zActive
    have hzcard : (U.erase R.z).card = 6 := by have := Finset.card_erase_add_one hz; omega
    have hrest : (∑ x ∈ U.erase R.z, freq F x) ≤ 6*R.k := by
      calc
        _ ≤ ∑ _x ∈ U.erase R.z, R.k := Finset.sum_le_sum (fun x _ => root_cap R x)
        _ = _ := by simp [hzcard]
    have hall := crown_incidence_identity (G:=F) (U:=U) (fun _ ht => crown_member_ground ht)
    rw [←Finset.sum_erase_add U (freq F) hz, ←upper_card] at hall
    change crownRankSum F = _ + R.h at hall
    omega

#print axioms root_ge_eight_v48
end Frankl78
