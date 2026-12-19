import Frankl78.OrdWeightV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000

theorem twelve_arith_69_v51 (k a b E N : ℕ) (hk : 33≤k) (hk' : k≤34)
    (hs : a+b+N+13=2*k) (he : E+92≤a+4*k) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N) (hb : b^2≤47*E+b)
    (hh : 4*(a*(60-k))≤max 11 (a+3)*(E-N))
    (hu : 204*b ≤ (4*k+4*a)*b+672+35*(E-N)) : False := by
  have ha := integer_tangent_v49 a 18
  have ha' := integer_tangent_v49 b 49
  have h1 : a≤8 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have hE := Nat.mul_le_mul_left (a+3) (show E-N≤65 by omega)
    have hL := Nat.mul_le_mul_left a (show 26≤60-k by omega)
    omega
  rw [max_eq_left (by omega)] at hh
  interval_cases k <;> interval_cases a <;> norm_num at hh hu <;> omega

theorem thirteen_arith_67_v51 (a b E N : ℕ)
    (hs : a+b+N=52) (he : E≤a+52) (hle : N≤E)
    (hh : 5*(a*32)≤max 10 (a+3)*(E-N))
    (hu : 184*b ≤ (132+4*a)*b+156+29*(E-N))
    (hv : b≤6 → 160*b ≤ (132+4*a)*b+16*(E-N)) :
    a=0 ∧ b=0 ∧ E=N := by
  have h1 : a≤7 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have := hh.trans (Nat.mul_le_mul_left _ (show E-N≤104 by omega))
    omega
  rw [max_eq_left (by omega)] at hh
  interval_cases a <;> norm_num at hu hv <;> omega

theorem no_flat_five_v51 (R : Root F) (hn : 12≤(activeGround F).card)
    (hs : 1<((F.erase ∅) \ ordinaryCrown (activeGround F)).card)
    (ha : (crownTriplesV22 ((F.erase ∅) \ ordinaryCrown (activeGround F))).card=0)
    (hb : (((F.erase ∅) \ ordinaryCrown (activeGround F)).filter (fun A=>A.card=4)).card=0)
    (he : (∑ A∈ordinaryResidual F,(A.card-5))=0) : False := by
  let G := (F.erase ∅) \ ordinaryCrown (activeGround F)
  have hh : ∀ A∈G,A∈F ∧ A.card=5 := by
    intro A hA
    obtain ⟨hA',hcut⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hA'
    have h3 := root_nonempty_rank_three R hf hne
    have h4 : A.card≠3 := fun h =>
      (show False from by
        have hm : A∈crownTriplesV22 G := Finset.mem_filter.mpr ⟨hA,h⟩
        have hp := Finset.card_pos.mpr ⟨A,hm⟩
        unfold G at hp
        omega)
    have h5 : A.card≠4 := by
      intro h
      have hm : A∈G.filter (fun A=>A.card=4) := Finset.mem_filter.mpr ⟨hA,h⟩
      have hp := Finset.card_pos.mpr ⟨A,hm⟩
      unfold G at hp
      omega
    have hm : A∈ordinaryResidual F := Finset.mem_sdiff.mpr ⟨hf,hcut⟩
    have hu := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5)
      (fun _ _=>Nat.zero_le _) hm
    dsimp only at hu
    exact ⟨hf,by omega⟩
  obtain ⟨A,hA,D,hD,hne⟩ := Finset.one_lt_card.mp hs
  obtain ⟨ha',ha5⟩ := hh A hA
  obtain ⟨hd',hd5⟩ := hh D hD
  have hjoin : A∪D∈G := by
    have hlo := Finset.card_le_card (show A⊆A∪D from Finset.subset_union_left)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,R.minimal.1.1 _ ha' _ hd'⟩,?_⟩
    · exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    intro h
    have := ordinary_member_min_v51 h
    have := Finset.card_union_le A D
    omega
  have hsize := (hh _ hjoin).2
  exact hne ((Finset.eq_of_subset_of_card_le (show A⊆A∪D from Finset.subset_union_left)
    (by omega)).trans (Finset.eq_of_subset_of_card_le (show D⊆A∪D from Finset.subset_union_right)
    (by omega)).symm)
end Frankl78
