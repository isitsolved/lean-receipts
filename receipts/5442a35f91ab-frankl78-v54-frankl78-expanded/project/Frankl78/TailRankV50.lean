import Frankl78.TailSixV50
import Frankl78.RankTestV50
import Frankl78.TripleTenV49
import Frankl78.FourFCV49

/-! On a union-closed subfamily of the root, the four-point restriction
controls the number of distinct ordered pairs of triples. The largest
row takes none of these pairs when it has size at least seven. -/
namespace Frankl78.Rank50
variable {α : Type*} [DecidableEq α] {F T : Family α}

set_option maxHeartbeats 2500000

theorem inherited_four (R : Root F) (hsub : T ⊆ F)
    (D : Finset α) (hd : D.card=4) :
    ((crownTriplesV22 T).filter (fun A => A ⊆ D)).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) (no_three_in_four_v49 R hd)
  intro A hA
  obtain ⟨ht,hs⟩ := Finset.mem_filter.mp hA
  obtain ⟨ha,h3⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub ha,h3⟩,hs⟩

theorem tail_pair (R : Root F) (hsub : T ⊆ F)
    (hU : UC T) {M : Finset α} (hM : M ∈ T) (h7 : 7 ≤ M.card) :
    (crownTriplesV22 T).card^2 + 10 ≤ (crownTriplesV22 T).card +
      2*(T.filter (fun A => A.card=4)).card + 10*(T.filter (fun A => 5≤A.card)).card := by
  let f:=crownTripleBlockV22 T
  have hfdis : ∀ A∈T,∀ B∈T,A≠B→Disjoint (f A) (f B) := by
    intro A hA B hB hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : T.biUnion f=crownOrderedPairsV22 T := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩:=Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hp':=Finset.mem_filter.mp hp
      have hpp:=Finset.mem_product.mp hp'.1
      have hR':=hU p.1 (Finset.mem_filter.mp hpp.1).1 p.2 (Finset.mem_filter.mp hpp.2).1
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hR',Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hb:=crown_disjoint_blocks_v22 T f hfdis
  rw [hpair] at hb
  have hp : ∀ A∈T, (f A).card + (if A=M then 10 else 0) ≤
      (if A.card=4 then 2 else 0) + (if 5≤A.card then 10 else 0) := by
    intro A _
    unfold f
    by_cases he : A=M
    · subst A
      have ht := crown_triple_block_exact_v27 T M
      simp [tailPairCapV27,show M.card≠4 by omega,show M.card≠5 by omega,
        show M.card≠6 by omega] at ht
      simp [ht,show 5≤M.card by omega]
    · have ht := triple_union_bound_ten_v49 (inherited_four R hsub) A
      rw [if_neg he]
      split_ifs at * <;> omega
  have h := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←hb,←Finset.sum_filter,
    ←Finset.sum_filter,←Finset.sum_filter] at h
  have he : T.filter (fun A => A=M)={M} := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hM,h⟩⟩
  simp only [he, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_singleton] at h
  have hcc := crown_ordered_pair_count_v22 T
  omega

theorem tail_min_top (R : Root F) (hsub : T ⊆ F)
    (hr : ∀ A ∈ T, A≠∅ → 3≤A.card)
    {M : Finset α} (hmax : ∀ A ∈ T, A ⊆ M) (hB : 17 ≤ T.card) : 6 ≤ M.card := by
  by_contra! hn
  by_cases h5 : M.card=5
  · have hc : (crownTriplesV22 T).filter (fun A => A ⊆ M) = crownTriplesV22 T :=
      Finset.filter_true_of_mem (fun A hA => hmax A (Finset.mem_filter.mp hA).1)
    have ht := triple_four_incidence_v49 (inherited_four R hsub) M
    rw [hc,h5] at ht
    change (crownTriplesV22 T).card * 2 ≤ 10 at ht
    have hs : T ⊆ insert ∅ (crownTriplesV22 T ∪ M.powersetCard 4 ∪ M.powersetCard 5) := by
      intro A hA
      by_cases emp : A=∅
      · simp [emp]
      refine Finset.mem_insert.mpr (Or.inr ?_)
      have hm := hmax A hA
      have hcard := Finset.card_le_card hm
      have h3 := hr A hA emp
      have hp : A.card=3 ∨ A.card=4 ∨ A.card=5 := by omega
      rcases hp with h|h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA,h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,h⟩)
    have hl := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    have hu := Finset.card_union_le (crownTriplesV22 T ∪ M.powersetCard 4) (M.powersetCard 5)
    have hv := Finset.card_union_le (crownTriplesV22 T) (M.powersetCard 4)
    rw [Finset.card_powersetCard,h5] at hu hv
    norm_num only [Nat.choose] at hu hv
    omega
  · have hs : T ⊆ M.powerset := fun A hA => Finset.mem_powerset.mpr (hmax A hA)
    have h := Finset.card_le_card hs
    rw [Finset.card_powerset] at h
    have h4 : M.card ≤ 4 := by omega
    have he : 2^M.card ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) h4
    omega

theorem tail_stats (h0 : (∅ : Finset α) ∈ T)
    (hr : ∀ A ∈ T, A≠∅ → 3≤A.card) {M : Finset α} (hM : M ∈ T) :
    let a := (crownTriplesV22 T).card
    let b := (T.filter (fun A => A.card=4)).card
    let N := (T.filter (fun A => 5≤A.card)).card
    T.card = a+b+N+1 ∧ 4*T.card + N + (M.card-5) ≤ crownRankSum T + a + 4 := by
  have c : ∀ A∈T, (if A.card=3 then 1 else 0 : ℕ) +
      (if A.card=4 then 1 else 0) + (if 5≤A.card then 1 else 0) +
      (if A=∅ then 1 else 0) = 1 := by
    intro A hA
    by_cases he : A=∅
    · simp [he]
    have hh := hr A hA he
    split_ifs <;> omega
  have r : ∀ A∈T, 4 + (if 5≤A.card then 1 else 0) +
      (if A=M then M.card-5 else 0) ≤ A.card +
      (if A.card=3 then 1 else 0) + (if A=∅ then 4 else 0) := by
    intro A hA
    by_cases he : A=∅
    · subst A
      by_cases hm : M=∅
      · simp [hm]
      simp [Ne.symm hm]
    have hh := hr A hA he
    by_cases hm : A=M
    · subst A
      split_ifs <;> omega
    split_ifs <;> omega
  have hc := Finset.sum_congr rfl c
  have hrk := Finset.sum_le_sum r
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',h0,hM,if_true,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,mul_one,Finset.sum_boole] at hc hrk
  dsimp only [crownTriplesV22,crownRankSum]
  omega


private theorem tail_numeric {B a b N S m : ℕ}
    (hB : 17 ≤ B ∧ B ≤ 23) (hcount : B = a+b+N+1)
    (hscore : 4*B + N + (m-5) ≤ S + a + 4)
    (h6 : 6 ≤ m) (hlarge : 1 ≤ N)
    (hexact : m = 6 → a ≤ N + 3)
    (hpair : 7 ≤ m → a^2 + 10 ≤ a + 2*b + 10*N) :
    3*(B-1)+min (B-3) 19 ≤ S := by
  have hsq : 12*a ≤ a^2+36 := by
    nlinarith [sq_nonneg ((a:ℤ) - 6)]
  by_cases he : m=6
  · have := hexact he
    omega
  have := hpair (by omega)
  omega

/-- Joint-tail rank floor obtained without numerical histogram enumeration. -/
theorem tail_floor (R : Root F) {T : Family α} (hsub : T ⊆ F) (hU : UC T)
    (h0 : (∅ : Finset α) ∈ T) (hr : ∀ A ∈ T, A≠∅ → 3≤A.card) :
    3*(T.card-1)+tailExcess T.card ≤ crownRankSum T := by
  obtain ⟨M,hM,_,hmax⟩ := exists_join_bound hU ∅ h0 T (fun _ h=>h)
  obtain ⟨hc,hs⟩ := tail_stats h0 hr hM
  unfold tailExcess
  split
  · next h =>
      have h6 := tail_min_top R hsub hr hmax h.1
      refine tail_numeric h hc hs h6 ?_ (tail_six_v50 R hsub hU h0 hM hmax)
        (tail_pair R hsub hU hM)
      exact Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hM,by omega⟩⟩
  · omega

#print axioms tail_floor
end Frankl78.Rank50
