import Frankl78.CrownOrdinary

/-! The nine-element rows in the two stars must contain the same
six-element core. Their three-element complements occupy disjoint
subsets of the remaining eight labels. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]

private def top_support_v50 (P : Family α) (T : Finset α) : Finset α :=
  (P.filter (fun A=>A.card=9)).biUnion (fun A=>A\T)

private theorem top_star_bound_v50 {X T : Finset α} {P : Family α}
    (ht : T.card=6) (hp : P.card=21)
    (hps : ∀ A∈P,A⊆X ∧ A.card≤9) (he : ∃ A∈P,A.card=9)
    (hcore : ∀ A∈P, A.card=9 → T⊆A) :
    let U := top_support_v50 P T
    U⊆X\T ∧ 3≤U.card ∧ crownRankSum P ≤ 168 + U.card.choose 3 := by
  let U := top_support_v50 P T
  let H := P.filter (fun A => A.card=9)
  have h1 : U⊆X\T := by
    intro x hx
    obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ha,ht⟩ := Finset.mem_sdiff.mp hxA
    exact Finset.mem_sdiff.mpr ⟨(hps A (Finset.mem_filter.mp hA).1).1 ha,ht⟩
  have hmap : ∀ A∈H, A\T ∈ U.powersetCard 3 := by
    intro A hA
    obtain ⟨ha,h9⟩ := Finset.mem_filter.mp hA
    have hcard := Finset.card_sdiff_add_card_eq_card (hcore A ha h9)
    apply Finset.mem_powersetCard.mpr
    exact ⟨fun x hx=>Finset.mem_biUnion.mpr ⟨A,hA,hx⟩,by omega⟩
  have h3 : 3 ≤ U.card := by
    obtain ⟨A,hA,h9⟩ := he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (hmap A (Finset.mem_filter.mpr ⟨hA,h9⟩))
    exact hc ▸ Finset.card_le_card hs
  have hinj : Set.InjOn (fun A=>A\T) (↑H : Set (Finset α)) := by
    intro A ha B hb he
    have htA := hcore A (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    have htB := hcore B (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    change A\T=B\T at he
    calc
      A = A\T ∪ T := (Finset.sdiff_union_of_subset htA).symm
      _ = B\T ∪ T := by rw [he]
      _ = B := Finset.sdiff_union_of_subset htB
  have hhc := Finset.card_le_card_of_injOn (fun A=>A\T) hmap hinj
  rw [Finset.card_powersetCard] at hhc
  have hsum : (∑ A∈P,A.card) ≤ ∑ A∈P, (8+(if A.card=9 then 1 else 0 : ℕ)) := by
    apply Finset.sum_le_sum
    intro A hA
    have := (hps A hA).2
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp,
      Finset.sum_boole,Nat.cast_id] at hsum
  change crownRankSum P ≤ 21*8 + H.card at hsum
  exact ⟨h1,h3,hsum.trans (Nat.add_le_add_left hhc 168)⟩

theorem top_stars_sharp_v50 {X T : Finset α} {P Q : Family α}
    (hx : X.card=14) (ht : T.card=6) (htx : T⊆X)
    (hp : P.card=21) (hq : Q.card=21)
    (hps : ∀ A∈P,A⊆X ∧ A.card≤9) (hqs : ∀ B∈Q,B⊆X ∧ B.card≤9)
    (he : ∃ A∈P,A.card=9) (hf : ∃ B∈Q,B.card=9)
    (hcross : ∀ A∈P,∀ B∈Q, (A∩B).card≤1 ∨ A∩B=T) :
    crownRankSum P + crownRankSum Q ≤ 347 := by
  let U := top_support_v50 P T
  let V := top_support_v50 Q T
  have h9 : ∀ A∈P, A.card=9 → ∀ B∈Q, B.card=9 → A∩B=T := by
    intro A hA ha B hB hb
    have hc := Finset.card_union_add_card_inter A B
    have hs := Finset.card_le_card (Finset.union_subset (hps A hA).1 (hqs B hB).1)
    exact (hcross A hA B hB).resolve_left (by omega)
  have hcP : ∀ A∈P, A.card=9 → T⊆A := by
    intro A hA ha
    obtain ⟨B,hB,hb⟩ := hf
    rw [←h9 A hA ha B hB hb]
    exact Finset.inter_subset_left
  have hcQ : ∀ B∈Q, B.card=9 → T⊆B := by
    intro B hB hb
    obtain ⟨A,hA,ha⟩ := he
    rw [←h9 A hA ha B hB hb]
    exact Finset.inter_subset_right
  obtain ⟨hu,hu3,hur⟩ := top_star_bound_v50 ht hp hps he hcP
  obtain ⟨hv,hv3,hvr⟩ := top_star_bound_v50 ht hq hqs hf hcQ
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hU hV
    obtain ⟨A,ha,hxA⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨B,hb,hxB⟩ := Finset.mem_biUnion.mp hV
    obtain ⟨hA,hA9⟩ := Finset.mem_filter.mp ha
    obtain ⟨hB,hB9⟩ := Finset.mem_filter.mp hb
    apply (Finset.mem_sdiff.mp hxA).2
    rw [←h9 A hA hA9 B hB hB9]
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1,(Finset.mem_sdiff.mp hxB).1⟩
  have h8 := Finset.card_le_card (Finset.union_subset hu hv)
  rw [Finset.card_union_of_disjoint hd] at h8
  have hdiff := Finset.card_sdiff_add_card_eq_card htx
  have hcomb : ∀ (u v : ℕ), 3≤u → 3≤v → u+v≤8 →
      u.choose 3 + v.choose 3 ≤ 11 := by
    intro u v hu hv huv
    have hu5 : u ≤ 5 := by omega
    have hv5 : v ≤ 5 := by omega
    interval_cases u <;> interval_cases v <;> first | decide | omega
  have h11 := hcomb U.card V.card hu3 hv3 (by omega)
  dsimp only [U,V] at h11
  omega

theorem top_stars_v50 {X T : Finset α} {P Q : Family α}
    (hx : X.card=14) (ht : T.card=6) (htx : T⊆X)
    (hp : P.card=21) (hq : Q.card=21)
    (hps : ∀ A∈P,A⊆X ∧ A.card≤9) (hqs : ∀ B∈Q,B⊆X ∧ B.card≤9)
    (he : ∃ A∈P,A.card=9) (hf : ∃ B∈Q,B.card=9)
    (hcross : ∀ A∈P,∀ B∈Q, (A∩B).card≤1 ∨ A∩B=T) :
    crownRankSum P + crownRankSum Q ≤ 349 :=
  (top_stars_sharp_v50 hx ht htx hp hq hps hqs he hf hcross).trans (by decide)

#print axioms top_stars_v50
end Frankl78
