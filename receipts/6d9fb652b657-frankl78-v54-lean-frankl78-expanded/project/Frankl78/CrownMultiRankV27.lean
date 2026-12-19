import Frankl78.CrownPositiveRank

/-! Multi-target capacity interface. No positive exclusion for r≥2 is claimed.
The rank multiset encoding and physical bridge are still separate obligations. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def manyAllowedV27 (J Targets : Family α) (V : Finset α) : Prop :=
  V.card≤1 ∨ V∈J ∨ V∈Targets

def rankCountManyV27 (W M t i : ℕ) (Targets : Family α) : ℕ :=
  rankChooseV26 (W-t) i 0 + t*rankChooseV26 (W-t) i 1 +
  min M (t/2)*rankChooseV26 (W-t) i 2 +
  ∑ T∈Targets,(if T.card≤t then rankChooseV26 (W-t) i T.card else 0)

theorem rank_count_many_v27 {X D : Finset α} {P J Targets : Family α} {M i : ℕ}
    (hD : D⊆X) (hP : ∀ A∈P,A⊆X)
    (hJ : CrownPairsV22 X J) (hM : J.card≤M)
    (hcross : ∀ A∈P,manyAllowedV27 J Targets (A∩D)) :
    (rankRowsV26 P i).card≤rankCountManyV27 X.card M D.card i Targets := by
  classical
  let R := rankRowsV26 P i
  let R0 := R.filter (fun A=>(A∩D).card=0)
  let R1 := R.filter (fun A=>(A∩D).card=1)
  let R2 := R.filter (fun A=>A∩D∈J)
  let RT := R.filter (fun A=>A∩D∈Targets)
  let K := J.filter (fun C=>C⊆D)
  have hrow : ∀ A∈R,A⊆X ∧ A.card=i := by
    intro A hA
    have h := Finset.mem_filter.mp hA
    exact ⟨hP A h.1,h.2⟩
  have h0 := rank_intersection_fibre_v26 (R:=R0) (K:={∅}) (i:=i) (v:=0) hD
    (fun A hA=>by
      have ha := Finset.mem_filter.mp hA
      exact ⟨(hrow A ha.1).1,(hrow A ha.1).2,by simpa using Finset.card_eq_zero.mp ha.2⟩)
    (by simp)
  have h1 := rank_intersection_fibre_v26 (R:=R1) (K:=D.powersetCard 1) (i:=i) (v:=1) hD
    (fun A hA=>by
      have ha := Finset.mem_filter.mp hA
      exact ⟨(hrow A ha.1).1,(hrow A ha.1).2,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,ha.2⟩⟩)
    (fun C hC=>(Finset.mem_powersetCard.mp hC).2)
  have h2 := rank_intersection_fibre_v26 (R:=R2) (K:=K) (i:=i) (v:=2) hD
    (fun A hA=>by
      have ha := Finset.mem_filter.mp hA
      exact ⟨(hrow A ha.1).1,(hrow A ha.1).2,Finset.mem_filter.mpr ⟨ha.2,Finset.inter_subset_right⟩⟩)
    (fun C hC=>(hJ.1 C (Finset.mem_filter.mp hC).1).2)
  have hK := crown_matching_inside_v22 (D:=D) hJ hM
  change K.card≤min M (D.card/2) at hK
  have h2' := le_trans h2 (Nat.mul_le_mul_right _ hK)
  let block (T : Finset α) := R.filter (fun A=>A∩D=T)
  have hdis : ∀ A∈Targets,∀ B∈Targets,A≠B→Disjoint (block A) (block B) := by
    intro A ha B hb hne
    apply Finset.disjoint_left.mpr
    intro V hv hw
    exact hne ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2)
  have hpart : Targets.biUnion block=RT := by
    ext A
    simp only [RT,block,Finset.mem_biUnion,Finset.mem_filter]
    constructor
    · rintro ⟨T,hT,hA,he⟩
      exact ⟨hA,he.symm ▸ hT⟩
    · rintro ⟨hA,hT⟩
      exact ⟨A∩D,hT,hA,rfl⟩
  have ht' : RT.card≤∑ T∈Targets,(if T.card≤D.card then rankChooseV26 (X.card-D.card) i T.card else 0) := by
    rw [←hpart,crown_disjoint_blocks_v22 Targets block hdis]
    apply Finset.sum_le_sum
    intro T hT
    by_cases hTD : T.card≤D.card
    · have hb := rank_intersection_fibre_v26 (R:=block T) (K:={T}) (i:=i) (v:=T.card) hD
        (fun A hA=>by
          have ha:=Finset.mem_filter.mp hA
          exact ⟨(hrow A ha.1).1,(hrow A ha.1).2,Finset.mem_singleton.mpr ha.2⟩) (by simp)
      simpa [hTD] using hb
    · have he : block T=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro A hA
        have h:=Finset.card_le_card (Finset.inter_subset_right : A∩D⊆D)
        rw [(Finset.mem_filter.mp hA).2] at h
        exact hTD h
      simp [he,hTD]
  have hcover : R⊆R0∪R1∪R2∪RT := by
    intro A hA
    have h := hcross A (Finset.mem_filter.mp hA).1
    rcases h with h|h|h
    · by_cases hz : (A∩D).card=0
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hA,hz⟩))))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hA,by omega⟩))))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hA,h⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hA,h⟩))
  have hc := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le R0 R1
  have hu2 := Finset.card_union_le (R0∪R1) R2
  have hu3 := Finset.card_union_le (R0∪R1∪R2) RT
  simp only [Finset.card_singleton,one_mul] at h0
  rw [Finset.card_powersetCard,Nat.choose_one_right] at h1
  unfold rankCountManyV27
  change R.card≤_
  omega

def positiveRankCountManyV27 (W M t i : ℕ) (Targets : Family α) : ℕ :=
  if i=0 then 0 else rankCountManyV27 W M t i Targets

def rankCutManyV27 (W M t p c l : ℕ) (Targets : Family α) : ℕ :=
  l*c+∑ i∈Finset.range (p+1),(i-l)*positiveRankCountManyV27 W M t i Targets

def rankCapManyV27 (W M t p c : ℕ) (Targets : Family α) : ℕ :=
  (List.range (p+1)).foldr (fun l v=>min (rankCutManyV27 W M t p c l Targets) v) (p*c)

def rankFeasibleManyV27 (W M t p c : ℕ) (Targets : Family α) : Prop :=
  c≤∑ i∈Finset.range (p+1),positiveRankCountManyV27 W M t i Targets ∧
  0<positiveRankCountManyV27 W M t p Targets

theorem rank_capacity_many_v27 {X D : Finset α} {P J Targets : Family α} {M p : ℕ}
    (hD : D⊆X) (hP : ∀ A∈P,A⊆X)
    (hJ : CrownPairsV22 X J) (hM : J.card≤M)
    (hcross : ∀ A∈P,manyAllowedV27 J Targets (A∩D))
    (hp : ∀ A∈P,A.card≤p) (hpositive : ∀ A∈P,1≤A.card)
    (hmax : ∃ A∈P,A.card=p) :
    rankFeasibleManyV27 X.card M D.card p P.card Targets ∧
    crownRankSum P≤rankCapManyV27 X.card M D.card p P.card Targets := by
  classical
  have hN : ∀ i,(rankRowsV26 P i).card≤positiveRankCountManyV27 X.card M D.card i Targets := by
    intro i
    by_cases hi : i=0
    · subst i
      have he : rankRowsV26 P 0=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro A hA
        have ha := Finset.mem_filter.mp hA
        have h := hpositive A ha.1
        omega
      simp [he,positiveRankCountManyV27]
    · simpa [positiveRankCountManyV27,hi] using
        rank_count_many_v27 (i:=i) hD hP hJ hM hcross
  have hcard : P.card≤∑ i∈Finset.range (p+1),positiveRankCountManyV27 X.card M D.card i Targets := by
    have h := rank_partition_weight_v26 P p (fun _=>1) hp
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,one_mul] at h
    rw [h]
    exact Finset.sum_le_sum (fun i _=>hN i)
  have hpos : 0<positiveRankCountManyV27 X.card M D.card p Targets := by
    obtain ⟨A,hA,he⟩ := hmax
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨A,Finset.mem_filter.mpr ⟨hA,he⟩⟩) (hN p)
  have hbase : crownRankSum P≤p*P.card := by
    unfold crownRankSum
    calc
      _ ≤ ∑ _A∈P,p := Finset.sum_le_sum hp
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨⟨hcard,hpos⟩,rank_fold_min_v26 _ _ _ _ hbase ?_⟩
  intro l hl
  unfold rankCutManyV27 crownRankSum
  have hw := rank_partition_weight_v26 P p (fun i=>i-l) hp
  have hstep : (∑ A∈P,A.card)≤∑ A∈P,(l+(A.card-l)) :=
    Finset.sum_le_sum (fun A _=>by omega)
  rw [Finset.sum_add_distrib,hw] at hstep
  have hmul : (∑ i∈Finset.range (p+1),(i-l)*(rankRowsV26 P i).card)≤
      ∑ i∈Finset.range (p+1),(i-l)*positiveRankCountManyV27 X.card M D.card i Targets :=
    Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (hN i))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hstep
  rw [Nat.mul_comm P.card l] at hstep
  omega

#print axioms rank_capacity_many_v27
end Frankl78
