import Frankl78.CrownBridge

/-! Single-joint rank capacities (§10.2, Lemma 10.5).
All families here are actual Finsets. No numerical search result is a premise
of the combinatorial capacity theorem. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

/-- Binomial coefficient with signed-offset semantics, not truncated subtraction. -/
def rankChooseV26 (u i v : ℕ) : ℕ := if v≤i then Nat.choose u (i-v) else 0

def rankCountV26 (W M s t i : ℕ) : ℕ :=
  rankChooseV26 (W-t) i 0 + t*rankChooseV26 (W-t) i 1 +
  min M (t/2)*rankChooseV26 (W-t) i 2 +
  (if s≤t then rankChooseV26 (W-t) i s else 0)

def rankRowsV26 (P : Family α) (i : ℕ) : Family α := P.filter (fun A=>A.card=i)

def singleAllowedV26 (J : Family α) (T V : Finset α) : Prop :=
  V.card≤1 ∨ V∈J ∨ V=T

/-- Count a rank-i family whose intersection with D belongs to a fixed
family K of rank-v sets. The outside part has rank i-v. -/
theorem rank_intersection_fibre_v26 {X D : Finset α} {R K : Family α} {i v : ℕ}
    (hD : D⊆X) (hR : ∀ A∈R,A⊆X ∧ A.card=i ∧ A∩D∈K)
    (hK : ∀ C∈K,C.card=v) :
    R.card≤K.card*rankChooseV26 (X.card-D.card) i v := by
  classical
  by_cases hvi : v≤i
  · let V := X\D
    let f : Finset α→Finset α×Finset α := fun A=>(A∩D,A\D)
    have hV : V.card=X.card-D.card := by
      have h := Finset.card_sdiff_add_card_eq_card hD
      change V.card+D.card=X.card at h
      omega
    have hmap : ∀ A∈R,f A∈K ×ˢ (V.powersetCard (i-v)) := by
      intro A hA
      obtain ⟨hAX,hAi,hAK⟩ := hR A hA
      have hIv := hK (A∩D) hAK
      have hsub : A\D⊆V := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hAX (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
      have hpart : A\D=A\(A∩D) := by ext x; simp
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : A∩D⊆A)
      rw [←hpart,hAi,hIv] at hcard
      exact Finset.mem_product.mpr ⟨hAK,Finset.mem_powersetCard.mpr ⟨hsub,by change (A\D).card=i-v; omega⟩⟩
    have hinj : Set.InjOn f (↑R : Set (Finset α)) := by
      intro A hA B hB he
      have hi := congrArg Prod.fst he
      have ho := congrArg Prod.snd he
      change A∩D=B∩D at hi
      change A\D=B\D at ho
      ext x
      have h1 := congrArg (fun Z : Finset α=>x∈Z) hi
      have h2 := congrArg (fun Z : Finset α=>x∈Z) ho
      simp only [Finset.mem_inter,Finset.mem_sdiff] at h1 h2
      tauto
    have h := Finset.card_le_card_of_injOn f hmap hinj
    simpa [Finset.card_product,Finset.card_powersetCard,hV,rankChooseV26,hvi] using h
  · have he : R=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro A hA
      obtain ⟨_,hAi,hAK⟩ := hR A hA
      have hIv := hK (A∩D) hAK
      have hh := Finset.card_le_card (Finset.inter_subset_left : A∩D⊆A)
      omega
    simp [he,rankChooseV26,hvi]

/-- The actual count of rank-i rows is bounded by the four intersection
categories. Overlap of categories (e.g. a rank-2 target) only enlarges the bound. -/
theorem rank_count_bound_v26 {X D T : Finset α} {P J : Family α} {M i : ℕ}
    (hD : D⊆X) (hP : ∀ A∈P,A⊆X)
    (hJ : CrownPairsV22 X J) (hM : J.card≤M)
    (hcross : ∀ A∈P,singleAllowedV26 J T (A∩D)) :
    (rankRowsV26 P i).card≤rankCountV26 X.card M T.card D.card i := by
  classical
  let R := rankRowsV26 P i
  let R0 := R.filter (fun A=>(A∩D).card=0)
  let R1 := R.filter (fun A=>(A∩D).card=1)
  let R2 := R.filter (fun A=>A∩D∈J)
  let RT := R.filter (fun A=>A∩D=T)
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
  have ht := rank_intersection_fibre_v26 (R:=RT) (K:={T}) (i:=i) (v:=T.card) hD
    (fun A hA=>by
      have ha := Finset.mem_filter.mp hA
      exact ⟨(hrow A ha.1).1,(hrow A ha.1).2,Finset.mem_singleton.mpr ha.2⟩)
    (by simp)
  have hK := crown_matching_inside_v22 (D:=D) hJ hM
  change K.card≤min M (D.card/2) at hK
  have h2' := le_trans h2 (Nat.mul_le_mul_right _ hK)
  have ht' : RT.card≤(if T.card≤D.card then rankChooseV26 (X.card-D.card) i T.card else 0) := by
    by_cases hTD : T.card≤D.card
    · simpa [hTD] using ht
    · have he : RT=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro A hA
        have h := Finset.card_le_card (Finset.inter_subset_right : A∩D⊆D)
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
  unfold rankCountV26
  change R.card≤_
  omega

def positiveRankCountV26 (W M s t i : ℕ) : ℕ :=
  if i=0 then 0 else rankCountV26 W M s t i

/-- Computable capacity: if no cutoff is imposed, p*c is an upper bound.
For a cutoff l, each selected row contributes at most l plus its excess. -/
def rankCutV26 (W M s t p c l : ℕ) : ℕ :=
  l*c+∑ i∈Finset.range (p+1),(i-l)*positiveRankCountV26 W M s t i

def rankCapV26 (W M s t p c : ℕ) : ℕ :=
  (List.range (p+1)).foldr (fun l v=>min (rankCutV26 W M s t p c l) v) (p*c)

def rankFeasibleV26 (W M s t p c : ℕ) : Prop :=
  c≤∑ i∈Finset.range (p+1),positiveRankCountV26 W M s t i ∧ 0<positiveRankCountV26 W M s t p

instance (W M s t p c : ℕ) : Decidable (rankFeasibleV26 W M s t p c) := by
  unfold rankFeasibleV26; infer_instance

/-- Exact weighted rank partition, including rank zero (which cannot
occur for physical exclusive stars). -/
theorem rank_partition_weight_v26 (P : Family α) (p : ℕ) (f : ℕ→ℕ)
    (hp : ∀ A∈P,A.card≤p) :
    (∑ A∈P,f A.card)=∑ i∈Finset.range (p+1),f i*(rankRowsV26 P i).card := by
  classical
  calc
    _ = ∑ A∈P,∑ i∈Finset.range (p+1),(if A.card=i then f i else 0) := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.sum_eq_single A.card]
      · simp
      · intro i hi hn
        simp [Ne.symm hn]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr (by have hh:=hp A hA; omega)))
    _ = ∑ i∈Finset.range (p+1),∑ A∈P,(if A.card=i then f i else 0) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter]
      simp [rankRowsV26,Nat.mul_comm]

theorem rank_fold_min_v26 (L : List ℕ) (f : ℕ→ℕ) (b S : ℕ)
    (hb : S≤b) (hf : ∀ x∈L,S≤f x) : S≤L.foldr (fun x a=>min (f x) a) b := by
  induction L with
  | nil => exact hb
  | cons x xs ih =>
    exact le_min (hf x (by simp)) (ih (fun y hy=>hf y (by simp [hy])))

/-- Rank capacity and feasibility from an actual family, not from a log. -/
theorem rank_capacity_v26 {X D T : Finset α} {P J : Family α} {M p : ℕ}
    (hD : D⊆X) (hP : ∀ A∈P,A⊆X)
    (hJ : CrownPairsV22 X J) (hM : J.card≤M)
    (hcross : ∀ A∈P,singleAllowedV26 J T (A∩D))
    (hp : ∀ A∈P,A.card≤p) (hpositive : ∀ A∈P,1≤A.card)
    (hmax : ∃ A∈P,A.card=p) :
    rankFeasibleV26 X.card M T.card D.card p P.card ∧
    crownRankSum P≤rankCapV26 X.card M T.card D.card p P.card := by
  classical
  have hN : ∀ i,(rankRowsV26 P i).card≤positiveRankCountV26 X.card M T.card D.card i := by
    intro i
    by_cases hi : i=0
    · subst i
      have he : rankRowsV26 P 0=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro A hA
        have ha := Finset.mem_filter.mp hA
        have h := hpositive A ha.1
        omega
      simp [he,positiveRankCountV26]
    · simpa [positiveRankCountV26,hi] using
        rank_count_bound_v26 (i:=i) hD hP hJ hM hcross
  have hcard : P.card≤∑ i∈Finset.range (p+1),positiveRankCountV26 X.card M T.card D.card i := by
    have h := rank_partition_weight_v26 P p (fun _=>1) hp
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,one_mul] at h
    rw [h]
    exact Finset.sum_le_sum (fun i _=>hN i)
  have hpos : 0<positiveRankCountV26 X.card M T.card D.card p := by
    obtain ⟨A,hA,he⟩ := hmax
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨A,Finset.mem_filter.mpr ⟨hA,he⟩⟩) (hN p)
  have hbase : crownRankSum P≤p*P.card := by
    unfold crownRankSum
    calc
      _ ≤ ∑ _A∈P,p := Finset.sum_le_sum hp
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨⟨hcard,hpos⟩,rank_fold_min_v26 _ _ _ _ hbase ?_⟩
  intro l hl
  unfold rankCutV26 crownRankSum
  have hw := rank_partition_weight_v26 P p (fun i=>i-l) hp
  have hstep : (∑ A∈P,A.card)≤∑ A∈P,(l+(A.card-l)) :=
    Finset.sum_le_sum (fun A _=>by omega)
  rw [Finset.sum_add_distrib,hw] at hstep
  have hmul : (∑ i∈Finset.range (p+1),(i-l)*(rankRowsV26 P i).card)≤
      ∑ i∈Finset.range (p+1),(i-l)*positiveRankCountV26 X.card M T.card D.card i :=
    Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (hN i))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hstep
  rw [Nat.mul_comm P.card l] at hstep
  omega

#print axioms rank_count_bound_v26
#print axioms rank_capacity_v26
end Frankl78
