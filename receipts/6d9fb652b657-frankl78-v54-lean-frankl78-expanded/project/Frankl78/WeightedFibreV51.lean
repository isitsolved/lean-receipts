import Frankl78.TenJoinWeightV51
import Frankl78.TripleIncidenceV51

/-! For a fixed triple T, every intersection with another triple
increases the lower bound on the charge left by the trimmed crown. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

def cutChargeV51 (B : Family α) (T A : Finset α) : ℕ :=
  if A∪T∈B then (if Disjoint A T then 4 else 1) else 0

private theorem weighted_exterior_union_v51 (A D : Finset α) : A \ D ∪ D = A ∪ D := by
  ext x
  simp

private theorem weighted_low_fibre_v51 (R : Root F) {B : Family α}
    (_hcut : ∀ A∈B,7≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B) {T : Finset α} (hT : T∈F)
    (ht : T.card=3) (O : Finset α) (hO : O ∈ ((F \ B)).image (fun A=>A\T))
    (ho : O∪T ∉ B) :
    let J := ((F \ B)).filter (fun A=>A\T=O)
    (∑ A∈J,(8 + (if A.card=3 then 5*(A∩T).card else 0))) ≤
      ∑ A∈J,(6*(A∩T).card + (if T=A then 13 else 0)) := by
  let J := ((F \ B)).filter (fun A=>A\T=O)
  let tr := fun A : Finset α => A∩T
  let K := J.image tr
  have hi : Set.InjOn tr (↑J : Set (Finset α)) := by
    intro A ha B hb he
    have h : A \ T = B \ T :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    calc
      A = (A \ T) ∪ tr A := (Finset.sdiff_union_inter _ _).symm
      _ = (B \ T) ∪ tr B := by rw [h,he]
      _ = B := Finset.sdiff_union_inter _ _
  have hJ : ∀ A∈F, A\T=O → A∈J := by
    intro A ha he
    have ho' := ho
    rw [←he,weighted_exterior_union_v51] at ho'
    have hc : A∉B := fun h => ho'
      (hup A h (A∪T) (R.minimal.1.1 A ha T hT) Finset.subset_union_left)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hc⟩,he⟩
  have hu : UC K := by
    intro X hx Y hy
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hfb,hob⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_image.mpr ⟨A ∪ B,hJ _ (R.minimal.1.1 A (Finset.mem_sdiff.mp hfa).1 B
      (Finset.mem_sdiff.mp hfb).1) ?_,Finset.union_inter_distrib_right _ _ _⟩
    rw [Finset.union_sdiff_distrib,hoa,hob,Finset.union_idempotent]
  have hs : ∀ X ∈ K, X ⊆ T := by
    intro X hx
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.inter_subset_right
  have top : T ∈ K := by
    obtain ⟨A,hf,he⟩ := Finset.mem_image.mp hO
    refine Finset.mem_image.mpr ⟨A∪T,hJ _ (R.minimal.1.1 A (Finset.mem_sdiff.mp hf).1 T hT) ?_,?_⟩
    · simp [Finset.union_sdiff_distrib,he]
    · exact Finset.inter_eq_right.mpr Finset.subset_union_right

  have hrank : ∀ A∈J,O.card+(tr A).card=A.card := by
    intro A ha
    have h := Finset.card_sdiff_add_card_inter A T
    rw [(Finset.mem_filter.mp ha).2] at h
    exact h
  have hmin : ∀ X∈K,O.card+X.card=0 ∨ 3≤O.card+X.card := by
    intro X hx
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    rw [hrank A ha]
    by_cases he : A=∅
    · simp [he]
    exact Or.inr (root_nonempty_rank_three R (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1 he)
  have hp : O.card=1 → (K.filter (fun X=>X.card=2)).card ≤ 1 := by
    intro h1
    let D := O∪T
    let C := (crownTriplesV22 F).filter (fun A=>A⊆D)
    have hd : Disjoint O T := by
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hO
      exact Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
    have hD : D.card=4 := by unfold D;rw [Finset.card_union_of_disjoint hd,h1,ht]
    have hc : C.card≤2 := no_three_in_four_v49 R hD
    have htc : T∈C := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hT,ht⟩,Finset.subset_union_right⟩
    have hsub : K.filter (fun X=>X.card=2) ⊆ (C.erase T).image tr := by
      intro X hx
      obtain ⟨hx,h2⟩ := Finset.mem_filter.mp hx
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨A,Finset.mem_erase.mpr ⟨?_,?_⟩,rfl⟩
      · intro he
        simp [he,tr,ht] at h2
      have h3 := hrank A ha
      have hf := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hf,by omega⟩,?_⟩
      have he : A∪T=D := by
        unfold D
        rw [←(Finset.mem_filter.mp ha).2,weighted_exterior_union_v51]
      rw [←he]
      exact Finset.subset_union_left
    have := Finset.card_erase_add_one htc
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by omega)
  have h := join_weight_v51 ht hu hs top O.card hmin hp
  unfold crownRankSum K at h
  rw [Finset.sum_image hi,Finset.sum_image hi] at h
  change (∑ A∈J,(8 + (if A.card=3 then 5*(tr A).card else 0))) ≤
      ∑ A∈J,(6*(tr A).card + (if T=A then 13 else 0))
  rw [Finset.sum_add_distrib (f:=fun A=>6*(tr A).card),←Finset.mul_sum,Finset.sum_ite_eq]
  have he : T∈J ↔ O.card=0 := by
    constructor
    · intro hm
      have hh := (Finset.mem_filter.mp hm).2
      rw [←hh,Finset.sdiff_self,Finset.card_empty]
    intro hz
    exact hJ T hT (by rw [Finset.sdiff_self,Finset.card_eq_zero.mp hz])
  simp only [he]
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl (fun A ha=>by rw [hrank A ha])

theorem weighted_fibre_v51 (R : Root F) {B : Family α}
    (hcut : ∀ A∈B,7≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    let G := (F \ B)
    8*G.card + 5*(∑ A∈G, (if A.card=3 then (A∩T).card else 0)) ≤
      6*(∑ x∈T,freq G x) + 13 + 2*(∑ A∈G,cutChargeV51 B T A) := by
  classical
  let G := (F \ B)
  let proj := fun A : Finset α => A\T

  let I := G.image proj
  have hproj : ∀ A ∈ G, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O∈I, (∑ A ∈ G.filter (fun A=>proj A=O),
      (8+(if A.card=3 then 5*(A∩T).card else 0))) ≤ ∑ A∈G.filter (fun A=>proj A=O),
        (6*(A∩T).card+(if T=A then 13 else 0)+2*cutChargeV51 B T A) := by
    intro O hO
    have hsame : ∀ A ∈ G.filter (fun A => proj A = O), A∪T=O∪T := by
      intro A hA
      have he : A\T=O := (Finset.mem_filter.mp hA).2
      rw [←he,weighted_exterior_union_v51]
    by_cases h : O∪T ∈ B
    · apply Finset.sum_le_sum
      intro A hA
      have hh : A∪T ∈ B := by rw [hsame A hA]; exact h
      have h8 := hcut _ hh
      have hu := Finset.card_union_le A T
      rw [if_neg (show A.card≠3 by omega)]
      unfold cutChargeV51
      rw [if_pos hh]
      by_cases hd : Disjoint A T
      · rw [if_pos hd]; omega
      · have hpos : 0 < (A∩T).card := by
          by_contra! h0
          exact hd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)))
        rw [if_neg hd]
        omega
    · have hl := weighted_low_fibre_v51 R hcut hup hT ht O hO h
      exact hl.trans (Finset.sum_le_sum (fun A _ => by omega))
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj] at hall
  have he : (∑ A∈G,(A∩T).card) = ∑ x∈T, freq G x := by
    calc
      _ = ∑ A ∈ G, ∑ x ∈ T, (if x ∈ A then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro A _
        have h : T.filter (fun x => x ∈ A) = A∩T := by ext; simp [and_comm]
        rw [Finset.sum_boole,Nat.cast_id,h]
      _ = ∑ x ∈ T, freq G x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_boole,Nat.cast_id]
        rfl
  have htG : T∈G := by
    refine Finset.mem_sdiff.mpr ⟨hT,?_⟩
    intro h
    have := hcut T h
    omega
  have hrewrite : (∑ A∈G,(if A.card=3 then 5*(A∩T).card else 0)) =
      5*(∑ A∈G, (if A.card=3 then (A∩T).card else 0)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun A _ => by split <;> omega)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,if_pos htG,he,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hrewrite] at hall
  rw [Nat.mul_comm] at hall
  exact hall

/-- Sum the per-triple inequality over any family of triples C.
The integer i determines the tangent lower bound for squared degrees. -/
theorem weighted_sum_v51 (R : Root F) {B C : Family α}
    (hcut : ∀ A∈B,7≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    (hs : C⊆crownTriplesV22 F) {M : ℕ}
    (hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ M) (i : ℕ) :
    8*(F \ B).card*C.card + 5*(2*i+1)*3*C.card ≤
      (18*M+13)*C.card + 5*(activeGround F).card*(i*(i+1)) +
      2*(∑ A∈F \ B,∑ T∈C,cutChargeV51 B T A) := by
  let G := F \ B
  have hCG : C ⊆ G := by
    intro T hT
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp (hs hT)
    exact Finset.mem_sdiff.mpr ⟨hf,fun hb=>by have := hcut T hb; omega⟩
  have hrow : ∀ T∈C, 8*G.card+5*(∑ A∈C,(A∩T).card) ≤
      18*M+13+2*(∑ A∈G,cutChargeV51 B T A) := by
    intro T hT
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp (hs hT)
    have hbase := weighted_fibre_v51 R hcut hup hf h3
    change 8*G.card+5*(∑ A∈G, (if A.card=3 then (A∩T).card else 0)) ≤
      6*(∑ x∈T,freq G x)+13+2*(∑ A∈G,cutChargeV51 B T A) at hbase
    have hw : (∑ A∈C,(A∩T).card) ≤ ∑ A∈G, (if A.card=3 then (A∩T).card else 0) := by
      rw [←Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun _ h => Finset.mem_filter.mpr ⟨hCG h,(Finset.mem_filter.mp (hs h)).2⟩
      · exact fun _ _ _=> Nat.zero_le _
    have hcap : (∑ x∈T,freq G x) ≤ ∑ _x∈T,M :=
      Finset.sum_le_sum (fun x hx=>hfreq x (crown_member_ground hf hx))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,h3] at hcap
    omega
  have hh := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun _ : Finset α=>18*M+13),
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
    ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm (s:=C) (t:=G)] at hh
  have hl := triple_joint_lower_general_v51 hs i
  rw [Nat.mul_comm C.card (8*G.card),Nat.mul_comm C.card (18*M+13)] at hh
  rw [Nat.mul_assoc 5 (2*i+1),Nat.mul_assoc 5,Nat.mul_assoc 5 (activeGround F).card]
  dsimp only [G] at hh
  omega

#print axioms weighted_fibre_v51
#print axioms weighted_sum_v51
end Frankl78
