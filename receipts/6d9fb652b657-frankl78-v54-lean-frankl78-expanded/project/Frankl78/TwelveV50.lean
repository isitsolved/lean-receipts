import Frankl78.OrdinaryTightV50
import Frankl78.QuadChargeV50
import Frankl78.QuadHighV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem quad_charge_row_v50 (R : Root F) (hs : R.k ≤ R.h+4)
    (hn : (activeGround F).card=12) (hk : R.k≤30)
    {T : Finset α} (hT : T∈F) (ht : T.card=4) :
    28 ≤ ∑ A∈ordinaryResidual F, quadChargeV50 T A := by
  let G := ordinaryResidual F
  have hc := ordinary_residual_count R hs
  have hf := R.size
  have hi := quad_high_disjoint_v50 R (by omega) hT ht
  rw [hn] at hi
  have he : (∑ A∈G,quadChargeV50 T A) =
      3*(G.filter (fun A=>12≤(A∪T).card+1)).card +
      5*(G.filter (fun A=>12≤(A∪T).card+1 ∧ Disjoint A T)).card := by
    have h : (∑ A∈G,quadChargeV50 T A) =
        ∑ A∈G, (3*(if 12≤(A∪T).card+1 then 1 else 0) +
          5*(if 12≤(A∪T).card+1 ∧ Disjoint A T then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro A _
      unfold quadChargeV50
      split_ifs <;> first | omega | tauto
    rw [h,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
       Finset.sum_boole,Nat.cast_id,Nat.cast_id]
  have hh : (∑ x∈T,(freq G x+(activeGround F).card)) ≤ ∑ _x∈T,R.k := by
    apply Finset.sum_le_sum
    intro x hx
    exact (ordinary_residual_freq R hs (crown_member_ground hT hx)).le.trans (root_cap R x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
      nsmul_eq_mul,Nat.cast_id,ht] at hh
  dsimp only [G] at he hh
  dsimp only at hi
  omega

theorem tight_twelve_v50 (k a b N E : ℕ) (hk : k≤30)
    (hs : a+b+N+13=2*k) (he : E+92≤a+4*k) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N)
    (hq : b^2≤47*E+b)
    (hh : 4*(a*(60-k)) ≤ max 11 (a+3)*(E-N))
    (hu : 3*(b*28) ≤ max 60 (3*b+5)*(E-N)) : False := by
  have ha := integer_tangent_v49 a 17
  have hb := integer_tangent_v49 b 38
  have hl := Nat.mul_le_mul_left a (show 30 ≤ 60-k by omega)
  have h0 : a≤18 := by omega
  have h1 : a≤8 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have hE := Nat.mul_le_mul_left (a+3) (show E-N≤46 by omega)
    omega
  rw [max_eq_left (by omega)] at hh
  have h2 : a≤2 := by omega
  have h3 : b≤38 := by omega
  have h4 : 15≤b := by omega
  have h5 : E-N≤23 := by omega
  by_cases hu' : 60≤3*b+5
  · rw [max_eq_right hu'] at hu
    have := Nat.mul_le_mul_left (3*b+5) h5
    omega
  · rw [max_eq_left (by omega)] at hu
    omega

theorem root_twelve_v50 (R : Root F) (hn : (activeGround F).card=12)
    (hs : R.k≤R.h+4) (hk : R.k≤30) : False := by
    have hspan := hs
    clear hs
    let U := activeGround F
    let B := ordinaryCrown U
    let G := (F.erase ∅) \ B
    let C := crownTriplesV22 G
    let L := max 11 (C.card+3)
    have h10 : 10 ≤ U.card := by unfold U; omega
    have hg : ordinaryResidual F ⊆ F := Finset.sdiff_subset
    have hs : C ⊆ crownTriplesV22 F := by
      intro T ht
      obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩

    have hl : C.card+3 ≤ L := le_max_right _ _
    have hp : (U.card-8)*8 ≤ L*(U.card-9) := by
      have h12 : U.card=12 := hn
      unfold L
      rw [h12]
      norm_num
      omega
    let W := G.filter (fun T => T.card=4)
    have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
      intro T hT
      obtain ⟨hm,h4⟩ := Finset.mem_filter.mp hT
      exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h4⟩
    have hu := quad_charge_sum_v50 R hw hg hn
      (fun T ht=>quad_charge_row_v50 R hspan hn hk (hw T ht).1 (hw T ht).2)
    have hh := charge_sum_v50 R hs hg (n:=U.card) rfl h10 hl hp
      (fun _ ht=>charge_row_v50 R hspan (Finset.mem_filter.mp (hs ht)).1 (Finset.mem_filter.mp (hs ht)).2)
    have hdiff : (∑ A∈ordinaryResidual F,(A.card-5)) + (G.filter (fun A=>5≤A.card)).card =
        ∑ A∈G,(A.card-4) := by
      have heg : G=(ordinaryResidual F).erase ∅ := by
        ext A; simp [G,B,U,ordinaryResidual,and_assoc,and_comm,and_left_comm]
      have he : (∑ A∈ordinaryResidual F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
        rw [heg]
        by_cases h0 : (∅ : Finset α)∈ordinaryResidual F
        · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
        · rw [Finset.erase_eq_of_not_mem h0]
      rw [he]
      have ht : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
          ∑ A∈G,(A.card-4) := by
        apply Finset.sum_congr rfl
        intro A _
        split <;> omega
      rwa [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at ht
    obtain ⟨hb,h9,hc,hr⟩ := ordinary_cut_large_v49 R h10 hspan
    obtain ⟨hs',he,hle,ht⟩ := cut_triple_v49 R _ hb
    have hz : (∑ A∈B,highFeeV49 A)=0 := by
      apply Finset.sum_eq_zero
      intro A ha
      have := h9 A ha
      unfold highFeeV49
      split <;> omega
    rw [hz,add_zero] at ht
    obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R _ hb h9
    have hI : crownRankSum F ≤ U.card*R.k := by
      rw [crown_incidence_identity (U:=U) (fun _ ht=>crown_member_ground ht)]
      simpa using (Finset.sum_le_sum (s:=U) (fun x _=>root_cap R x))
    rw [show (∑ A∈ordinaryResidual F,(A.card-5)) =
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card by omega] at hh hu

    dsimp only [C,G,B,U,L,W] at hh hI hu
    rw [hn] at hh hc hr hI
    norm_num at hh hr
    exact tight_twelve_v50 R.k _ _ _ _ hk (by omega) (by omega) hle ht hq hh hu

#print axioms root_twelve_v50
end Frankl78
