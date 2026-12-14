import Frankl78.TripleChargeV50
import Frankl78.TripleHighV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem charge_row_v50 (R : Root F) (hs : R.k ≤ R.h+4)
    {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    5*(activeGround F).card-R.k ≤ ∑ A∈ordinaryResidual F, chargeV50 (activeGround F).card T A := by
  let G := ordinaryResidual F
  let n := (activeGround F).card
  have hc := ordinary_residual_count R hs
  have hf := R.size
  have hi := triple_high_disjoint_v50 R hT ht
  have he : (∑ A∈G,chargeV50 n T A) =
      (G.filter (fun A=>n≤(A∪T).card+1)).card +
      3*(G.filter (fun A=>n≤(A∪T).card+1 ∧ Disjoint A T)).card := by
    have h : (∑ A∈G,chargeV50 n T A) =
        ∑ A∈G, ((if n≤(A∪T).card+1 then 1 else 0) +
          3*(if n≤(A∪T).card+1 ∧ Disjoint A T then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro A _
      unfold chargeV50
      by_cases he : n≤(A∪T).card+1 <;> by_cases hd : Disjoint A T <;> simp only [he, hd, and_true, and_false, true_and, false_and, if_true, if_false]
    rw [h,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,
       Finset.sum_boole,Nat.cast_id,Nat.cast_id]
  have hh : (∑ x∈T,(freq G x+n)) ≤ ∑ _x∈T,R.k := by
    apply Finset.sum_le_sum
    intro x hx
    exact (ordinary_residual_freq R hs (crown_member_ground hT hx)).le.trans (root_cap R x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
      nsmul_eq_mul,Nat.cast_id,ht] at hh
  dsimp only [n,G] at *
  omega

theorem tight_ten_v50 (k a b N E : ℕ) (hk : k≤37)
    (hs : a+b+N+11=2*k) (he : E+56≤a+2*k) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N)
    (hq : b^2≤47*E+b) (hq' : b^2+50*N≤70*E+b)
    (hh : 2*(a*(50-k)) ≤ max 16 (a+3)*(E-N)) : False := by
  have ha := integer_tangent_v49 a 15
  have hb := integer_tangent_v49 b 54
  have ha' := integer_tangent_v49 a 20
  have hl : 9≤a := by have := integer_tangent_v49 b 36; omega
  have hu : a≤22 := by omega
  interval_cases a <;> norm_num at hh <;> omega

theorem tight_eleven_v50 (k a b N E : ℕ) (hk : k≤33)
    (hs : a+b+N+12=2*k) (he : E+73≤a+3*k) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N)
    (hq : b^2≤47*E+b) (hq' : b^2+50*N≤70*E+b)
    (hh : 3*(a*(55-k)) ≤ max 12 (a+3)*(E-N)) : False := by
  have ha := integer_tangent_v49 a 19
  have hb := integer_tangent_v49 b 43
  have hu : a≤21 := by omega
  by_cases hl : a≤9
  · rw [max_eq_left (by omega)] at hh
    have := Nat.mul_le_mul_left a (show 22 ≤ 55-k by omega)
    omega
  interval_cases a <;> norm_num at hh <;> omega

theorem ordinary_tight_v50 (R : Root F) (hspan : R.k ≤ R.h+4) :
    ((activeGround F).card=10 → 38≤R.k) ∧ ((activeGround F).card=11 → 34≤R.k) := by
  by_cases h : (activeGround F).card=10 ∨ (activeGround F).card=11
  · let U := activeGround F
    let B := ordinaryCrown U
    let G := (F.erase ∅) \ B
    let C := crownTriplesV22 G
    let L := if U.card=10 then max 16 (C.card+3) else max 12 (C.card+3)
    have h10 : 10 ≤ U.card := by unfold U; omega
    have hg : ordinaryResidual F ⊆ F := Finset.sdiff_subset
    have hs : C ⊆ crownTriplesV22 F := by
      intro T ht
      obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩
    have hl : C.card+3 ≤ L := by unfold L; split <;> omega
    have hp : (U.card-8)*8 ≤ L*(U.card-9) := by
      change U.card=10 ∨ U.card=11 at h
      unfold L
      rcases h with h|h <;> rw [h] <;> norm_num <;> omega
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
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card by omega] at hh
    unfold L at hh
    dsimp only [C,G,B,U] at hh hI
    constructor
    · intro hn
      rw [hn] at hh hc hr hI
      norm_num at hh hr
      by_contra! hk
      exact tight_ten_v50 R.k _ _ _ _ (by omega) (by omega) (by omega) hle ht hq hq' hh
    · intro hn
      rw [hn] at hh hc hr hI
      norm_num at hh hr
      by_contra! hk
      exact tight_eleven_v50 R.k _ _ _ _ (by omega) (by omega) (by omega) hle ht hq hq' hh
  · omega
#print axioms ordinary_tight_v50
end Frankl78
