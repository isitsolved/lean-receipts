import Frankl78.SixtyTwoV50

/-! Eleven active points with 63 members. The actual crown may include
nine-element rows. Its loss of rank is absorbed by the frequency loss
in the matching bound. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem actual_eleven_arith_v50 (a b N E : ℕ)
    (hs : a+b+N=50) (he : E≤a+20) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N)
    (hq : b^2≤47*E+b) (hq' : b^2+50*N≤70*E+b)
    (hc : 48*a≤max 16 (a+6)*(E-N)) : False := by
  by_cases h : a≤10
  · rw [max_eq_left (by omega)] at hc
    have hl : a+30≤b := by omega
    have h1 := integer_tangent_v49 b 34
    have h2 := integer_tangent_v49 b 33
    omega
  rw [max_eq_right (by omega)] at hc
  have h3 := integer_tangent_v49 a 11
  have h4 : E-N≤27 := by omega
  have := hc.trans (Nat.mul_le_mul_left _ h4)
  omega

theorem actual_eleven_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=31) (hspan : R.k ≤ R.h+8)
    (hc : let G := (F.erase ∅) \ actualCrownV23 F
          let a := (crownTriplesV22 G).card
          48*a ≤ max 16 (a+6) * (∑ A∈G, (A.card-5))) : False := by
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with he|hm
    · rw [he,hn]; omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    have hm := (root_missing_rank_v23 R hspan v).2
    have hd := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    unfold absenceV23
    omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : B.card = 12 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R B hb h9
  have hi : crownRankSum F ≤ (activeGround F).card * R.k := by
    rw [crown_incidence_identity (U:=activeGround F) (fun _ ht=>crown_member_ground ht)]
    simpa using (Finset.sum_le_sum (s:=activeGround F) (fun x _=>root_cap R x))
  have hm := matching_loss_v50 R hspan
  rw [hn,hk] at hi hm
  change 5*11^2 + crownRankSum F ≤ 11*31+5*crownRankSum B at hm
  have hd : (∑ A∈G,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
        ∑ A∈G,(A.card-4) := by
      apply Finset.sum_congr rfl
      intro A _
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
    omega
  change 48*(crownTriplesV22 G).card ≤
    max 16 ((crownTriplesV22 G).card+6)*(∑ A∈G,(A.card-5)) at hc
  rw [hd] at hc
  exact actual_eleven_arith_v50 _ _ _ _ (by omega) (by omega) hle ht hq hq' hc

#print axioms actual_eleven_v50
end Frankl78
