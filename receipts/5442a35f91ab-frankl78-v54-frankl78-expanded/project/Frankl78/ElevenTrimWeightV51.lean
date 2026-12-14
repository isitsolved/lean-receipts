import Frankl78.ElevenTrimCutV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

noncomputable def elevenHeavyV51 (F : Family α) : Family α :=
  (elevenTrimResidualV51 F).filter (fun A=>6<A.card)

theorem eleven_trim_charge_cap_v51 (R : Root F) (hn : (activeGround F).card=11)
    {C : Family α} (hs : C⊆crownTriplesV22 F) :
    (∑ A∈elevenTrimResidualV51 F, ∑ T∈C,elevenTrimChargeV51 F T A) ≤
      (elevenHeavyV51 F).card*(C.card+6) + C.card*(4*(elevenNineRowsV51 F).card) := by
  let L := (elevenTrimResidualV51 F).filter (fun A=>¬6<A.card)
  have hl : (∑ A∈L, ∑ T∈C,elevenTrimChargeV51 F T A) ≤ C.card*(4*(elevenNineRowsV51 F).card) := by
    rw [Finset.sum_comm]
    have he : ∀ T∈C, (∑ A∈L,elevenTrimChargeV51 F T A) ≤ 4*(elevenNineRowsV51 F).card :=
      fun _ h => elevenTrim_light_v51 (Finset.mem_filter.mp (hs h)).2
    have h := Finset.sum_le_sum he
    rwa [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hc : ∀ A∈elevenHeavyV51 F, (∑ T∈C,elevenTrimChargeV51 F T A) ≤ C.card+6 := by
    intro A hA
    obtain ⟨ha,h5⟩ := Finset.mem_filter.mp hA
    have hf := (Finset.mem_sdiff.mp ha).1
    have h2 := (disjoint_triple_count_v50 R hs A hf (by omega)).1
    have hi : (∑ T∈C,elevenTrimChargeV51 F T A) ≤ ∑ T∈C, (1+3*(if Disjoint A T then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      unfold elevenTrimChargeV51
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hi
    omega
  have hh := Finset.sum_le_sum hc
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  rw [← Finset.sum_filter_add_sum_filter_not (elevenTrimResidualV51 F)
    (fun A=>6<A.card) (fun A=>∑ T∈C,elevenTrimChargeV51 F T A)]
  exact Nat.add_le_add hh hl

theorem eleven_trim_heavy_v51 :
    let G := (F.erase ∅) \ elevenTrimCrownV51 F
    2*(elevenHeavyV51 F).card+(G.filter (fun A=>5≤A.card)).card ≤
      (∑ A∈G,(A.card-4)) := by
  let G := (F.erase ∅) \ elevenTrimCrownV51 F
  have hsub : elevenHeavyV51 F ⊆ G.filter (fun A=>6<A.card) := by
    intro A ha
    obtain ⟨hf,h6⟩ := Finset.mem_filter.mp ha
    obtain ⟨hm,hb⟩ := Finset.mem_sdiff.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨by intro h;rw [h,Finset.card_empty] at h6;omega,hm⟩,hb⟩,h6⟩
  have he : (∑ A∈G, (2*(if 6<A.card then 1 else 0)+(if 5≤A.card then 1 else 0))) ≤
      ∑ A∈G,(A.card-4) := by
    apply Finset.sum_le_sum
    intro A _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_boole,
      Nat.cast_id,Nat.cast_id] at he
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)) _).trans he

theorem eleven_trim_weight_v51 (R : Root F) (hn : (activeGround F).card=11) (hk : R.k=36)
    {C : Family α} (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    let G := (F.erase ∅) \ elevenTrimCrownV51 F
    let t := (elevenShortRowsV51 F).card
    let r := (elevenNineRowsV51 F).card
    25*C.card+5*(2*i+1)*3*C.card ≤ 55*(i*(i+1))+
      10*t*C.card+8*r*C.card+(C.card+6)*((∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card) := by
  let B := elevenTrimCrownV51 F
  let t := (elevenShortRowsV51 F).card
  let r := (elevenNineRowsV51 F).card
  let H := (elevenHeavyV51 F).card
  let G := (F.erase ∅) \ B
  let D := (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card
  let Q := ∑ A∈elevenTrimResidualV51 F, ∑ T∈C,elevenTrimChargeV51 F T A
  have hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B :=
    fun _ ha _ hd hsub=>elevenTrim_upward_v51 R hn ha hd hsub
  have hcut : ∀ A∈B, 7≤A.card :=
    fun _ ha=>Nat.le_trans (by decide : 7≤9) (Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F,freq (F \ B) x ≤ 25+t := by
    intro x hx
    have := elevenTrim_freq_v51 R hn hx
    change freq (elevenTrimResidualV51 F) x ≤ 25+(elevenShortRowsV51 F).card
    omega
  have h := weighted_sum_v51 R hcut hup hs hf i
  have he : (F \ B).card = 61+t := by
    have hc := actual_residual_card_v25 R
    have hsize := elevenTrim_size_v51 R
    have hF := R.size
    change (elevenTrimResidualV51 F).card=61+(elevenShortRowsV51 F).card
    omega
  have hq : Q ≤ H*(C.card+6) + C.card*(4*r) := eleven_trim_charge_cap_v51 R hn hs
  have hh : 2*H≤D := by
    have hv := eleven_trim_heavy_v51 (F:=F)
    dsimp only [H,D,G,B] at *
    omega
  have hhit := Nat.mul_le_mul_left (C.card+6) hh
  rw [Nat.mul_comm _ (2*H),Nat.mul_assoc 2] at hhit
  rw [Nat.mul_comm C.card, Nat.mul_assoc 4] at hq
  rw [hn,he] at h
  change 8*(61+t)*C.card+5*(2*i+1)*3*C.card ≤ (18*(25+t)+13)*C.card+
    55*(i*(i+1))+2*Q at h
  rw [Nat.mul_add 8,Nat.add_mul (8*61),Nat.mul_add 18,Nat.add_mul (18*25+_),
      Nat.add_mul (18*25),Nat.mul_assoc 8 t,Nat.mul_assoc 18 t] at h
  change 25*C.card+5*(2*i+1)*3*C.card ≤ 55*(i*(i+1))+10*t*C.card+8*r*C.card+(C.card+6)*D
  rw [Nat.mul_assoc 10,Nat.mul_assoc 8]
  omega

#print axioms eleven_trim_weight_v51
end Frankl78
