import Frankl78.TrimTangentV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000

theorem elevenTrim_loss_v53 (R : Root F) (hn : (activeGround F).card=11)
    (hh : R.h+9≤R.k) (hj : R.j=1)
    (hsucc : ∀ p, Active F p → 5*(impSuccV23 F p).card+freq F p≤R.k) :
    5*121+4+crownRankSum F ≤ 11*R.k+5*crownRankSum (actualCrownV23 F) ∧
      crownRankSum (actualCrownV23 F)+1≤121 := by
  let U := activeGround F
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=1 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hlocal : ∀ p∈U, 5*(impSuccV23 F p).card + freq F p +
      (if R.z=p then 4 else 0) ≤ R.k := by
    intro p hp
    have ha := mem_activeGround.mp hp
    have h1 := hsucc p ha
    by_cases h : R.z=p
    · subst p
      have hh' : R.h=freq F R.z := upper_card F R.z
      rw [if_pos rfl]; omega
    rw [if_neg h]
    omega
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  change _ = ∑ _x∈U,U.card at hd
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←pow_two] at hd
  have h := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←hf,
      Finset.sum_ite_eq,if_pos hz,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hl := Finset.single_le_sum (f:=fun p=>(impSuccV23 F p).card)
    (fun _ _=>Nat.zero_le _) hz
  change (impSuccV23 F R.z).card ≤ ∑ p∈U,(impSuccV23 F p).card at hl
  rw [show U.card=11 from hn] at h
  rw [show U.card=11 from hn] at hd
  omega

theorem eleven_trim_weight_v53 (R : Root F) (hn : (activeGround F).card=11) (hk : R.k=37 ∨ R.k=38)
    {C : Family α} (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    let G := (F.erase ∅) \ elevenTrimCrownV51 F
    let t := (elevenShortRowsV51 F).card
    let r := (elevenNineRowsV51 F).card
    21*C.card+5*(2*i+1)*3*C.card ≤ 55*(i*(i+1))+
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
  have hf : ∀ x∈activeGround F,freq (F \ B) x ≤ R.k-11+t := by
    intro x hx
    have := elevenTrim_freq_v51 R hn hx
    change freq (elevenTrimResidualV51 F) x ≤ R.k-11+(elevenShortRowsV51 F).card
    omega
  have h := weighted_sum_v51 R hcut hup hs hf i
  have he : (F \ B).card = 2*R.k-11+t := by
    have hc := actual_residual_card_v25 R
    have hsize := elevenTrim_size_v51 R
    have hF := R.size
    change (elevenTrimResidualV51 F).card=2*R.k-11+(elevenShortRowsV51 F).card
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
  change 8*(2*R.k-11+t)*C.card+5*(2*i+1)*3*C.card ≤ (18*(R.k-11+t)+13)*C.card+
    55*(i*(i+1))+2*Q at h
  change 21*C.card+5*(2*i+1)*3*C.card ≤ 55*(i*(i+1))+10*t*C.card+8*r*C.card+(C.card+6)*D
  rcases hk with hk|hk <;> rw [hk] at h <;> norm_num at h <;> nlinarith only [h,hq,hhit]

#print axioms eleven_trim_weight_v53
#print axioms elevenTrim_loss_v53
end Frankl78
