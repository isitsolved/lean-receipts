import Frankl78.TenLossV53
import Frankl78.CrownBudget
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1500000
theorem thirteen_lost_v53 (R : Root F) (hn : (activeGround F).card=13) (hk : R.k=38) (hj : R.j=2)
    (hp : ∀ p, Active F p → (impSuccV23 F p).card≤2) :
    let B:=actualCrownV23 F
    let D:=169-crownRankSum B
    let S:=(crownSourcesV25 F).card
    2≤D ∧ D≤2*S ∧ 4*S+D+3*max 1 (D-S)+crownRankSum F≤494 ∧ crownRankSum B≤169 := by
  classical
  intro B D S
  let U:=activeGround F
  let c:=fun x=>(impSuccV23 F x).card
  let e:=fun x=>if (impSuccV23 F x).Nonempty then 1 else 0
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : c R.z=2 := by unfold c;rw [source_common_eq_v23 R.zActive];exact hj
  have hr : crownRankSum B=∑ x∈U,freq B x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x := crown_incidence_identity (fun _ hx=>crown_member_ground hx)
  have hu : U.card=13:=hn
  have hs := Finset.sum_congr (s₁:=U) rfl (fun _ hx=>root_crown_freq_v23 R hx)
  change (∑ p∈U,(freq B p+c p))=∑ _x∈U,U.card at hs
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hu] at hs
  have he : (∑ p∈U,e p)=S := by unfold e;rw [Finset.sum_boole,Nat.cast_id];rfl
  have hl : ∀ p∈U, c p≤2*e p ∧ e p+(if R.z=p then 1 else 0)≤c p ∧
      4*c p+e p+freq F p≤38 := by
    intro p hx
    have ha:=mem_activeGround.mp hx
    have hb:=hp p ha
    have h0:=root_cap R p
    by_cases hn0 : (impSuccV23 F p).Nonempty
    · have h1 : e p=1:=if_pos hn0
      have h2 : 1≤c p := Finset.card_pos.mpr hn0
      obtain ⟨v,hv⟩:=hn0
      have hgap:=root_imp_gap_v23 R ha (mem_impSucc_v23.mp hv).2
      have hv1:=root_cap R v
      change c p≤2 at hb
      have h3 : R.k≤freq F p+8 → c p≤1 := fun hh=>root_local_succ_v51 R ha hh
      split <;> (try subst p) <;> omega
    have h1 : e p=0:=if_neg hn0
    have h2 : c p=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn0)
    split <;> (try subst p) <;> omega
  have h1:=Finset.sum_le_sum (s:=U) (fun p hx=>(hl p hx).1)
  have h2:=Finset.sum_le_sum (s:=U) (fun p hx=>(hl p hx).2.1)
  have h3:=Finset.sum_le_sum (s:=U) (fun p hx=>(hl p hx).2.2)
  rw [←Finset.mul_sum,he] at h1
  rw [Finset.sum_add_distrib,he] at h2
  simp [hz] at h2
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,he,←hf,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hu] at h3
  have h4:=Finset.single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) hz
  unfold D
  omega
#print axioms thirteen_lost_v53
end Frankl78
