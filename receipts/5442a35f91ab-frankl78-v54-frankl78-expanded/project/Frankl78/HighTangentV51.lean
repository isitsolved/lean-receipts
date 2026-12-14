import Frankl78.HighScalarV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem high_quad_tan_v51 (R : Root F) (hspan : R.k≤R.h+4)
    (hn : (activeGround F).card=13 ∨ (activeGround F).card=14)
    (hk : 34≤R.k) (hk' : R.k≤35) {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (hb : C.card≤56) (i : ℕ) :
    let n := (activeGround F).card
    let a := (crownTriplesV22 (ordinaryResidual F)).card
    (n-9)*((12*n+8*(2*i+1))*C.card) ≤
        (n-9)*((144+5*a)*C.card+2*n*(i*(i+1))) + (highQCoefV51 n C.card)*(∑ A∈ordinaryResidual F,(A.card-5)) := by
  let n := (activeGround F).card
  let B := ordinaryCrown (activeGround F)
  let G := ordinaryResidual F
  let a := (crownTriplesV22 G).card
  let M := highQCoefV51 n C.card
  have hcut : ∀ X∈B,n≤X.card+1 := fun _ hx=>ordinary_member_min_v51 hx
  have hmin : ∀ X∈B,11≤X.card := by
    intro X hx
    have := hcut X hx
    unfold n at this
    omega
  have hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ R.k-n := by
    intro x hx
    exact Nat.le_sub_of_add_le ((ordinary_residual_freq R hspan hx).le.trans (root_cap R x))
  have hw := quad_double_sum_v51 R (fun X hx=>Nat.le_trans (by decide : 9≤11) (hmin X hx))
    (fun _ ha _ hd h=>ordinary_up_v51 ha hd h) hc hfreq i
  let Q := ∑ A∈G,∑ T∈C,quadCutV51 B T A
  have hQ : (n-9)*Q ≤ M*(∑ A∈G,(A.card-5)) := by
    unfold Q
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A ha
    apply high_cost_v51 (v:=quadCutV51) (w:=3) hcut hc (fun _ _=>rfl) A (Finset.mem_sdiff.mp ha).1
    · unfold M n
      rcases hn with hn|hn <;> rw [hn] <;> norm_num [highQCoefV51] <;> omega
    · unfold M n
      rcases hn with hn|hn <;> rw [hn] <;> norm_num [highQCoefV51] <;> omega
  change 8*G.card*C.card + 2*(2*i+1)*4*C.card ≤
    (20*(R.k-n)+5*a+4)*C.card+2*n*(i*(i+1))+Q at hw
  have hg : G.card+n=2*R.k := by
    have := ordinary_residual_count R hspan
    have := R.size
    unfold G n
    omega
  have h1 := congrArg (fun x=>x*C.card) hg
  have h2 := congrArg (fun x=>x*C.card) (show R.k-n+n=R.k by unfold n; omega)
  have h3 := Nat.mul_le_mul_right C.card hk'
  have h4 : (12*n+8*(2*i+1))*C.card ≤ (144+5*a)*C.card+2*n*(i*(i+1))+Q := by
    dsimp only at h1 h2
    nlinarith only [h1,h2,h3,hw]
  have hh := Nat.mul_le_mul_left (n-9) h4
  rw [Nat.mul_add _ _ Q] at hh
  exact hh.trans (Nat.add_le_add_left hQ _)

theorem high_pent_tan_v51 (R : Root F) (hspan : R.k≤R.h+4)
    (hn : (activeGround F).card=13 ∨ (activeGround F).card=14)
    (hk : 34≤R.k) (hk' : R.k≤35) {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=5) (hb : C.card≤56) (i : ℕ) :
    let n := (activeGround F).card
    let a := (pentSmallV51 (ordinaryResidual F)).card
    (n-11)*((16*n+10*(2*i+1))*C.card) ≤
        (n-11)*((248+4*a)*C.card+2*n*(i*(i+1))) + (230)*(∑ A∈ordinaryResidual F,(A.card-6)) := by
  let n := (activeGround F).card
  let B := ordinaryCrown (activeGround F)
  let G := ordinaryResidual F
  let a := (pentSmallV51 G).card
  let M := 230
  have hcut : ∀ X∈B,n≤X.card+1 := fun _ hx=>ordinary_member_min_v51 hx
  have hmin : ∀ X∈B,11≤X.card := by
    intro X hx
    have := hcut X hx
    unfold n at this
    omega
  have hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ R.k-n := by
    intro x hx
    exact Nat.le_sub_of_add_le ((ordinary_residual_freq R hspan hx).le.trans (root_cap R x))
  have hw := pent_double_sum_v51 R hmin
    (fun _ ha _ hd h=>ordinary_up_v51 ha hd h) hc hfreq i
  let Q := ∑ A∈G,∑ T∈C,pentCutV51 B T A
  have hQ : (n-11)*Q ≤ M*(∑ A∈G,(A.card-6)) := by
    unfold Q
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A ha
    apply high_cost_v51 (v:=pentCutV51) (w:=4) hcut hc (fun _ _=>rfl) A (Finset.mem_sdiff.mp ha).1
    · unfold M n
      rcases hn with hn|hn <;> rw [hn] <;> norm_num  <;> omega
    · unfold M n
      rcases hn with hn|hn <;> rw [hn] <;> norm_num  <;> omega
  change 9*G.card*C.card + 2*(2*i+1)*5*C.card ≤
    (25*(R.k-n)+4*a+3)*C.card+2*n*(i*(i+1))+Q at hw
  have hg : G.card+n=2*R.k := by
    have := ordinary_residual_count R hspan
    have := R.size
    unfold G n
    omega
  have h1 := congrArg (fun x=>x*C.card) hg
  have h2 := congrArg (fun x=>x*C.card) (show R.k-n+n=R.k by unfold n; omega)
  have h3 := Nat.mul_le_mul_right C.card hk'
  have h4 : (16*n+10*(2*i+1))*C.card ≤ (248+4*a)*C.card+2*n*(i*(i+1))+Q := by
    dsimp only at h1 h2
    nlinarith only [h1,h2,h3,hw]
  have hh := Nat.mul_le_mul_left (n-11) h4
  rw [Nat.mul_add _ _ Q] at hh
  exact hh.trans (Nat.add_le_add_left hQ _)


#print axioms high_quad_tan_v51
#print axioms high_pent_tan_v51
end Frankl78
