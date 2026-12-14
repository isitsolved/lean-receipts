import Frankl78.TenScalarV51
import Frankl78.TenCountV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

/-- The remaining two values of the crown deficit are incompatible
with the weighted triple count on the trimmed residual. -/
theorem ten_final_v51 (a E N S l r H : ℕ)
    (ha : 14≤a) (hs : (S=1 ∧ E≤N+5) ∨ (S=3 ∧ E≤N+4))
    (hc : 2*l+r≤S) (hH : H+N≤E+l)
    (hcharge : a*(18-5*l-4*r) ≤ H*(a+6)) : False := by
  rcases hs with ⟨h1,h5⟩|⟨h3,h4⟩
  · have hl := Nat.mul_le_mul_left a (show 14≤18-5*l-4*r by omega)
    have hu := Nat.mul_le_mul_right (a+6) (show H≤5 by omega)
    omega
  by_cases h0 : l=0
  · have hl := Nat.mul_le_mul_left a (show 6≤18-5*l-4*r by omega)
    have hu := Nat.mul_le_mul_right (a+6) (show H≤4 by omega)
    omega
  have hl := Nat.mul_le_mul_left a (show 9≤18-5*l-4*r by omega)
  have hu := Nat.mul_le_mul_right (a+6) (show H≤5 by omega)
  omega

/-- Exclude all normalized roots on ten active points with 65 members,
without any hypothesis on the minimum frequency. -/
theorem root_ten_33_v51 (R : Root F) (hn : (activeGround F).card=10)
    (hk : R.k=32) : False := by
  have h5 : R.h+5≤R.k := by
    by_contra! he
    have := (ordinary_tight_v50 R (by omega)).1 hn
    omega
  let B := actualCrownV23 F
  obtain ⟨hb,_,hc,h100,hinc⟩ := ten_three_v49 R hn
  let S := 100-crownRankSum B
  let D := 320-crownRankSum F
  have hmin := min_loss_v50 R
  rw [hn] at hmin
  have hm : D≤8 → 5*S≤D := by
    intro h
    unfold D at h
    have hv := matching_loss_v50 R (by omega)
    rw [hn] at hv
    unfold S B D
    norm_num at hv
    omega
  have hr : crownRankSum B+S=100 := Nat.add_sub_of_le h100
  have htop : activeGround F ∈ B := Finset.mem_insert_self _ _
  have hcost := high_fee_bound_v49 R hn B hb hc hr htop
  have hq := root_quad_actual_v49 R hn B hb hc hr htop
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  let C := crownTriplesV22 ((F.erase ∅) \ B)
  have hC : C⊆crownTriplesV22 F := by
    intro T hT
    obtain ⟨ha,h3⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2,h3⟩
  have hcharge := trimmed_heavy_charge_v51 R hn hk hC
  have hbudget := trimmed_shortfall_v51 R hn
  have hH := trimmed_heavy_count_v51 (F:=F)
  dsimp only [C,B,S,D] at *
  obtain ⟨ha,hs'⟩ := ten_parameters_v51
    (crownTriplesV22 ((F.erase ∅) \ actualCrownV23 F)).card _ _ _ _ _
    (by omega) (by omega) hle (by omega) hq (by omega) hm (by omega)
  exact ten_final_v51 _ _ _ _ _ _ _ ha hs' (by omega) hH hcharge

#print axioms root_ten_33_v51
end Frankl78
