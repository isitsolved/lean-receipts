import Frankl78.FiftySixV49
import Frankl78.TenBoundaryV49
import Frankl78.QuadLargeV49
import Frankl78.FourVariableWideV49
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

/-- A counterexample at the next odd size would be regular on exactly
eleven active points. There are no parameters from other terminal branches. -/
theorem root57_parameters_v49 (R : Root F) (hk : R.k=28) :
    (activeGround F).card=11 ∧ R.d=10 ∧ R.j=0 ∧ R.h=28 := by
  have ht := root_ge_ten_v49 R
  have hn : 11≤(activeGround F).card := by
    by_contra! he
    have := root_ten_thirty_v49 R (by omega)
    omega
  have eq := root_n_identity R
  have hh := root_h_bounds R
  have h13 := root_min_frequency R
  have h5 := root_near_saturation_v13 R
  have h9 := root_nine_v49 R
  by_cases hj : R.j=0
  · have := h9 (by omega)
    omega
  have hg := root_g_ge_five R
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  by_cases h1 : R.j=1
  · have := h9 (by omega)
    omega
  have h2 := root_slack_two R t (by omega) hs
  by_cases h4 : 4≤R.j
  · have ht4 := root_slack_four_v16 R t h4 hs
    by_cases hd : 5≤R.d
    · have := h5 hd
      omega
    have hd4 : R.d=4 := by
      by_contra h
      have he := root_strict_power_bound R
      have hu : 2^R.d ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (show R.d ≤ 3 by omega)
      omega
    exact False.elim (root_not_four_wide_28_v49 R hd4 (by omega) hk.le)
  · have := h5 (by omega)
    omega

def Pattern57 (F : Family α) : Prop :=
  let U := activeGround F
  let B := ordinaryCrown U
  let G := (F.erase ∅) \ B
  let a := (crownTriplesV22 G).card
  let b := (G.filter (fun A => A.card=4)).card
  let N := (G.filter (fun A => 5≤A.card)).card
  let E := ∑ A∈G,(A.card-4)
  F.card=57 ∧ U.card=11 ∧ (∀ x∈U, freq F x=28) ∧ B⊆F ∧
    a+b+N=44 ∧ E=a+11 ∧ N≤E ∧ 7≤a ∧ a≤16 ∧
    a^2≤a+2*b+10*N ∧ b^2≤47*E+b ∧ b^2+50*N≤70*E+b

theorem root_pattern57_v49 (R : Root F) (hk : R.k=28) : Pattern57 F := by
  obtain ⟨hn,_,_,hh⟩ := root57_parameters_v49 R hk
  have hreg : ∀ x∈activeGround F,freq F x=28 := by
    intro x hx
    have h1 := R.zLeast x (mem_activeGround.mp hx)
    have h2 := root_cap R x
    have h3 : R.h=freq F R.z := upper_card F R.z
    omega
  have hi : crownRankSum F=308 := by
    rw [crown_incidence_identity (U:=activeGround F) (fun T ht => crown_member_ground ht),
      Finset.sum_congr rfl hreg]
    simp [hn]
  have ht : 10≤(activeGround F).card := by omega
  have hw : R.k≤R.h+4 := by omega
  obtain ⟨hb,h9,hc,hr⟩ := ordinary_cut_large_v49 R ht hw
  rw [hn] at hc hr
  obtain ⟨hs,he,hle,htri⟩ := cut_triple_v49 R _ hb
  have hz : (∑ A∈ordinaryCrown (activeGround F),highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have := h9 A hA
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at htri
  obtain ⟨hq,hq'⟩ := root_quad_large_v49 R ht hw
  have ha := integer_tangent_v49 (crownTriplesV22
    ((F.erase ∅) \ ordinaryCrown (activeGround F))).card 17
  have hf := integer_tangent_v49
    (((F.erase ∅) \ ordinaryCrown (activeGround F)).filter (fun A => A.card=4)).card 25
  have hg := integer_tangent_v49
    (((F.erase ∅) \ ordinaryCrown (activeGround F)).filter (fun A => A.card=4)).card 26
  have hsize := R.size
  refine ⟨by omega,hn,hreg,root_ordinary_crown_subset R hw,?_,?_,hle,?_,?_,htri,hq,hq'⟩ <;> omega

def Target58 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Family α, UC F → HasNonemptyMember F → F.card≤58 → HalfPoint F

def Exclude57 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F), R.k=28 → Pattern57 F → False

/-- Reduction only. This does not assert that Pattern57 has no realizations. -/
theorem target58_iff_v49 : Target58 α ↔ Exclude57 α := by
  constructor
  · intro H F R _ P
    have hc : F.card=57 := P.1
    obtain ⟨x,hx,hf⟩ := H F R.minimal.1.1 R.minimal.1.2.1 (by omega)
    exact (not_lt_of_ge hf) (R.minimal.1.2.2 x hx)
  · intro O F hu hn h58
    apply half_of_not_strict hu hn
    intro hs
    obtain ⟨G,hM,hSupp,he,h78⟩ := exists_normalized_minimum
      (show ∃ G : Family α, StrictCounterexample G ∧ G.card ≤ 78 from ⟨F,hs,by omega⟩)
    have hle : G.card ≤ F.card := by
      by_contra! h
      exact hM.2 F h hs
    obtain ⟨k,hk,hk38,hm⟩ := normalized_odd_parameter hM he h78
    obtain ⟨z,hz,hmin⟩ := exists_least_active hM.1.2.1
    let R : Root G := ⟨hM,hSupp,he,k,hk,hk38,hm,z,hz,hmin⟩
    have h28 : 28 ≤ k := root_k_ge_28_v49 R
    have heq : R.k=28 := show k=28 by omega
    exact O G R heq (root_pattern57_v49 R heq)
#print axioms root_pattern57_v49
#print axioms target58_iff_v49
end Frankl78
