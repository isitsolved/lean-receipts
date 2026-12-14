import Frankl78.EightTransferV48
import Frankl78.TripleSharpV48
import Frankl78.TargetV20Checked

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- On nine coordinates the ordinary crown alone contributes 81 incidences.
Removing the crown cannot remove the union of two triples. -/
theorem root_nine_ordinary_v48 (R : Root F) (hn : (activeGround F).card=9)
    (hs : R.k≤R.h+4) : 25 ≤ R.k := by
  let U := activeGround F
  let B := ordinaryCrown U
  have hu : U.card=9 := hn
  have hh : B ⊆ F := root_ordinary_crown_subset R hs
  have h7 : ∀ A∈B,7≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|h
    · omega
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      have := Finset.card_erase_add_one hx
      omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (by have := h7 A hA; omega)),hh hA⟩
  have hsize : B.card = 10 := by unfold B; rw [ordinary_crown_card,hu]
  have hsum : crownRankSum B = 81 := by
    rw [crown_incidence_identity (U:=U) (fun T ht => crown_member_ground (hh ht))]
    calc
      _ = ∑ _x ∈ U, U.card := Finset.sum_congr rfl (fun _ hx => ordinary_crown_freq hx)
      _ = 81 := by simp [hu]
  obtain ⟨C,hlo,hhi⟩ := root_triple_sharp_v48 R B hb h7
  have hcap := root_rank_cap_v48 R
  rw [hn] at hcap
  by_contra! hk
  have hc : 17 ≤ C := by omega
  have hh' := Nat.mul_le_mul_right C hc
  rw [←pow_two] at hh'
  omega

theorem root_k_ge_25_v48 (R : Root F) : 25 ≤ R.k := by
  have hn := root_ge_nine_v48 R
  have he := root_n_identity R
  have hb := root_h_bounds R
  have h13 := root_min_frequency R
  have h5 := root_near_saturation_v13 R
  by_cases hj : R.j=0
  · have h22 := h5 (by omega)
    by_cases hd : 9 ≤ R.d
    · have := (root_nine_checked_v48 R hd).1
      omega
    · by_cases hk : R.k≤R.h+4
      · exact root_nine_ordinary_v48 R (by omega) hk
      · omega
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  by_cases h1 : R.j=1
  · have := h5 (by omega)
    omega
  have h2 := root_slack_two R t (by omega) ht
  by_cases h4 : 4≤R.j
  · have := root_slack_four_v16 R t h4 ht
    omega
  · have := h5 (by omega)
    omega

/-- A direct finite-family theorem, independent of all terminal obligations
and with no restriction on the size of the active ground. -/
theorem frankl_at_most_50_v48 (hU : UC F) (hN : HasNonemptyMember F)
    (hc : F.card ≤ 50) : HalfPoint F := by
  classical
  apply half_of_not_strict hU hN
  intro hs
  obtain ⟨G,hM,hSupp,he,h78⟩ := exists_normalized_minimum
    (show ∃ G : Family α, StrictCounterexample G ∧ G.card ≤ 78 from ⟨F,hs,by omega⟩)
  have hle : G.card ≤ F.card := by
    by_contra! h
    exact hM.2 F h hs
  obtain ⟨k,hk,hk38,hm⟩ := normalized_odd_parameter hM he h78
  obtain ⟨z,hz,hmin⟩ := exists_least_active hM.1.2.1
  let R : Root G := ⟨hM,hSupp,he,k,hk,hk38,hm,z,hz,hmin⟩
  have hk25 : 25 ≤ k := root_k_ge_25_v48 R
  omega

#print axioms root_k_ge_25_v48
#print axioms frankl_at_most_50_v48
end Frankl78
