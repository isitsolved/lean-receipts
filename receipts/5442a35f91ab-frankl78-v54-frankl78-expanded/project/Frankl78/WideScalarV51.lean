import Frankl78.LowScalarV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 4000000

theorem scalar_with_s (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 3*t < (properUnselected A J Q).card) :
    ∃ m r, Scalar J.card t (properUnselected A J Q).card (singles A J).card m r := by
  let P := properUnselected A J Q
  let S := singles A J
  have hs : S ⊆ J := Finset.filter_subset _ _
  have hpair := pure_pairs hu h0 hQ hb hp
  refine ⟨(outside P J S).card,(rich P J S).card, Finset.card_le_card hs,
    weighted hb,outside_budget hs hb (fun _ h=>(Finset.mem_filter.mp h).2.1) hpair,?_,?_,?_,
    fun h => rich_triple hu h0 hQ hpair h⟩
  · intro h
    have hh := rich_join hu h0 hQ hpair 1 (by decide) (by omega)
    dsimp only at hh
    rw [h] at hh
    norm_num [Nat.choose] at hh
    exact hh
  · intro h
    have hh := rich_join hu h0 hQ hpair 1 (by decide) (by omega)
    dsimp only at hh
    rw [h] at hh
    norm_num [Nat.choose] at hh
    exact hh
  · intro h
    have hh := rich_join hu h0 hQ hpair 2 (by decide) (by omega)
    dsimp only at hh
    rw [h] at hh
    norm_num [Nat.choose] at hh
    exact hh

theorem six_seven_scalar {j t p s m r : ℕ} (hc : Scalar j t p s m r)
    (ht : 2≤t) (ht' : t≤10) (hj : 3≤j) (hjt : j+t≤14) (hj10 : j≤10) :
    (j+t≤13 → p≤t+21) ∧ p≤t+24 ∧ (j+t≤12 → p≤2*j+3*t-6) ∧ (t+23≤p → 3≤s) := by
  obtain ⟨hs,hw,hp,h2,h3,h4,h5⟩ := hc
  have hs10 : s≤10 := by omega
  by_cases hs4 : s=4
  · have hr := h4 hs4
    rw [hs4] at hw hp
    norm_num [Nat.choose] at hp
    interval_cases t <;> omega
  by_cases hs3 : s=3
  · have hr := h3 hs3
    rw [hs3] at hw hp
    norm_num [Nat.choose] at hp
    interval_cases t <;> omega
  by_cases hs2 : s=2
  · have hr := h2 hs2
    rw [hs2] at hw hp
    norm_num [Nat.choose] at hp
    interval_cases t <;> omega
  have bound : 2*p≤j*t+2*t := by
    by_cases h : s≤2
    · have := Nat.mul_le_mul_right t h
      omega
    have hphys := h5 (by omega)
    have hr : 10*s≤2*r+20 := by
      have : 5≤s := by omega
      interval_cases s <;> norm_num [Nat.choose] at hphys <;> omega
    have := Nat.mul_le_mul_left (s-2) ht'
    rw [Nat.sub_mul,Nat.sub_mul] at this
    omega
  have bound' : s≤1 → 2*p≤j*t+t := by
    intro h
    have := Nat.mul_le_mul_right t h
    omega
  clear hs hw hp h2 h3 h4 h5 hs10 hs4 hs3
  interval_cases t <;> omega


theorem all_singles_cost (hu : UC A) (h0 : ∅∈A) (J : Finset α)
    (hs : 3≤(singles A J).card) :
    let Z := A.filter (fun B=>¬(B∩J).Nonempty)
    let Y := A\Z
    7≤(Y.image (fun T=>T∩J)).card := by
  intro Z Y
  let I := Y.image (fun T=>T∩J)
  have hsub : (singles A J).powerset ⊆ insert ∅ I := by
    intro S hS
    by_cases h : S=∅
    · exact Finset.mem_insert.mpr (Or.inl h)
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp (occ_pure hu h0 (Finset.mem_powerset.mp hS))
    have ht : T∈Y := by
      refine Finset.mem_sdiff.mpr ⟨hT,?_⟩
      intro hh
      have h0' := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hh).2
      exact h (he.symm.trans h0')
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨T,ht,he⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_powerset] at h
  have := Nat.pow_le_pow_right (by decide : 0<2) hs
  change 7≤I.card
  omega

#print axioms six_seven_scalar
#print axioms all_singles_cost
end Frankl78.Low51
