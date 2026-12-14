import Frankl78.FiftyEightV50
import Frankl78.Small29V50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_k_ge_30_v50 (R : Root F) : 30≤R.k := by
  by_contra! h
  obtain ⟨hn,_,_,_,hs⟩ := root_small_29_v50 R (by omega)
  have := (ordinary_tight_v50 R (by omega)).2 hn
  omega

theorem bounded_transfer_v50 (m : ℕ) (hm : m≤78)
    (h : ∀ (G : Family α) (R : Root G), m<2*R.k+1)
    (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤m) : HalfPoint F := by
  apply half_of_not_strict hu hne
  intro hs
  obtain ⟨G,hM,hSupp,he,h78⟩ := exists_normalized_minimum
    (show ∃ G : Family α, StrictCounterexample G ∧ G.card ≤ 78 from ⟨F,hs,by omega⟩)
  have hle : G.card ≤ F.card := by
    by_contra! h
    exact hM.2 F h hs
  obtain ⟨k,hk,hk38,hg⟩ := normalized_odd_parameter hM he h78
  obtain ⟨z,hz,hmin⟩ := exists_least_active hM.1.2.1
  let R : Root G := ⟨hM,hSupp,he,k,hk,hk38,hg,z,hz,hmin⟩
  have hgt : m < 2*k+1 := h G R
  omega

theorem frankl_at_most_60_v50 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤60) :
    HalfPoint F := bounded_transfer_v50 60 (by decide)
      (fun _ R=>by have := root_k_ge_30_v50 R; omega) hu hne hc
#print axioms frankl_at_most_60_v50
end Frankl78
