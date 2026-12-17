import NineCompute
import NineSpecial
import TripleLarge
open Finset
namespace H17Proof

theorem nineSupportWithTriple {A : Finset ℕ} {u : ℤ} (h : Constraints A u)
    (size : (support A u).card = 9) (big : 3 ≤ (bucket A u 1).card) :
    Goal A := by
  let m := multiplicity A u
  have d := toAdmissible h
  have cs : (occupied m).card = 9 := by
    rw [← occupied_image h,card_image_of_injective _ rep_injective] at size
    exact size
  by_cases special : specialTail.toFinset ⊆ occupied m
  · exact nineSpecial h cs special big
  obtain ⟨x,hx,y,hy,z,hz,ok⟩ :=
    supportNine checkNineWithMin (occupied m)
      (mem_filter.mpr ⟨mem_univ _,d.anchor⟩) cs.ge special
  exact applyTriple (x := 0) big (mem_filter.mp hx).2 (mem_filter.mp hy).2
    (mem_filter.mp hz).2 (fastAnchor_sound _ _ _ ok)

theorem remainingFromNine (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1) (no : ¬Goal A) :
    ∃ u : ℤ, Constraints A u ∧
      (9 ≤ (support A u).card → (bucket A u 1).card ≤ 2) ∧
      (∀ p : Profile, Present A u p → ∀ k q, q ∈ table → ¬Transforms k p q) := by
  obtain ⟨u,h,large,avoid⟩ := remainingRefined A hc odd no
  refine ⟨u,h,?_,avoid⟩
  intro size
  by_cases e : (support A u).card = 9
  · by_contra nb
    exact no (nineSupportWithTriple h e (by omega))
  · exact large (by omega)

theorem H17_from_nine_with_triple (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (large : 9 ≤ (support A 1).card)
    (triple : ∃ i ∈ A, 3 ≤ (peers A i).card) : Goal A := by
  by_contra no
  obtain ⟨u,h,small,_⟩ := remainingFromNine A hc odd no
  obtain ⟨i,hi,hs⟩ := triple
  have m : residue u i ∈ support A u := Finset.mem_image_of_mem _ hi
  have e := bucketPeers h.unit (liftSep A u (by have := h.unit; omega)) i
  have eq := support_card A u h.unit
  have t := (h.maxAtOne _ m).2
  have cap := small (eq.symm ▸ large)
  omega

#print axioms H17_from_nine_with_triple
#print axioms remainingFromNine
end H17Proof
