import SmallSupport
import Wide
namespace H17Proof
open Finset

lemma countTotal {A : Finset ℕ} {u : ℤ} (sep : Sep A (liftOdd u)) :
    (∑ r ∈ support A u, (bucket A u r).card) = A.card := by
  have e := card_eq_sum_card_image (fun z : ℤ => z % 128) (A.image (liftOdd u))
  rw [card_image_of_injOn (show Set.InjOn (liftOdd u) ↑A from
    fun i hi j hj => sep i hi j hj),image_image] at e
  refine Eq.trans ?_ e.symm
  apply sum_congr rfl
  intro r hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  simp only [bucket,residue,Int.emod_emod]

structure Constraints (A : Finset ℕ) (u : ℤ) : Prop where
  unit : u % 2 = 1
  count : (∑ r ∈ support A u, (bucket A u r).card) = 17
  sizes : 4 ≤ (support A u).card ∧ (support A u).card ≤ 17
  anchor : 1 ∈ support A u
  rangeH : ∀ r ∈ support A u, 1 ≤ r ∧ r ≤ 63 ∧ r%2 = 1
  maxAtOne : ∀ r ∈ support A u,
    1 ≤ (bucket A u r).card ∧ (bucket A u r).card ≤ (bucket A u 1).card
  cap : (bucket A u 1).card ≤ 8
  wideCap : 6 ≤ (support A u).card → (bucket A u 1).card ≤ 4

theorem necessary (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1) (no : ¬Goal A) :
    ∃ u : ℤ, Constraints A u := by
  obtain ⟨a,ha,hm⟩ := exists_max_image A (fun i => (peers A i).card)
    (card_pos.mp (by omega))
  obtain ⟨u,hu,ea,sep,r⟩ := normalize A (fun i hi => (odd i hi).2) a ha
  have first := bucketPeers hu sep a
  change residue u a = 1 at ea
  rw [ea] at first
  have sizes := support_card A u hu
  refine ⟨u,hu,(countTotal sep).trans hc,⟨?_,?_⟩,mem_image.mpr ⟨a,ha,ea⟩,?_,?_,?_,?_⟩
  · by_contra h
    exact no (H17_small_support A hc odd (by omega))
  · exact card_image_le.trans hc.le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := r i hi
    unfold residue
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [bucketPeers hu sep i,first]
    exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,Or.inl rfl⟩⟩,hm i hi⟩
  · rw [first]
    by_contra h
    exact no (H17_heavy A hc odd ⟨a,ha,by omega⟩)
  · intro wide
    rw [first]
    by_contra h
    exact no (H17_wide A odd (by omega) ⟨a,ha,by omega⟩)
#print axioms necessary
end H17Proof
