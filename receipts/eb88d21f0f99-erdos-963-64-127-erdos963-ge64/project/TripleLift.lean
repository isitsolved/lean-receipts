import TripleSearch
open Finset
namespace H17Proof

def afterClass (i : Class) : List Class := otherClasses.filter fun j => decide (i < j)

theorem supportTriple (complete : ∀ (i : Class), i ≠ 0 → checkTriples 32 8 [i] (afterClass i) = true) (S : Finset Class) (h0 : 0 ∈ S) (size : 10 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, edge3 x y z = true := by
  by_contra no
  have av : Avoids S := by
    intro x hx y hy z hz
    cases he : edge3 x y z with
    | false => rfl
    | true => exact (no ⟨x,hx,y,hy,z,hz,he⟩).elim
  let U := S.erase 0
  have cardU : 9 ≤ U.card := by
    have e := card_erase_add_one h0
    dsimp [U]
    omega
  obtain ⟨i,hi,hmin⟩ := exists_min_image U id (card_pos.mp (by omega))
  obtain ⟨ne,mi⟩ := mem_erase.mp hi
  have e := card_erase_add_one hi
  refine checkTriples_sound 32 8 [i] (afterClass i) (complete i ne)
    S (U.erase i) av ?_ (Subset.trans (erase_subset _ _) (erase_subset _ _)) ?_ (by omega)
  · intro j hj
    simpa using (show j = i from by simpa using hj) ▸ mi
  · intro j hj
    obtain ⟨neq,hm⟩ := mem_erase.mp hj
    have lt : i < j := lt_of_le_of_ne (hmin j hm) (Ne.symm neq)
    simp [afterClass,otherClasses,lt,(mem_erase.mp hm).1]

theorem largeSupportWithTriple_of (complete : ∀ (i : Class), i ≠ 0 → checkTriples 32 8 [i] (afterClass i) = true) {A : Finset ℕ} {u : ℤ} (h : Constraints A u)
    (size : 10 ≤ (support A u).card) (big : 3 ≤ (bucket A u 1).card) :
    Goal A := by
  let m := multiplicity A u
  have d := toAdmissible h
  have cs : (occupied m).card = (support A u).card := by
    rw [← occupied_image h,card_image_of_injective _ rep_injective]
  obtain ⟨x,hx,y,hy,z,hz,ok⟩ := supportTriple complete (occupied m)
    (mem_filter.mpr ⟨mem_univ _,d.anchor⟩) (cs ▸ size)
  have bx := (mem_filter.mp hx).2
  have by' := (mem_filter.mp hy).2
  have bz := (mem_filter.mp hz).2
  have rr (i : Class) : (classNumber i : ℤ) = representative i := by
    simp [classNumber,representative]
  apply tripleRule 1 (classNumber x) (classNumber y) (classNumber z) (fastAnchor_sound _ _ _ ok) A u
  intro i
  fin_cases i
  · exact big
  · change 1 < (bucket A u 1).card
    omega
  · change 0 < (bucket A u 1).card
    omega
  · change 0 < (bucket A u (classNumber x : ℤ)).card
    rw [rr]; exact bx
  · change 0 < (bucket A u (classNumber y : ℤ)).card
    rw [rr]; exact by'
  · change 0 < (bucket A u (classNumber z : ℤ)).card
    rw [rr]; exact bz

#print axioms largeSupportWithTriple_of
end H17Proof


