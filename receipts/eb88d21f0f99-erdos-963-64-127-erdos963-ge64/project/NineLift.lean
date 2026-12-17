import NineSearch
open Finset
namespace H17Proof
theorem supportNine (complete : ∀ (i : Class), i ≠ 0 → checkNine 32 7 [i] (afterClass i) = true) (S : Finset Class) (h0 : 0 ∈ S) (size : 9 ≤ S.card) (outside : ¬specialTail.toFinset ⊆ S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, edge3 x y z = true := by
  by_contra no
  have av : Avoids S := by
    intro x hx y hy z hz
    cases he : edge3 x y z with
    | false => rfl
    | true => exact (no ⟨x,hx,y,hy,z,hz,he⟩).elim
  let U := S.erase 0
  have cardU : 8 ≤ U.card := by
    have e := card_erase_add_one h0
    dsimp [U]
    omega
  obtain ⟨i,hi,hmin⟩ := exists_min_image U id (card_pos.mp (by omega))
  obtain ⟨ne,mi⟩ := mem_erase.mp hi
  have e := card_erase_add_one hi
  refine checkNine_sound 32 7 [i] (afterClass i) (complete i ne)
    S (U.erase i) outside av ?_ (Subset.trans (erase_subset _ _) (erase_subset _ _)) ?_ (by omega)
  · intro j hj
    simpa using (show j = i from by simpa using hj) ▸ mi
  · intro j hj
    obtain ⟨neq,hm⟩ := mem_erase.mp hj
    have lt : i < j := lt_of_le_of_ne (hmin j hm) (Ne.symm neq)
    simp [afterClass,otherClasses,lt,(mem_erase.mp hm).1]


theorem applyTriple {A : Finset ℕ} {u : ℤ} {x y z w : Class}
    (big : 3 ≤ multiplicity A u x)
    (hy : 0 < multiplicity A u y) (hz : 0 < multiplicity A u z)
    (hw : 0 < multiplicity A u w)
    (ok : pass3111 (classNumber x) (classNumber y) (classNumber z) (classNumber w) = true) :
    Goal A := by
  have rr (i : Class) : (classNumber i : ℤ) = representative i := by
    simp [classNumber,representative]
  simp only [multiplicity,← rr] at big hy hz hw
  apply tripleRule _ _ _ _ ok A u
  intro i
  fin_cases i
  · exact big
  · change 1 < (bucket A u (classNumber x : ℤ)).card
    omega
  · change 0 < (bucket A u (classNumber x : ℤ)).card
    omega
  · exact hy
  · exact hz
  · exact hw

end H17Proof
