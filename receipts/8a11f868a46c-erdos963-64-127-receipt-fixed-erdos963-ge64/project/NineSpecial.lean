import NineRows
import NineLift
open Finset
namespace H17Proof

lemma nineClass_inj : Function.Injective nineClass := by
  decide +kernel

lemma nineClass_image : univ.image nineClass = insert 0 specialTail.toFinset := by
  decide +kernel

lemma nineSpecial {A : Finset ℕ} {u : ℤ} (h : Constraints A u)
    (size : (occupied (multiplicity A u)).card = 9)
    (special : specialTail.toFinset ⊆ occupied (multiplicity A u))
    (big : 3 ≤ (bucket A u 1).card) : Goal A := by
  let m := multiplicity A u
  have adm := toAdmissible h
  have both : occupied m = univ.image nineClass := by
    symm
    apply eq_of_subset_of_card_le
    · rw [nineClass_image]
      exact insert_subset (mem_filter.mpr ⟨mem_univ _,adm.anchor⟩) special
    · rw [card_image_of_injective _ nineClass_inj]
      simpa using size.le
  have pos (i : Fin 9) : 0 < m (nineClass i) := by
    have hi : nineClass i ∈ occupied m := both.symm ▸ mem_image_of_mem nineClass (mem_univ i)
    exact (mem_filter.mp hi).2
  by_cases more : ∃ i : Fin 8, 3 ≤ m (nineClass i.succ)
  · obtain ⟨i,hi⟩ := more
    have ok := nineOtherOK i
    exact applyTriple hi (pos (nineOtherWitness i).1) (pos (nineOtherWitness i).2.1)
      (pos (nineOtherWitness i).2.2) ok
  let b : Fin 8 → Bool := fun i => decide (m (nineClass i.succ) = 2)
  have tail (i : Fin 8) : nineCount b i = m (nineClass i.succ) := by
    have low := pos i.succ
    have high : m (nineClass i.succ) ≤ 2 := by
      by_contra hn
      exact more ⟨i,by omega⟩
    unfold nineCount b
    by_cases e : m (nineClass i.succ) = 2
    · simp [e]
    · simp [e]
      omega
  have total : ∑ i : Fin 9, m (nineClass i) = 17 := by
    have eq : ∑ i ∈ occupied m, m i = ∑ i, m i :=
      sum_subset (subset_univ _) (by
        intro i _ no
        simpa [occupied] using no)
    rw [both,sum_image nineClass_inj.injOn] at eq
    exact eq.trans adm.total
  rw [Fin.sum_univ_succ] at total
  have head : nineAnchor b = m (nineClass 0) := by
    unfold nineAnchor
    simp_rw [tail]
    omega
  have hr : nineRow b ∈ highTable :=
    List.mem_of_mem_drop (nineRows b (head ▸ big))
  apply highCases A u _ hr
  intro x hx
  rcases List.mem_cons.mp hx with eq | ht
  · rw [eq,head]
    exact le_rfl
  · obtain ⟨i,ei⟩ := List.mem_ofFn.mp ht
    rw [← ei,tail]
    exact le_rfl
end H17Proof



