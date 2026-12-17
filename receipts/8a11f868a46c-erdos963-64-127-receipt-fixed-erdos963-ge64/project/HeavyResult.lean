import HeavyTable
namespace H17Proof
open Finset

def peers (A : Finset ℕ) (a : ℕ) := A.filter (fun i : ℕ =>
  (i : ℤ) % 128 = (a : ℤ) % 128 ∨ (i : ℤ) % 128 = -(a : ℤ) % 128)

lemma sameBucket {u : ℤ} {a i : ℕ} (ha : liftOdd u a % 128 = 1)
    (hi : (i : ℤ) % 128 = (a : ℤ) % 128 ∨ (i : ℤ) % 128 = -(a : ℤ) % 128) :
    liftOdd u i % 128 = 1 := by
  have e : u * i % 128 = u * a % 128 ∨ u * i % 128 = -(u * a) % 128 := by
    rcases hi with h|h
    · left
      rw [Int.mul_emod,h,← Int.mul_emod]
    · right
      rw [Int.mul_emod,h,← Int.mul_emod,mul_neg]
  unfold liftOdd at ha ⊢
  split at ha <;> split <;> omega

theorem heavyNormalized {A : Finset ℕ} {u : ℤ}
    (hc : A.card = 17) (hu : u % 2 = 1) (sep : Sep A (liftOdd u))
    (rangeH : ∀ i ∈ A, (liftOdd u i % 128) % 2 = 1 ∧ liftOdd u i % 128 ≤ 63)
    (big : 9 ≤ (bucket A u 1).card) : Goal A := by
  rcases heavySplit hc sep rangeH big with goal | total
  · exact goal
  by_cases all : (bucket A u 1).card = 17
  · have eq : bucket A u 1 = A.image (liftOdd u) := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      exact card_image_le.trans (hc.trans all.symm).le
    apply oneClass A hc u (by omega)
    intro i hi
    have m : liftOdd u i ∈ bucket A u 1 := eq.symm ▸ mem_image_of_mem (liftOdd u) hi
    have h : liftOdd u i % 128 = 1 := (mem_filter.mp m).2
    rcases liftSigns u i with e|e <;> omega
  let a : Fin 8 := ⟨(bucket A u 1).card - 9,by omega⟩
  let b : Fin 9 := ⟨(bucket A u 3).card,by omega⟩
  have h := heavyComplete a b (by dsimp [a,b]; omega)
  apply heavySolved _ h A u
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> dsimp [a,b] <;> omega

theorem H17_heavy (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (h : ∃ a ∈ A, 9 ≤ (peers A a).card) : Goal A := by
  obtain ⟨a,ha,big⟩ := h
  obtain ⟨u,hu,ea,sep,rangeH⟩ := normalize A (fun i hi => (odd i hi).2) a ha
  apply heavyNormalized hc hu sep rangeH
  apply big.trans
  apply card_le_card_of_injOn (liftOdd u)
  · intro i hi
    obtain ⟨hm,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ hm,sameBucket ea hr⟩
  · intro i hi j hj
    exact sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1

#print axioms H17_heavy
end H17Proof

namespace H17Proof
open Finset

theorem H17_two (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (two : ∃ a ∈ A, ∃ b ∈ A, A ⊆ peers A a ∪ peers A b) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 6 ∧
      ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T := by
  obtain ⟨a,ha,b,hb,h⟩ := two
  have bound := (card_le_card h).trans (card_union_le _ _)
  apply H17_heavy A hc odd
  by_cases big : 9 ≤ (peers A a).card
  · exact ⟨a,ha,big⟩
  · exact ⟨b,hb,by omega⟩

#print axioms H17_two
end H17Proof


