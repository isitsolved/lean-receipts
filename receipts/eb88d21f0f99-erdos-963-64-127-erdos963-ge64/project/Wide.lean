import Buckets
import Four
open Finset
namespace H17Proof

lemma distant (y z : ℤ) (ly : 5 ≤ y) (gap : y+6 ≤ z) (uz : z ≤ 63) :
    FourOK 1 y z := by
  intro k a b kl kh al ah bl bh eq
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl|rfl|rfl <;>
    rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl|rfl|rfl <;>
    simp only [neg_one_mul,one_mul,zero_mul,mul_one] at eq <;> omega

lemma farPair (S : Finset ℤ) (size : 6 ≤ S.card)
    (rangeH : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 63 ∧ x % 2 = 1) :
    ∃ y ∈ S, ∃ z ∈ S, 5 ≤ y ∧ y+6 ≤ z := by
  let T := (S.erase 1).erase 3
  have hT : 4 ≤ T.card := by
    unfold T
    have b : S.card ≤ (S.erase 1).card+1 := by
      by_cases e : 1 ∈ S
      · rw [card_erase_add_one e]
      · rw [erase_eq_of_not_mem e]; omega
    by_cases e : 3 ∈ S.erase 1
    · rw [card_erase_of_mem e]; omega
    · rw [erase_eq_of_not_mem e]; omega
  have info (i : ℤ) (hi : i ∈ T) : i ∈ S ∧ 5 ≤ i ∧ i % 2 = 1 := by
    obtain ⟨n3,m⟩ := mem_erase.mp hi
    obtain ⟨n1,ms⟩ := mem_erase.mp m
    have := rangeH i ms
    exact ⟨ms,by omega,by omega⟩
  obtain ⟨y,hy,least⟩ := exists_min_image T id (card_pos.mp (by omega))
  refine ⟨y,(info y hy).1,?_⟩
  by_contra no
  have sub : T ⊆ {y,y+2,y+4} := by
    intro i hi
    have m := info i hi
    have n := info y hy
    have ii : y ≤ i := least i hi
    have : ¬ y+6 ≤ i := fun h => no ⟨i,m.1,n.2.1,h⟩
    simp only [mem_insert,mem_singleton]
    omega
  have bound := card_le_card sub
  rw [card_insert_of_not_mem (by simp),card_pair (by omega)] at bound
  omega

theorem H17_wide (A : Finset ℕ) (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (size : 6 ≤ (support A 1).card) (h : ∃ a ∈ A, 5 ≤ (peers A a).card) : Goal A := by
  obtain ⟨a,ha,big⟩ := h
  obtain ⟨u,hu,ea,sep,r⟩ := normalize A (fun i hi => (odd i hi).2) a ha
  have first := bucketPeers hu sep a
  change residue u a = 1 at ea
  rw [ea] at first
  have info (x : ℤ) (hx : x ∈ support A u) :
      0 ≤ x ∧ x ≤ 63 ∧ x%2 = 1 ∧ 1 ≤ (bucket A u x).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [bucketPeers hu sep i]
    refine ⟨Int.emod_nonneg _ (by decide),(r i hi).2,(r i hi).1,?_⟩
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,Or.inl rfl⟩⟩
  rw [← support_card A u hu] at size
  obtain ⟨y,hy,z,hz,lo,gap⟩ := farPair _ size (fun x hx =>
    ⟨(info x hx).1,(info x hx).2.1,(info x hx).2.2.1⟩)
  have fy := info y hy
  have fz := info z hz
  have ey : (y.toNat : ℤ) = y := by omega
  have ez : (z.toNat : ℤ) = z := by omega
  apply fourOK_sound 1 y.toNat z.toNat (by rw [ey,ez]; exact distant _ _ lo gap fz.2.1) A u
  intro i
  fin_cases i
  · change 4 < (bucket A u 1).card
    omega
  · change 3 < (bucket A u 1).card
    omega
  · change 2 < (bucket A u 1).card
    omega
  · change 0 < (bucket A u 1).card
    omega
  · change 0 < (bucket A u (y.toNat : ℤ)).card
    rw [ey]; exact fy.2.2.2
  · change 0 < (bucket A u (z.toNat : ℤ)).card
    rw [ez]; exact fz.2.2.2
#print axioms H17_wide
end H17Proof


