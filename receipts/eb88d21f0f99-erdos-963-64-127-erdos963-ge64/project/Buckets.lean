import HeavyResult
namespace H17Proof
open Finset

abbrev residue (u : ℤ) (i : ℕ) := liftOdd u i % 128

lemma cancelMod {u : ℤ} (hu : u % 2 = 1) (x y : ℤ)
    (h : (u*x)%128 = (u*y)%128) : x%128 = y%128 := by
  obtain ⟨v,_,e⟩ := unit128 (u%128).toNat (by omega)
  have inv : v*u%128 = 1 := by
    rw [Int.toNat_of_nonneg (show 0 ≤ u % 128 by omega),Int.mul_emod,Int.emod_emod] at e
    rw [Int.mul_emod]
    exact e
  have aux (z : ℤ) : v * (u*z) % 128 = z%128 := by
    rw [← mul_assoc, Int.mul_emod, inv,one_mul,Int.emod_emod]
  rw [← aux x,← aux y,Int.mul_emod v (u*x),Int.mul_emod v (u*y),h]

lemma classEq {u : ℤ} (hu : u%2 = 1) (i j : ℕ) :
    residue u i = residue u j ↔
      (i : ℤ)%128 = (j : ℤ)%128 ∨ (i : ℤ)%128 = -(j : ℤ)%128 := by
  have e : (u*i%128 = u*j%128 ∨ u*i%128 = -(u*j)%128) ↔
      (i : ℤ)%128 = (j : ℤ)%128 ∨ (i : ℤ)%128 = -(j : ℤ)%128 := by
    rw [← mul_neg]
    constructor
    · exact Or.imp (cancelMod hu _ _) (cancelMod hu _ _)
    · intro h
      rw [Int.mul_emod u i,Int.mul_emod u j,Int.mul_emod u (-(j : ℤ))]
      rcases h with h|h <;> simp [h]
  rw [← e]
  unfold residue liftOdd
  split <;> split <;> omega

lemma bucketPeers {A : Finset ℕ} {u : ℤ} (hu : u % 2 = 1)
    (sep : Sep A (liftOdd u)) (i : ℕ) :
    (bucket A u (residue u i)).card = (peers A i).card := by
  have eq : bucket A u (residue u i) = (peers A i).image (liftOdd u) := by
    ext z
    simp only [bucket,peers,mem_filter,mem_image,residue,Int.emod_emod]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,e⟩
      exact ⟨x,⟨hx,(classEq hu x i).mp e⟩,rfl⟩
    · rintro ⟨x,⟨hx,e⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(classEq hu x i).mpr e⟩
  rw [eq]
  exact card_image_of_injOn (fun x hx y hy => sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)

def support (A : Finset ℕ) (u : ℤ) := A.image (residue u)
lemma support_card (A : Finset ℕ) (u : ℤ) (hu : u%2 = 1) :
    (support A u).card = (support A 1).card := by
  have le (v w : ℤ) (hv : v%2=1) (hw : w%2=1) :
      (support A v).card ≤ (support A w).card := by
    by_cases h : A.Nonempty
    · obtain ⟨a,ha⟩ := h
      have ex : ∀ z, ∃ i : ℕ, z ∈ support A v → i ∈ A ∧ residue v i = z := by
        intro z
        by_cases hz : z ∈ support A v
        · obtain ⟨i,hi,he⟩ := mem_image.mp hz
          exact ⟨i,fun _ => ⟨hi,he⟩⟩
        exact ⟨a,fun e => (hz e).elim⟩
      choose f hf using ex
      apply card_le_card_of_injOn (fun z => residue w (f z))
      · intro z hz
        exact mem_image_of_mem _ (hf z hz).1
      · intro x hx y hy e
        exact (hf x hx).2.symm.trans (((classEq hv _ _).mpr
          ((classEq hw _ _).mp e)).trans (hf y hy).2)
    · simp [support,not_nonempty_iff_eq_empty.mp h]
  exact le_antisymm (le _ _ hu (by decide)) (le _ _ (by decide) hu)
#print axioms bucketPeers
#print axioms support_card
end H17Proof

