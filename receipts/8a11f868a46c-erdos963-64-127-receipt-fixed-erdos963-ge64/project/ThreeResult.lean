import Buckets
import TripleResult
namespace H17Proof
open Finset

lemma cardinal3 {A : Finset ℕ} {u : ℤ} (sep : Sep A (liftOdd u))
    {x y : ℤ} (ne : x ≠ y) (hx : x ≠ 1) (hy : y ≠ 1)
    (lx : 0 ≤ x) (ux : x < 128) (ly : 0 ≤ y) (uy : y < 128)
    (cover : ∀ i ∈ A, residue u i = 1 ∨ residue u i = x ∨ residue u i = y) :
    (bucket A u 1).card + (bucket A u x).card + (bucket A u y).card = A.card := by
  have same : bucket A u 1 ∪ bucket A u x ∪ bucket A u y = A.image (liftOdd u) := by
    ext z
    simp only [bucket,mem_union,mem_filter]
    constructor
    · intro e
      rcases e with (e|e)|e <;> exact e.1
    · intro e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      have m := mem_image_of_mem (liftOdd u) hi
      rcases cover i hi with h|h|h
      · exact Or.inl (Or.inl ⟨m,h⟩)
      · exact Or.inl (Or.inr ⟨m,h.trans (Int.emod_eq_of_lt lx ux).symm⟩)
      · exact Or.inr ⟨m,h.trans (Int.emod_eq_of_lt ly uy).symm⟩
  have dis (r s : ℤ) (hne : r % 128 ≠ s % 128) : Disjoint (bucket A u r) (bucket A u s) := by
    apply disjoint_left.mpr
    intro z hr hs
    exact hne ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hs).2)
  have eq := congrArg Finset.card same
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis 1 y (by omega),dis x y (by omega)⟩),
      card_union_of_disjoint (dis 1 x (by omega)),card_image_of_injOn
        (show Set.InjOn (liftOdd u) ↑A from fun i hi j hj => sep i hi j hj)] at eq
  exact eq

theorem H17_three (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (three : (support A 1).card = 3) : Goal A := by
  obtain ⟨a,ha,hm⟩ := exists_max_image A (fun i => (peers A i).card)
    (card_pos.mp (by omega))
  by_cases h : 9 ≤ (peers A a).card
  · exact H17_heavy A hc odd ⟨a,ha,h⟩
  obtain ⟨u,hu,ea,sep,rangeH⟩ := normalize A (fun i hi => (odd i hi).2) a ha
  change residue u a = 1 at ea
  have size := (support_card A u hu).trans three
  have one : (1 : ℤ) ∈ support A u := mem_image.mpr ⟨a,ha,ea⟩
  have two : ((support A u).erase 1).card = 2 := by rw [card_erase_of_mem one,size]
  have first := bucketPeers hu sep a
  rw [ea] at first
  have info (x : ℤ) (hx : x ∈ (support A u).erase 1) :
      x ≠ 1 ∧ 3 ≤ x ∧ x ≤ 63 ∧ x%2 = 1 ∧ (bucket A u x).card ≤ (bucket A u 1).card := by
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have r := rangeH i hi
    rw [bucketPeers hu sep i,first]
    refine ⟨ne,?_,r.2,r.1,hm i hi⟩
    unfold residue at ne ⊢
    omega
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
  have ix := info x (by rw [eq]; simp)
  have iy := info y (by rw [eq]; simp)
  have cov : ∀ i ∈ A, residue u i = 1 ∨ residue u i = x ∨ residue u i = y := by
    intro i hi
    have m : residue u i ∈ support A u := mem_image_of_mem _ hi
    rw [← insert_erase one,eq] at m
    simpa using m
  obtain ⟨nx,xl,xu,xo,bx⟩ := ix
  obtain ⟨ny,yl,yu,yo,by'⟩ := iy
  have total := (cardinal3 sep ne nx ny (by omega) (by omega) (by omega) (by omega) cov).trans hc
  have ex : (x.toNat : ℤ) = x := by omega
  have ey : (y.toNat : ℤ) = y := by omega
  rcases le_total (bucket A u y).card (bucket A u x).card with le|le
  · apply tripleNormalized (A:=A) (u:=u) x.toNat y.toNat <;> first | omega | (simp only [ex,ey]; omega)
  · apply tripleNormalized (A:=A) (u:=u) y.toNat x.toNat <;> first | omega | (simp only [ex,ey]; omega)

#print axioms H17_three
end H17Proof

