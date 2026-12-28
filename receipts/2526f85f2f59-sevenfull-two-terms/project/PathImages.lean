import PathGenerating
import PathReversal

/-! Counting unindexed images of paths for a fixed orientation word.
N is the edge count and m is the ambient order minus two. -/

open Finset
noncomputable section
open scoped Classical
namespace ASMPath
variable {N : ℕ} {m : ℤ} {w : ℕ → Bool}

/-- Equality of the underlying sets of vertices. -/
def imageSetoid (N : ℕ) (m : ℤ) (w : ℕ → Bool) : Setoid (Indexed N m w) where
  r p q := SameImage N (extendPath p.val) (extendPath q.val)
  iseqv := {
    refl := fun _ _ => Iff.rfl
    symm := fun h x => (h x).symm
    trans := fun h h' x => (h x).trans (h' x) }

def Unindexed (N : ℕ) (m : ℤ) (w : ℕ → Bool) :=
  Quotient (imageSetoid N m w)

def forgetIndex (p : Indexed N m w) : Unindexed N m w :=
  Quotient.mk (imageSetoid N m w) p

theorem forget_surjective (N : ℕ) (m : ℤ) (w : ℕ → Bool) :
    Function.Surjective (forgetIndex (N:=N) (m:=m) (w:=w)) :=
  fun x => Quotient.exists_rep x

instance (N m w) : Fintype (Unindexed N m w) :=
  Fintype.ofSurjective _ (forget_surjective N m w)

theorem same_unindexed (p q : Indexed N m w) :
    forgetIndex p = forgetIndex q ↔ SameImage N (extendPath p.val) (extendPath q.val) :=
  Quotient.eq

/-- Only the first N entries are part of the orientation word. -/
def ReversalFixed (N : ℕ) (w : ℕ → Bool) :=
  ∀ i, i < N → w i = revWord N w i

private theorem embedded_word {v : ℕ → Bool} {p : ℕ → V}
    (h : Embedded N m v p) (he : ∀ i, i < N → w i = v i) : Embedded N m w p := by
  refine ⟨h.valid,?_,h.convex⟩
  intro i j hij hj s
  rw [h.induced i j hij hj s]
  constructor
  · intro h₁ k hk hk'
    exact (he k (by omega)).trans (h₁ k hk hk')
  · intro h₁ k hk hk'
    exact (he k (by omega)).symm.trans (h₁ k hk hk')

def reverseIndexed (hw : ReversalFixed N w) (p : Indexed N m w) : Indexed N m w := by
  let q := revPath N (extendPath p.val)
  have hq : Embedded N m w q := embedded_word (reverse_embedding p.property) hw
  refine ⟨fun i => q i.val, embedded_congr hq ?_⟩
  intro i hi
  simp [extendPath,show i<N+1 by omega]

theorem reverse_index_at (hw : ReversalFixed N w) (p : Indexed N m w)
    (i : ℕ) (hi : i ≤ N) :
    extendPath (reverseIndexed hw p).val i = revPath N (extendPath p.val) i := by
  rw [extendPath,dif_pos (by omega)]
  rfl

private theorem indexed_eq {p q : Indexed N m w}
    (h : ∀ i, i ≤ N → extendPath p.val i = extendPath q.val i) : p=q := by
  apply Subtype.ext
  funext i
  simpa [extendPath,i.isLt] using h i.val (by omega)

theorem reverse_same (hw : ReversalFixed N w) (p : Indexed N m w) :
    forgetIndex (reverseIndexed hw p) = forgetIndex p := by
  apply (same_unindexed _ _).mpr
  intro x
  refine Iff.trans ?_ (reverse_image N (extendPath p.val) x)
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(reverse_index_at hw p i hi).symm.trans he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(reverse_index_at hw p i hi).trans he⟩

theorem reverse_not_self (hw : ReversalFixed N w) (hn : 0<N) (p : Indexed N m w) :
    reverseIndexed hw p ≠ p := by
  intro h
  have e := reverse_index_at hw p 0 (by omega)
  rw [h] at e
  exact reverse_distinct p.property hn e

/-- All nonempty fibers have exactly the same size, including when
the prescribed word has no feasible embeddings. -/
theorem image_fiber (x : Unindexed N m w) :
    (univ.filter (fun p : Indexed N m w => forgetIndex p=x)).card =
      if 0<N ∧ ReversalFixed N w then 2 else 1 := by
  obtain ⟨q,rfl⟩ := forget_surjective N m w x
  split
  · next h =>
    obtain ⟨hn,hw⟩ := h
    have he : (univ.filter fun p : Indexed N m w => forgetIndex p=forgetIndex q) =
        {reverseIndexed hw q,q} := by
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hp
        rcases only_traversals p.property q.property ((same_unindexed p q).mp hp) with h|h
        · exact Or.inr (indexed_eq h.1)
        · exact Or.inl (indexed_eq (fun i hi =>
            (h.1 i hi).trans (reverse_index_at hw q i hi).symm))
      · rintro (rfl|rfl)
        · exact reverse_same hw q
        · rfl
    rw [he,card_insert_of_notMem (by simpa using reverse_not_self hw hn q),card_singleton]
  · next h =>
    have he : (univ.filter fun p : Indexed N m w => forgetIndex p=forgetIndex q) = {q} := by
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hp
        rcases only_traversals p.property q.property ((same_unindexed p q).mp hp) with hh|hh
        · exact indexed_eq hh.1
        · have hn : N=0 := by
            by_contra! hne
            exact h ⟨Nat.pos_of_ne_zero hne,hh.2⟩
          apply indexed_eq
          intro i hi
          rw [hh.1 i hi,revPath,show N-i=i by omega]
      · rintro rfl; rfl
    rw [he,card_singleton]

theorem indexed_image_count (N : ℕ) (m : ℤ) (w : ℕ → Bool) :
    Fintype.card (Indexed N m w) = Fintype.card (Unindexed N m w) *
      (if 0<N ∧ ReversalFixed N w then 2 else 1) := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s:=(univ : Finset (Indexed N m w))) (t:=(univ : Finset (Unindexed N m w)))
    (f:=forgetIndex) (fun _ _ => mem_univ _)
  simpa only [card_univ,image_fiber,sum_const,smul_eq_mul] using h

theorem count_unindexed (N : ℕ) (m : ℤ) (w : ℕ → Bool) (hn : 0<N) :
    Fintype.card (Unindexed N m w) =
      if ReversalFixed N w then Fintype.card (Indexed N m w) / 2
      else Fintype.card (Indexed N m w) := by
  rw [indexed_image_count]
  split <;> simp_all

theorem count_unindexed_empty (m : ℤ) (w : ℕ → Bool) :
    Fintype.card (Unindexed 0 m w) = Fintype.card (Indexed 0 m w) := by
  rw [indexed_image_count]
  simp

end ASMPath
end

#print axioms ASMPath.indexed_image_count
#print axioms ASMPath.count_unindexed
#print axioms ASMPath.count_unindexed_empty

