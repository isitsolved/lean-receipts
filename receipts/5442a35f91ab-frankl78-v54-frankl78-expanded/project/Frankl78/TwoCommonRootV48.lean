import Frankl78.MasterScalar

/-! The exact finite scalar domain for the branch with two common coordinates.
Membership concerns parameters only. It does not assert geometric realizability. -/
namespace Frankl78.TwoV48


abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The coordinates are (k,d,h,g,t), in the order of TwoCommonScalar. -/
def keys : List Key :=
  [(36,10,28,5,2),
   (37,10,28,5,3), (37,10,28,6,2), (37,10,29,5,2),
   (38,10,28,5,4), (38,10,28,6,3), (38,10,28,7,2),
   (38,10,29,5,3), (38,10,29,6,2), (38,10,30,5,2),
   (38,11,30,5,2)]

theorem keys_exact_count : keys.length = 11 ∧ keys.Nodup := by decide

theorem mem_keys_iff {k d h g t : ℕ} :
    (k,d,h,g,t) ∈ keys ↔ TwoCommonScalar k d h g t := by
  constructor
  · intro H
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at H
    rcases H with H|H|H|H|H|H|H|H|H|H|H <;>
      rcases H with ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> unfold TwoCommonScalar <;> decide
  · intro H
    simpa only [keys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using
      two_common_scalar_classification H

end Frankl78.TwoV48

namespace Frankl78

variable {α : Type*} [DecidableEq α]

/-- No additional slack hypothesis is needed once j and the key are fixed. -/
theorem root_two_keys_v48 {F : Family α} (R : Root F) (t : ℕ) (hj : R.j=2) :
    (R.k,R.d,R.h,R.g,t) ∈ TwoV48.keys ↔
      TwoCommonScalar R.k R.d R.h R.g t ∧ ActualSlack R t := by
  rw [TwoV48.mem_keys_iff]
  refine ⟨fun H => ⟨H,?_⟩,And.left⟩
  unfold ActualSlack
  have he := H.2.2.2.2.2
  omega

/-- The geometric obligation on genuine roots, indexed by the eleven scalar keys. -/
def TwoResidualV48 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F) (t : ℕ),
    R.j=2 → (R.k,R.d,R.h,R.g,t) ∈ TwoV48.keys → False

theorem two_keys_iff_v48 : TwoResidualV48 α ↔
    ∀ (F : Family α) (R : Root F) (t : ℕ),
      R.j=2 → TwoCommonScalar R.k R.d R.h R.g t → ActualSlack R t → False := by
  constructor
  · intro E F R t hj H ht
    exact E F R t hj ((root_two_keys_v48 R t hj).mpr ⟨H,ht⟩)
  · intro E F R t hj H
    obtain ⟨Hs,ht⟩ := (root_two_keys_v48 R t hj).mp H
    exact E F R t hj Hs ht

theorem two_from_keys_v48 (E : TwoResidualV48 α) :
    ∀ (F : Family α) (R : Root F) (t : ℕ),
      R.j=2 → TwoCommonScalar R.k R.d R.h R.g t → ActualSlack R t → False :=
  two_keys_iff_v48.mp E

#print axioms TwoV48.keys_exact_count
#print axioms TwoV48.mem_keys_iff
#print axioms root_two_keys_v48
#print axioms two_keys_iff_v48
#print axioms two_from_keys_v48
end Frankl78
