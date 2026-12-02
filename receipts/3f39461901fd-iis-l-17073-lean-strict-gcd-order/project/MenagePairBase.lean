import Mathlib

namespace Menage

/-- Fold a symmetric finite sum at its midpoint. For an even number d, the
central summand must already be the double of the supplied middle value. -/
theorem fold_symmetric {A : Type*} [AddCommMonoid A] (d : ℕ) (f : ℕ → A) (mid : A)
    (hs : ∀ j ≤ d, f (d-j)=f j) (hm : ∀ j, 2*j=d → f j=mid+mid) :
    (∑ j ∈ Finset.range (d+1), f j) =
      2 • ∑ j ∈ Finset.range (d/2+1), if 2*j=d then mid else f j := by
  let k := d/2
  have hk : d=2*k ∨ d=2*k+1 := by dsimp [k]; omega
  have reflect (a b : ℕ) (hab : a+b=d+1) :
      (∑ j ∈ Finset.range b, f (a+j)) = ∑ j ∈ Finset.range b, f j := by
    rw [← Finset.sum_range_reflect f b]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← hs (a+j) (by omega)]
    congr 1
    omega
  change _ = 2 • ∑ j ∈ Finset.range (k+1), if 2*j=d then mid else f j
  rcases hk with he|ho
  · have hsplit : d+1=k+1+k := by omega
    rw [hsplit, Finset.sum_range_add, reflect (k+1) k hsplit.symm,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hkf : (∑ i ∈ Finset.range k, if 2*i=d then mid else f i) =
        ∑ i ∈ Finset.range k, f i := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [if_neg (by omega)]
    rw [hkf, if_pos (by omega), hm k (by omega), two_nsmul]
    abel
  · have hsplit : d+1=(k+1)+(k+1) := by omega
    rw [hsplit, Finset.sum_range_add, reflect (k+1) (k+1) hsplit.symm, two_nsmul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> rw [if_neg (by omega)]

end Menage
