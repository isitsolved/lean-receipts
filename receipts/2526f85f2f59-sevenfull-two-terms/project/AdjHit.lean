import AdjBijection

/-!
Exact number of permutations satisfying any prescribed set of
adjacent-position events. Each newly selected position to the
right either starts a run or extends the preceding run.
-/

open Finset
noncomputable section
namespace Blockwise

namespace Adj

theorem empty_count (n : ℕ) : hitCount n ∅ = n.factorial := by
  classical
  simp [hitCount,P,Fintype.card_perm]

theorem pairs_insert (S : Finset ℕ) (i : ℕ) (hS : ∀ j ∈ S, j < i) :
    runsPairs (insert i S) =
      if prior S i then runsPairs S + 1 else runsPairs S := by
  have hn : i ∉ S := by intro h; have := hS i h; omega
  have hnext : i+1 ∉ S := by intro h; have := hS _ h; omega
  let T := S.filter fun j => j+1 ∈ S
  by_cases hp : prior S i
  · rw [if_pos hp]
    obtain ⟨hip,hmem⟩ := hp
    have he : ((insert i S).filter fun j => j+1 ∈ insert i S) = insert (i-1) T := by
      ext j
      simp only [T,mem_filter,mem_insert]
      constructor
      · rintro ⟨hj,hj'⟩
        rcases hj with he|hj
        · subst j
          exact ((show i+1 ≠ i by omega) (hj'.resolve_right hnext)).elim
        rcases hj' with h|h
        · exact .inl (by omega)
        · exact .inr ⟨hj,h⟩
      · rintro (he|⟨hj,hj'⟩)
        · subst j; exact ⟨.inr hmem,.inl (by omega)⟩
        · exact ⟨.inr hj,.inr hj'⟩
    have ht : i-1 ∉ T := by
      intro h
      exact hn ((Nat.sub_add_cancel hip) ▸ (mem_filter.mp h).2)
    unfold runsPairs
    rw [he,card_insert_of_notMem ht]
  · rw [if_neg hp]
    have he : ((insert i S).filter fun j => j+1 ∈ insert i S) = T := by
      ext j
      simp only [T,mem_filter,mem_insert]
      constructor
      · rintro ⟨hj,hj'⟩
        rcases hj with h|hj
        · subst j
          exact ((show i+1 ≠ i by omega) (hj'.resolve_right hnext)).elim
        rcases hj' with h|h
        · have h₁ : i-1=j := by omega
          exact (hp ⟨by omega,h₁ ▸ hj⟩).elim
        · exact ⟨hj,h⟩
      · rintro ⟨hj,hj'⟩
        exact ⟨.inr hj,.inr hj'⟩
    exact congrArg Finset.card he

theorem power_insert (S : Finset ℕ) (i : ℕ) (hS : ∀ j ∈ S, j < i) :
    2^((insert i S).card - runsPairs (insert i S)) =
      2^(S.card-runsPairs S)*ways S i := by
  have hn : i ∉ S := by intro h; have := hS i h; omega
  have hl : runsPairs S ≤ S.card := card_filter_le _ _
  rw [card_insert_of_notMem hn,pairs_insert S i hS,ways]
  split
  · rw [show S.card+1-(runsPairs S+1)=S.card-runsPairs S by omega,Nat.mul_one]
  · rw [show S.card+1-runsPairs S=S.card-runsPairs S+1 by omega,pow_succ]

end Adj

theorem hitCount_formula {n : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range (n-1)) :
    hitCount n S = (n-S.card).factorial * 2^(S.card-runsPairs S) := by
  induction n generalizing S with
  | zero =>
    have he : S=∅ := by simpa using h
    rw [he,Adj.empty_count]
    simp
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · rw [he,Adj.empty_count]; simp
    let i := S.max' hs
    have hi : i ∈ S := max'_mem _ _
    have hin : i<n := by simpa using mem_range.mp (h hi)
    have hS : ∀ j ∈ S.erase i, j < i := by
      intro j hj
      obtain ⟨hne,hm⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (le_max' _ _ hm) hne
    have hsub : S.erase i ⊆ range (n-1) := by
      intro j hj
      exact mem_range.mpr (by have := hS j hj; omega)
    rw [← insert_erase hi,Adj.recurrence _ hin hS,ih hsub,Adj.power_insert _ _ hS,
      card_insert_of_notMem (notMem_erase _ _)]
    rw [show n+1-((S.erase i).card+1)=n-(S.erase i).card by omega,mul_assoc]

end Blockwise
end
#print axioms Blockwise.hitCount_formula

