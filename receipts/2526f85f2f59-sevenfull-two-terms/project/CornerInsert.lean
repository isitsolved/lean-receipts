import AdjFree
import AdjInsert

/-! Inserting a new corner in a permutation with no old corner and
no adjacent consecutive values produces exactly one corner and no
forbidden adjacency. Conversely deleting a corner cannot create a
forbidden adjacency. -/
open Finset Filter
noncomputable section
namespace Blockwise
namespace Adj

theorem free_iff {n : ℕ} (π : P n) :
    π ∈ freeSet n ↔ ∀ i, i+1<n →
      val π i+1 ≠ val π (i+1) ∧ val π (i+1)+1 ≠ val π i := by
  simp only [freeSet,mem_filter,mem_univ,true_and,mem_range]
  constructor
  · intro h i hi
    exact not_or.mp (mt (hit_iff π hi).mpr (h i (by omega)))
  · intro h i hi hh
    have hi' : i+1<n := by omega
    exact not_or.mpr (h i hi') ((hit_iff π hi').mp hh)

theorem safe_iff {n : ℕ} (π : P n) :
    π ∈ cornersFree n ↔ π ∈ freeSet n ∧
      ∀ i<n, (i=0 ∨ i+1=n) → val π i ≠ 0 ∧ val π i+1 ≠ n := by
  rw [cornersFree,mem_filter]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro i hi he
    rw [val,dif_pos hi]
    exact h ⟨i,hi⟩ he
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro i he
    simpa [val,i.isLt] using h i i.isLt he

private theorem shifted {n r a b : ℕ} (hr : r=0 ∨ r=n) (_ha : a<n) (hb : b<n) :
    up r a+1 = up r b ↔ a+1=b := by
  unfold up
  split_ifs <;> omega

theorem free_before {n j r : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n)
    (hj' : j=0 ∨ j=n) (hr' : r=0 ∨ r=n)
    (h : addAt π hj hr ∈ freeSet (n+1)) : π ∈ freeSet n := by
  apply (free_iff _).mpr
  intro x hx
  have he : up j x+1=up j (x+1) := (shifted hj' (by omega) hx).mpr rfl
  have hu := up_lt j hx
  have hh := (free_iff _).mp h (up j x) (by omega)
  rw [he,val_add_up _ _ _ (by omega),val_add_up _ _ _ hx] at hh
  have h₁ := val_lt π (show x<n by omega)
  have h₂ := val_lt π hx
  exact ⟨mt (shifted hr' h₁ h₂).mpr hh.1,mt (shifted hr' h₂ h₁).mpr hh.2⟩

theorem free_after {n j r : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n)
    (hj' : j=0 ∨ j=n) (hr' : r=0 ∨ r=n) (h : π ∈ cornersFree n) :
    addAt π hj hr ∈ freeSet (n+1) := by
  obtain ⟨hfree,hsafe⟩ := (safe_iff _).mp h
  apply (free_iff _).mpr
  intro x hx
  by_cases he : x=j
  · have he' : j=0 := by omega
    have hp := hsafe x (by omega) (by omega)
    have hv := val_lt π (by omega : x<n)
    have hu : up j x=x+1 := by unfold up; split <;> omega
    rw [← hu,val_add_up π hj hr (by omega),val_addAt π hj hr (by omega),if_pos he]
    unfold up; split_ifs <;> omega
  by_cases he' : x+1=j
  · have hn : j=n := by omega
    have hp := hsafe x (by omega) (by omega)
    have hv := val_lt π (by omega : x<n)
    rw [val_add_early π hj hr (by omega),he',val_add_here]
    unfold up; split_ifs <;> omega
  have hl : down j x+1<n := by unfold down; split <;> omega
  have hu : up j (down j x+1) = x+1 := by unfold up down; split_ifs <;> omega
  have h₀ := (free_iff _).mp hfree _ hl
  have ha := val_lt π (show down j x < n by omega)
  have hb := val_lt π hl
  have hx' : val (addAt π hj hr) x = up r (val π (down j x)) := by
    rw [val_addAt π hj hr (by omega),if_neg he]
  have hy' : val (addAt π hj hr) (x+1) = up r (val π (down j x+1)) := by
    rw [← hu,val_add_up π hj hr hl]
  rw [hx',hy']
  exact ⟨mt (shifted hr' ha hb).mp h₀.1,mt (shifted hr' hb ha).mp h₀.2⟩

theorem unique_corner {n j r : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) (h : π ∈ cornersFree n)
    {x : ℕ} (hx : x=0 ∨ x=n)
    (hv : val (addAt π hj hr) x=0 ∨ val (addAt π hj hr) x=n) : x=j := by
  by_contra he
  have hl := down_lt (by omega : x<n+1) he hj
  have hp := (safe_iff _).mp h |>.2 (down j x) hl (by unfold down; split <;> omega)
  have hval := val_lt π hl
  rw [val_addAt π hj hr (by omega),if_neg he] at hv
  obtain ⟨hp₁,hp₂⟩ := hp
  rcases hv with hv|hv <;> unfold up at hv <;> split at hv <;> omega

end Adj
end Blockwise
end
#print axioms Blockwise.Adj.free_before
#print axioms Blockwise.Adj.unique_corner

