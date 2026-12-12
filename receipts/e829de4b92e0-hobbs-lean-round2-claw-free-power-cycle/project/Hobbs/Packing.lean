
import Hobbs.Twin

/-! Integral packing on a weighted circumference. Each start receives whole
edges whose initial points lie within the specified forward distance. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p c : ℕ} {i j a b x : Fin n}

theorem gap_to_common (h : gap i x ≤ gap j x) : gap j i ≤ gap j x := by
  unfold gap at *
  split_ifs at * <;> omega

namespace Ring
variable (Y : Ring G n)

def initial (w : V → V → ℕ) (c : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun t => Y.arc w i t ≤ c

@[simp] theorem mem_initial :
    x ∈ Y.initial w c i ↔ Y.arc w i x ≤ c := by simp [initial]

theorem initial_disjoint (h : c < Y.arc w i j) (g : c < Y.arc w j i) :
    Disjoint (Y.initial w c i) (Y.initial w c j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_initial] at hx hy
  rcases le_total (gap i x) (gap j x) with e | e
  · have := Y.arc_concat w (gap_to_common e)
    omega
  · have := Y.arc_concat w (gap_to_common e)
    omega

theorem initial_large (hc : c < Y.mass w) (i : Fin n) :
    c + 1 ≤ ∑ x ∈ Y.initial w c i, Y.edge w x := by
  let D := Finset.univ.filter fun j => c < Y.arc w i j
  by_cases h : D.Nonempty
  · obtain ⟨j, hj, min⟩ := Finset.exists_min_image D (gap i) h
    have e := (Finset.mem_filter.mp hj).2
    have sub : arcSet i j ⊆ Y.initial w c i := by
      intro x hx
      rw [mem_initial]
      by_contra! f
      exact (mem_arcSet.mp hx).not_ge (min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f⟩))
    exact le_trans e (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  · have all : Y.initial w c i = Finset.univ := by
      ext x
      simp only [mem_initial, Finset.mem_univ, iff_true]
      by_contra! e
      exact h ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, e⟩⟩
    rw [all]
    exact hc

/-- Distinct marked starts with pairwise directed distance larger than c
account for at least c+1 units of weight each, even if a cutoff bisects an edge. -/
theorem packing {α : Type*} (hc : c < Y.mass w)
    (S : Finset α) (f : α → Fin n)
    (spacing : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → c < Y.arc w (f a) (f b)) :
    S.card * (c+1) ≤ Y.mass w := by
  let pieces := fun a => Y.initial w c (f a)
  have dis : Set.PairwiseDisjoint (↑S : Set α) pieces := by
    intro a ha b hb h
    exact Y.initial_disjoint (spacing a ha b hb h) (spacing b hb a ha h.symm)
  calc
    S.card * (c+1) = ∑ _a ∈ S, (c+1) := by simp
    _ ≤ ∑ a ∈ S, ∑ x ∈ pieces a, Y.edge w x :=
      Finset.sum_le_sum (fun a _ => Y.initial_large hc (f a))
    _ = ∑ x ∈ S.biUnion pieces, Y.edge w x := (Finset.sum_biUnion dis).symm
    _ ≤ Y.mass w := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

end Ring
end Hobbs
