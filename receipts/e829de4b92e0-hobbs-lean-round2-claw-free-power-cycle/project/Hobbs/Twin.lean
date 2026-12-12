
import Hobbs.Joined

/-! Simultaneous use of two distinct chords, allowing a common endpoint. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n : ℕ} {i j a b x : Fin n}

theorem gap_order (o : gap i j ≤ gap i b) :
    gap j x < gap j b ↔ gap i j ≤ gap i x ∧ gap i x < gap i b := by
  have p := gap_concat o
  by_cases h : gap i j ≤ gap i x
  · have := gap_concat h
    omega
  · have ne : j ≠ x := fun e => h (by rw [e])
    have := gap_add ne
    have := gap_concat (le_of_not_ge h)
    have := gap_lt i b
    omega

theorem gap_order_le (o : gap i j ≤ gap i b) (h : gap j x ≤ gap j b) :
    gap i j ≤ gap i x ∧ gap i x ≤ gap i b := by
  rcases eq_or_lt_of_le h with e | l
  · rw [gap_injective j e]
    exact ⟨o, le_rfl⟩
  · have p := (gap_order o).mp l
    exact ⟨p.1, p.2.le⟩

namespace Ring
variable (Y : Ring G n)

theorem arc_concat (w : V → V → ℕ) (h : gap i j ≤ gap i b) :
    Y.arc w i j + Y.arc w j b = Y.arc w i b := by
  have e : arcSet i j ∪ arcSet j b = arcSet i b := by
    ext x
    simp only [Finset.mem_union, mem_arcSet, gap_order h]
    omega
  have d : Disjoint (arcSet i j) (arcSet j b) := by
    rw [Finset.disjoint_left]
    intro x hi hj
    exact (mem_arcSet.mp hi).not_ge ((gap_order h).mp (mem_arcSet.mp hj)).1
  unfold arc
  rw [← Finset.sum_union d, e]

theorem arc_pos (hw : Weights w) (h : i ≠ j) : 0 < Y.arc w i j := by
  have p : i ∈ arcSet i j := mem_arcSet.mpr (by rw [gap_self]; exact gap_pos h)
  have le := Finset.single_le_sum (f := Y.edge w) (fun _ _ => Nat.zero_le _) p
  exact lt_of_lt_of_le (by unfold edge; rcases hw.cases (Y.v i) (Y.v (nxt i)) with e | e <;> omega) le

theorem arc_strict (hw : Weights w) (h : gap i j < gap i b) :
    Y.arc w i j < Y.arc w i b := by
  have e := Y.arc_concat w h.le
  have p := Y.arc_pos hw (show j ≠ b by intro eq; rw [eq] at h; exact h.false)
  omega

theorem gap_of_arc_lt (h : Y.arc w i j < Y.arc w i b) : gap i j < gap i b := by
  by_contra! f
  have e := Y.arc_concat w f
  omega

theorem path_disjoint (h : gap i a < gap i j) (o : gap i j ≤ gap i b) :
    ∀ s t, (Y.path i a).v s ≠ (Y.path j b).v t := by
  intro s t eq
  have e : seg i a s = seg j b t := Y.inj eq
  have g := gap_order_le (x := seg j b t) o (by rw [gap_seg]; omega)
  rw [← e, gap_seg] at g
  omega

/-- The two short joining intervals and the two chords form a ring.
If the order of the second pair reverses, reverse that interval as well. -/
theorem twin (hw : Weights w) (ne : (i,j) ≠ (a,b))
    (e : G.Adj (Y.v i) (Y.v j)) (f : G.Adj (Y.v a) (Y.v b))
    (u : w (Y.v i) (Y.v j) = 1) (v : w (Y.v a) (Y.v b) = 1)
    (h : gap i a < gap i j) (l : gap i a < gap i b) :
    ∃ k, ∃ Z : Ring G k,
      Z.mass w = Y.arc w i a + (Y.arc w i j - Y.arc w i b) +
        (Y.arc w i b - Y.arc w i j) + 2 ∧ Z.mass w + 2 ≤ 2*k := by
  have ji := (hw.symm (Y.v j) (Y.v i)).trans u
  have la := (Y.path i a).cost_le hw
  rw [path_cost] at la
  by_cases order : gap i j ≤ gap i b
  · have long : 1 ≤ gap i a + gap j b := by
      by_cases hne : i = a
      · have := gap_pos (show j ≠ b from fun t => ne (by rw [hne, t]))
        omega
      · have := gap_pos hne
        omega
    have dis : ∀ s t, (Y.path i a).v s ≠ (Y.path j b).rev.v t :=
      fun s t => Y.path_disjoint h order s t.rev
    have f' : G.Adj ((Y.path i a).v (Fin.last _)) ((Y.path j b).rev.v 0) := by
      change G.Adj _ ((Y.path j b).v (0 : Fin (gap j b + 1)).rev)
      simpa using f
    have e' : G.Adj ((Y.path j b).rev.v (Fin.last _)) ((Y.path i a).v 0) := by
      change G.Adj ((Y.path j b).v (Fin.last (gap j b)).rev) _
      simpa using e.symm
    obtain ⟨Z, hz⟩ := (Y.path i a).joined (Y.path j b).rev w long dis f' e'
    rw [Chain.cost_rev _ hw, path_cost, path_cost] at hz
    have r₁ : (Y.path j b).rev.v 0 = Y.v b := by
      change (Y.path j b).v (0 : Fin (gap j b + 1)).rev = _
      simp
    have r₂ : (Y.path j b).rev.v (Fin.last _) = Y.v j := by
      change (Y.path j b).v (Fin.last (gap j b)).rev = _
      simp
    rw [path_last, r₁, r₂, path_first, v, ji] at hz
    have lb := (Y.path j b).cost_le hw
    rw [path_cost] at lb
    have := Y.arc_concat w order
    exact ⟨_, Z, by omega, by omega⟩
  · have long : 1 ≤ gap i a + gap b j := by
      have := gap_pos (show b ≠ j from fun t => order (by rw [t]))
      omega
    have o := le_of_not_ge order
    have f' : G.Adj ((Y.path i a).v (Fin.last _)) ((Y.path b j).v 0) := by simpa using f
    have e' : G.Adj ((Y.path b j).v (Fin.last _)) ((Y.path i a).v 0) := by simpa using e.symm
    obtain ⟨Z, hz⟩ := (Y.path i a).joined (Y.path b j) w long (Y.path_disjoint l o) f' e'
    rw [path_cost, path_cost, path_last, path_first, path_last, path_first, v, ji] at hz
    have lb := (Y.path b j).cost_le hw
    rw [path_cost] at lb
    have := Y.arc_concat w o
    exact ⟨_, Z, by omega, by omega⟩

end Ring
end Hobbs

