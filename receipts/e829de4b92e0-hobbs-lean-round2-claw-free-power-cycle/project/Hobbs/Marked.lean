
import Hobbs.TwoPaths
import Hobbs.Twin

/-! Section E. The vertex sets of distinct marked cycles are disjoint. -/
open SimpleGraph
namespace Hobbs

universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {i j : Fin n} {a b : Fin m}

theorem cyclic_induction (P : Fin n → Prop) (h : P i) (step : ∀ t, P t → P (nxt t))
    (j : Fin n) : P j := by
  have go (d : ℕ) (hd : d ≤ gap i j) : P (seg i j ⟨d, by omega⟩) := by
    induction d with
    | zero => rw [seg_first _ rfl]; exact h
    | succ d ih =>
      let t : Fin (gap i j + 1) := ⟨d, by omega⟩
      have e : nxt t = ⟨d+1, by omega⟩ := by
        apply Fin.ext
        rw [val_nxt, if_pos (show d+1 < gap i j + 1 by omega)]
      rw [← e, seg_nxt t (show d < gap i j by omega)]
      exact step _ (ih (by omega))
  have p := go (gap i j) le_rfl
  rw [seg_last _ rfl] at p
  exact p

theorem gap_one (hn : 3 ≤ n) (i : Fin n) : gap i (nxt i) = 1 := by
  rw [gap_nxt (by simp; omega), gap_self]

namespace Ring

def vertices (Y : Ring G n) : Set V := Set.range Y.v

theorem vertex (Y : Ring G n) (i : Fin n) : Y.v i ∈ Y.vertices := ⟨i, rfl⟩

theorem vertex_count (Y : Ring G n) : Nat.card Y.vertices = n := by
  have h : Nat.card (Set.range Y.v) = Nat.card (Fin n) :=
    Nat.card_congr (Equiv.ofInjective Y.v Y.inj).symm
  simpa [vertices] using h

theorem sides_distinct (Y : Ring G n) (i : Fin n) :
    Y.v (prv i) ≠ Y.v (nxt i) := Y.inj.ne (prv_ne_nxt Y.three i)

theorem induced_marked (hw : Weights w) (ha : Avoids G w) {Y : Ring G n}
    (small : Y.mass w ≤ 16) (adj : G.Adj (Y.v i) (Y.v j)) :
    j = nxt i ∨ j = prv i := by
  by_contra! h
  have ne : i ≠ j := fun e => adj.ne (congrArg Y.v e)
  have l := gap_at_least_two ne h.1
  have r := gap_at_least_two ne.symm (fun e => h.2 (by rw [e, prv_nxt]))
  have lo := weighted_girth hw ha (Y.cut l adj.symm)
  have hi := weighted_girth hw ha (Y.cut r adj)
  rw [mass_cut] at lo hi
  have := Y.arc_add w ne
  have := short_cases hw ha Y small
  have := hw.cases (Y.v i) (Y.v j)
  have := hw.symm (Y.v i) (Y.v j)
  omega

theorem arc_even (hw : Weights w) (ha : Avoids G w) {Y : Ring G n}
    (top : Y.mass w = 10) (ne : i ≠ j) : Y.arc w i j = 2 * gap i j := by
  have := short_cases hw ha Y (by omega)
  have a := (Y.path i j).cost_le hw
  have b := (Y.path j i).cost_le hw
  rw [path_cost] at a b
  have := Y.arc_add w ne
  have := gap_add ne
  omega

/-- Numerical contradiction for the two ways around the marked cycle.
Here p is a proper arc of one marked cycle, q and r are complementary arcs
of the other, and the remaining hypotheses encode the weight-ten parity rule. -/
private theorem no_parameters {c d p q r h j k : ℕ}
    (hc : c = 9 ∨ c = 10) (hd : d = 9 ∨ d = 10) (hp : p < c)
    (sum : q+r = d) (pc : c = 10 → p = 2*h)
    (qd : d = 10 → q = 2*j) (rd : d = 10 → r = 2*k)
    (u : p+q = 9 ∨ (p+q = 10 ∧ p = 2*h ∧ q = 2*j) ∨ 17 ≤ p+q)
    (v : p+r = 9 ∨ (p+r = 10 ∧ p = 2*h ∧ r = 2*k) ∨ 17 ≤ p+r) : False := by
  omega

/-- No proper arc with a new interior vertex can leave and reenter
another marked cycle. The argument makes no assumption on other intersections. -/
theorem no_excursion (hw : Weights w) (ha : Avoids G w)
    {Y : Ring G n} {D : Ring G m} (hy : Y.mass w ≤ 16) (hd : D.mass w ≤ 16)
    (long : 2 ≤ gap i j) (first : Y.v i = D.v a) (last : Y.v j = D.v b)
    (away : ∀ t, 0 < gap i t → gap i t < gap i j → Y.v t ∉ D.vertices) : False := by
  have ij : i ≠ j := by rintro rfl; simp at long
  have ab : a ≠ b := by
    rintro rfl
    exact ij (Y.inj (first.trans last.symm))
  have dis (s : Fin (gap i j + 1)) (hs : 0 < s.val) (ht : s.val < gap i j) :
      Y.v (seg i j s) ∉ D.vertices :=
    away _ (by rwa [gap_seg]) (by rwa [gap_seg])
  have sep₁ : (Y.path i j).Outside (D.path a b) :=
    fun s t hs ht e => dis s hs ht ⟨seg a b t, e.symm⟩
  have sep₂ : (Y.path i j).Outside (D.path b a).rev :=
    fun s t hs ht e => dis s hs ht ⟨seg b a t.rev, e.symm⟩
  have u := Chain.pair_test hw ha (Y.path i j) (D.path a b) long (gap_pos ab)
    (by simpa [Chain.start] using first) (by simpa [Chain.finish] using last) sep₁
  have v := Chain.pair_test hw ha (Y.path i j) (D.path b a).rev long (gap_pos ab.symm)
    (by rw [Chain.rev_start]; simpa [Chain.start, Chain.finish] using first)
    (by rw [Chain.rev_finish]; simpa [Chain.start, Chain.finish] using last) sep₂
  rw [Chain.cost_rev _ hw] at v
  simp only [path_cost] at u v
  have := Y.arc_add w ij
  have := Y.arc_pos hw ij.symm
  have sy := short_cases hw ha Y hy
  have sd := short_cases hw ha D hd
  exact no_parameters (c := Y.mass w) (d := D.mass w) (by omega) (by omega)
    (by omega) (D.arc_add w ab) (fun h => arc_even hw ha h ij)
    (fun h => arc_even hw ha h ab) (fun h => arc_even hw ha h ab.symm) u v

theorem return_vertex [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    {Y : Ring G n} {D : Ring G m} (first : Y.v i = D.v a)
    (next : Y.v (nxt i) ∉ D.vertices) : Y.v (prv i) ∈ D.vertices := by
  by_contra prev
  have back := D.back a
  have forth := D.adj a
  rw [← first] at back forth
  have big : 3 < (G.neighborFinset (Y.v i)).card := by
    refine Finset.three_lt_card_iff.mpr ⟨Y.v (prv i), Y.v (nxt i), D.v (prv a), D.v (nxt a),
      ?_, ?_, ?_, ?_, Y.sides_distinct i, ?_, ?_, ?_, ?_, D.sides_distinct a⟩
    · exact (mem_neighborFinset ..).mpr (Y.back i)
    · exact (mem_neighborFinset ..).mpr (Y.adj i)
    · exact (mem_neighborFinset ..).mpr back
    · exact (mem_neighborFinset ..).mpr forth
    · exact fun e => prev ⟨_, e.symm⟩
    · exact fun e => prev ⟨_, e.symm⟩
    · exact fun e => next ⟨_, e.symm⟩
    · exact fun e => next ⟨_, e.symm⟩
  exact big.not_ge (sub _)

theorem marked_subset [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w)
    {Y : Ring G n} {D : Ring G m} (hy : Y.mass w ≤ 16) (hd : D.mass w ≤ 16)
    (meet : (Y.vertices ∩ D.vertices).Nonempty) : Y.vertices ⊆ D.vertices := by
  obtain ⟨x, ⟨i, rfl⟩, hi⟩ := meet
  rintro _ ⟨j, rfl⟩
  apply cyclic_induction (fun t => Y.v t ∈ D.vertices) hi _ j
  intro t ht
  by_contra next
  obtain ⟨a, first⟩ := ht
  have prev := return_vertex sub first.symm next
  classical
  let R := Finset.univ.filter (fun s => s ≠ t ∧ Y.v s ∈ D.vertices)
  have nonempty : R.Nonempty := by
    refine ⟨prv t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, prev⟩⟩
    exact fun eq => (Y.back t).ne (congrArg Y.v eq.symm)
  obtain ⟨s, hs, min⟩ := Finset.exists_min_image R (gap t) nonempty
  obtain ⟨_, ne, b, last⟩ := Finset.mem_filter.mp hs
  have long := gap_at_least_two ne.symm (show s ≠ nxt t from
    fun eq => next ⟨b, last.trans (congrArg Y.v eq)⟩)
  refine no_excursion hw ha hy hd long first.symm last.symm ?_
  intro u hu hl hD
  have neq : u ≠ t := by rintro rfl; simp at hu
  exact hl.not_ge (min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, neq, hD⟩))

theorem marked_disjoint [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w)
    {Y : Ring G n} {D : Ring G m} (hy : Y.mass w ≤ 16) (hd : D.mass w ≤ 16) :
    Disjoint Y.vertices D.vertices ∨ Y.vertices = D.vertices := by
  by_cases e : Disjoint Y.vertices D.vertices
  · exact .inl e
  have h := Set.not_disjoint_iff.mp e
  obtain ⟨x,hx,dx⟩ := h
  exact .inr (Set.Subset.antisymm (marked_subset sub hw ha hy hd ⟨x,hx,dx⟩)
    (marked_subset sub hw ha hd hy ⟨x,dx,hx⟩))

end Ring
end Hobbs

