
import Hobbs.Marked
import Hobbs.SecondGap

/-! Section F: before any deletions, M cycles have no unit chords. -/
open SimpleGraph
namespace Hobbs.Ring
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {i j : Fin n} {a b : Fin m}

theorem vertex_cut {Y : Ring G n}
    (d : 2 ≤ gap i j) (e : G.Adj (Y.v j) (Y.v i)) (t : Fin n) :
    Y.v t ∈ (Y.cut d e).vertices ↔ gap i t ≤ gap i j := by
  constructor
  · rintro ⟨s, hs⟩
    have eq : seg i j s = t := Y.inj hs
    rw [← eq, gap_seg]
    omega
  · intro h
    let s : Fin (gap i j + 1) := ⟨gap i t, by omega⟩
    have eq : seg i j s = t := gap_injective i (by rw [gap_seg])
    exact ⟨s, congrArg Y.v eq⟩

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
variable (hw : Weights w) (ha : Avoids G w)
include sub hw ha

theorem chordless21 (Y : Ring G n) (small : Y.mass w ≤ 21) : Y.chords w = ∅ := by
  by_contra f
  obtain ⟨⟨i,j⟩,h⟩ := Finset.nonempty_iff_ne_empty.mpr f
  obtain ⟨lt, ne, np, e, one⟩ := (Y.mem_chords w).mp h
  have d := gap_at_least_two lt.ne ne
  have r := gap_at_least_two lt.ne' (fun t => np (by rw [t, prv_nxt]))
  let A := Y.cut d e.symm
  let B := Y.cut r e
  have sum : A.mass w + B.mass w = Y.mass w + 2 := by
    unfold A B
    rw [mass_cut, mass_cut, hw.symm (Y.v j) (Y.v i), one]
    have := Y.arc_add w lt.ne
    omega
  have lo := weighted_girth hw ha A
  have hi := weighted_girth hw ha B
  have ia : Y.v i ∈ A.vertices := (vertex_cut ..).mpr (by simp)
  have ib : Y.v i ∈ B.vertices := (vertex_cut ..).mpr le_rfl
  have xa : Y.v (nxt i) ∈ A.vertices :=
    (vertex_cut ..).mpr (by rw [gap_one Y.three]; omega)
  have xb : Y.v (nxt i) ∉ B.vertices := by
    intro z
    have g := (vertex_cut r e _).mp z
    have close : gap i (nxt i) < gap i j := by rw [gap_one Y.three]; omega
    have hn : ¬gap j (nxt i) < gap j i := fun h => (gap_compl lt.ne _).mp h close
    have eq := gap_injective j (le_antisymm g (le_of_not_gt hn))
    exact (Y.adj i).ne (congrArg Y.v eq.symm)
  have same := marked_subset sub hw ha (Y := A) (D := B) (by omega) (by omega) ⟨_,ia,ib⟩
  exact xb (same xa)

theorem low32 (Y : Ring G n) (small : Y.mass w ≤ 32) :
    Y.mass w + n ≤ 31 ∧
    ((Y.mass w = 9 ∧ (n = 5 ∨ n = 6)) ∨ (Y.mass w = 10 ∧ n = 5) ∨
     (17 ≤ Y.mass w ∧ Y.mass w ≤ 20 ∧ 9 ≤ n)) := by
  have g := second_gap hw ha (weighted_girth hw ha) (k := 3) rfl (by decide) Y small
  have chordless := chordless21 sub hw ha Y (by omega)
  have up := ha Y 5 (by decide) small
  rw [chordless, Finset.card_empty] at up
  have := (Y.mass_bounds w hw).2
  by_cases h : Y.mass w ≤ 16
  · have := short_cases hw ha Y h
    omega
  · omega

end

/-- An external path whose endpoints are on a marked ring. The size condition
admits all genuine external paths (single edges are excluded by inducedness). -/
structure Excursion (D : Ring G m) (a b : Fin m) (P : Chain G n) : Prop where
  distinct : a ≠ b
  long : 2 ≤ n
  first : P.start = D.v a
  last : P.finish = D.v b
  away : ∀ s : Fin (n+1), 0 < s.val → s.val < n → P.v s ∉ D.vertices

variable {D : Ring G m} {P : Chain G n}

theorem Excursion.cycles (e : Excursion D a b P) (hw : Weights w) :
    (∃ Y : Ring G (n + gap a b), Y.mass w = P.cost w + D.arc w a b) ∧
    (∃ Z : Ring G (n + gap b a), Z.mass w = P.cost w + D.arc w b a) := by
  have h : P.Outside (D.path a b) :=
    fun s t hs ht eq => e.away s hs ht ⟨seg a b t, eq.symm⟩
  have g : P.Outside (D.path b a).rev :=
    fun s t hs ht eq => e.away s hs ht ⟨seg b a t.rev, eq.symm⟩
  have y := Chain.two_paths hw P (D.path a b) e.long (gap_pos e.distinct)
    (by simpa [Chain.start] using e.first) (by simpa [Chain.finish] using e.last) h
  have z := Chain.two_paths hw P (D.path b a).rev e.long (gap_pos e.distinct.symm)
    (by rw [Chain.rev_start]; simpa [Chain.start, Chain.finish] using e.first)
    (by rw [Chain.rev_finish]; simpa [Chain.start, Chain.finish] using e.last) g
  simp only [Chain.cost_rev _ hw, path_cost] at y z
  exact ⟨y,z⟩

private theorem outside_arith {d p q r l h j : ℕ}
    (hd : d = 9 ∨ d = 10) (sum : q + r = d) (q1 : 0 < q) (r1 : 0 < r)
    (qd : d = 10 → q = 2*h) (rd : d = 10 → r = 2*j)
    (u : p+q = 9 ∨ (p+q = 10 ∧ p = 2*l ∧ q = 2*h) ∨ 17 ≤ p+q)
    (v : p+r = 9 ∨ (p+r = 10 ∧ p = 2*l ∧ r = 2*j) ∨ 17 ≤ p+r) :
    13 ≤ p ∧ 17 ≤ p+q ∧ 17 ≤ p+r ∧ min q r ≤ 4 := by
  omega

theorem Excursion.lower (e : Excursion D a b P) (hw : Weights w) (ha : Avoids G w)
    (hd : D.mass w ≤ 16) : 13 ≤ P.cost w ∧
      17 ≤ P.cost w + D.arc w a b ∧ 17 ≤ P.cost w + D.arc w b a ∧
      min (D.arc w a b) (D.arc w b a) ≤ 4 := by
  have h : P.Outside (D.path a b) :=
    fun s t hs ht eq => e.away s hs ht ⟨seg a b t, eq.symm⟩
  have g : P.Outside (D.path b a).rev :=
    fun s t hs ht eq => e.away s hs ht ⟨seg b a t.rev, eq.symm⟩
  have y := Chain.pair_test hw ha P (D.path a b) e.long (gap_pos e.distinct)
    (by simpa [Chain.start] using e.first) (by simpa [Chain.finish] using e.last) h
  have z := Chain.pair_test hw ha P (D.path b a).rev e.long (gap_pos e.distinct.symm)
    (by rw [Chain.rev_start]; simpa [Chain.start, Chain.finish] using e.first)
    (by rw [Chain.rev_finish]; simpa [Chain.start, Chain.finish] using e.last) g
  simp only [Chain.cost_rev _ hw, path_cost] at y z
  have := short_cases hw ha D hd
  exact outside_arith (d := D.mass w) (by omega) (D.arc_add w e.distinct)
    (D.arc_pos hw e.distinct) (D.arc_pos hw e.distinct.symm) (fun t => arc_even hw ha t e.distinct) (fun t => arc_even hw ha t e.distinct.symm) y z

theorem Excursion.table [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (e : Excursion D a b P) (hw : Weights w) (ha : Avoids G w)
    (hd : D.mass w ≤ 16) (short : P.cost w ≤ 28) :
    let s := min (D.arc w a b) (D.arc w b a)
    (D.mass w = 9 ∧ s = 3 ∧ P.cost w = 14) ∨
    (D.mass w = 9 ∧ s = 4 ∧ 13 ≤ P.cost w ∧ P.cost w ≤ 15) ∨
    (D.mass w = 10 ∧ s = 4 ∧ 13 ≤ P.cost w ∧ P.cost w ≤ 14) := by
  obtain ⟨lo, l₁, l₂, small⟩ := e.lower hw ha hd
  obtain ⟨⟨Y,hy⟩,⟨Z,hz⟩⟩ := e.cycles hw
  have marked := short_cases hw ha D hd
  have sum := D.arc_add w e.distinct
  have p : P.cost w ≤ 19 := by
    have := D.arc_pos hw e.distinct
    have := D.arc_pos hw e.distinct.symm
    rcases le_total (D.arc w a b) (D.arc w b a) with u | u
    · have := low32 sub hw ha Y (by omega)
      omega
    · have := low32 sub hw ha Z (by omega)
      omega
  have := low32 sub hw ha Y (by omega)
  have := low32 sub hw ha Z (by omega)
  dsimp
  omega

end Hobbs.Ring
