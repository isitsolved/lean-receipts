
import Hobbs.Marked

/-! Canonical indexing of S cycles and deletion of a weight-two edge per cycle. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n : ℕ}

/-- Indexing by vertex set is exact: every marked cycle is induced, by
`Ring.induced_marked`. Different rotations or reversals are counted only once. -/
def Mark (G : SimpleGraph V) (w : V → V → ℕ) :=
  {S : Set V // ∃ n, ∃ Y : Ring G n, Y.mass w ≤ 16 ∧ Y.vertices = S}

noncomputable instance [Fintype V] : Fintype (Mark G w) := by
  classical
  unfold Mark
  infer_instance

namespace Mark

def ofRing {Y : Ring G n} (hy : Y.mass w ≤ 16) : Mark G w :=
  ⟨Y.vertices, n, Y, hy, rfl⟩

theorem card (hw : Weights w) (ha : Avoids G w) (S : Mark G w) :
    Nat.card S.val = 5 ∨ Nat.card S.val = 6 := by
  obtain ⟨n,Y,hy,e⟩ := S.property
  rw [← e, Y.vertex_count]
  have := short_cases hw ha Y hy
  omega

theorem has_heavy (hw : Weights w) (ha : Avoids G w) (S : Mark G w) :
    ∃ uv : V × V, uv.1 ∈ S.val ∧ uv.2 ∈ S.val ∧ G.Adj uv.1 uv.2 ∧ w uv.1 uv.2 = 2 := by
  obtain ⟨n,Y,hy,e⟩ := S.property
  have ex : ∃ i, w (Y.v i) (Y.v (nxt i)) = 2 := by
    by_contra! h
    have u (i : Fin n) := (hw.cases (Y.v i) (Y.v (nxt i))).resolve_right (h i)
    have eq : Y.mass w = n := by simp [Ring.mass, u]
    have := short_cases hw ha Y hy
    omega
  obtain ⟨i, hi⟩ := ex
  rw [← e]
  exact ⟨(Y.v i, Y.v (nxt i)), Y.vertex i, Y.vertex (nxt i), Y.adj i, hi⟩

section Finite
variable [Fintype V] [DecidableRel G.Adj]
variable (sub : ∀ v, G.degree v ≤ 3) (hw : Weights w) (ha : Avoids G w)
include sub hw ha

theorem disjoint {S T : Mark G w} (ne : S ≠ T) : Disjoint S.val T.val := by
  obtain ⟨n,Y,hy,e⟩ := S.property
  obtain ⟨m,D,hd,f⟩ := T.property
  rw [← e, ← f]
  exact (Ring.marked_disjoint sub hw ha hy hd).resolve_right
    (fun k => ne (Subtype.ext (e.symm.trans (k.trans f))))

theorem packed : 5 * Fintype.card (Mark G w) ≤ Fintype.card V := by
  classical
  let parts := fun S : Mark G w => S.val.toFinset
  have d : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Mark G w)) : Set (Mark G w)) parts := by
    intro S _ T _ e
    have h := disjoint sub hw ha e
    exact Finset.disjoint_left.mpr fun x a b => Set.disjoint_left.mp h
      (Set.mem_toFinset.mp a) (Set.mem_toFinset.mp b)
  calc
    5 * Fintype.card (Mark G w) = ∑ _ : Mark G w, 5 := by simp [Nat.mul_comm]
    _ ≤ ∑ S : Mark G w, (parts S).card := by
      apply Finset.sum_le_sum
      intro S _
      have h := card hw ha S
      rw [Nat.card_eq_fintype_card] at h
      simp only [parts, Set.toFinset_card]
      omega
    _ = (Finset.univ.biUnion parts).card := (Finset.card_biUnion d).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

end Finite
end Mark

structure Selection (G : SimpleGraph V) (w : V → V → ℕ) where
  uv : Mark G w → V × V
  valid : ∀ S, (uv S).1 ∈ S.val ∧ (uv S).2 ∈ S.val ∧
    G.Adj (uv S).1 (uv S).2 ∧ w (uv S).1 (uv S).2 = 2

theorem selection_exists (hw : Weights w) (ha : Avoids G w) : Nonempty (Selection G w) := by
  choose f h using Mark.has_heavy hw ha
  exact ⟨f,h⟩

namespace Selection
variable (D : Selection G w)

def pair (S : Mark G w) : Sym2 V := s((D.uv S).1, (D.uv S).2)

variable [Fintype V]
open scoped Classical
noncomputable def cuts : Finset (Sym2 V) := Finset.univ.image D.pair

noncomputable def result : SimpleGraph V := G.deleteEdges D.cuts

theorem cuts_mem (S : Mark G w) : D.pair S ∈ D.cuts :=
  Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩

theorem keeps (hw : Weights w) : Keeps G D.result w := by
  refine ⟨deleteEdges_le _, ?_⟩
  intro x y e h
  apply deleteEdges_adj.mpr
  refine ⟨e, ?_⟩
  intro mem
  obtain ⟨S, _, eq⟩ := Finset.mem_image.mp mem
  have u := (D.valid S).2.2.2
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b] at u
    omega
  · rw [a,b, hw.symm] at u
    omega

theorem high (hw : Weights w) (ha : Avoids G w) : High D.result w 16 := by
  intro n Y
  by_contra! small
  let Z := Y.up (D.keeps hw).sub
  let S := Mark.ofRing (Y := Z) (w := w) small
  obtain ⟨hx, hy, e, _⟩ := D.valid S
  obtain ⟨i, a⟩ := (show (D.uv S).1 ∈ Z.vertices from hx)
  obtain ⟨j, b⟩ := (show (D.uv S).2 ∈ Z.vertices from hy)
  have inC : D.result.Adj (Z.v i) (Z.v j) := by
    rw [←a, ←b] at e
    rcases Ring.induced_marked hw ha (Y := Z) small e with t | t
    · rw [t]
      exact Y.adj i
    · rw [t]
      exact Y.back i
  rw [a, b] at inC
  exact (deleteEdges_adj.mp inC).2 (D.cuts_mem S)

theorem size_count [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) :
    size D.result + Fintype.card (Mark G w) = size G := by
  classical
  have inj : Function.Injective D.pair := by
    intro S T eq
    by_contra ne
    have h := Set.disjoint_left.mp (Mark.disjoint sub hw ha ne) (D.valid S).1
    rcases Sym2.eq_iff.mp eq with ⟨a,_⟩ | ⟨a,_⟩
    · rw [a] at h
      exact h (D.valid T).1
    · rw [a] at h
      exact h (D.valid T).2.1
  have eq : D.cuts.card = Fintype.card (Mark G w) := by
    rw [cuts, Finset.card_image_of_injective _ inj, Finset.card_univ]
  have subc : D.cuts ⊆ G.edgeFinset := by
    intro e h
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp h
    exact mem_edgeFinset.mpr (D.valid S).2.2.1
  rw [size_eq, size_eq, result, edgeFinset_deleteEdges, ← eq]
  exact Finset.card_sdiff_add_card_eq_card subc

end Selection
end Hobbs
