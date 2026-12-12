
import Hobbs.SecondGap

/-! Actual cuts of cycle supports. The support retains isolated vertices. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G C F H : SimpleGraph V} {w : V → V → ℕ} {p n : ℕ}

theorem forest_no_ring (h : G.IsAcyclic) (Y : Ring G n) : False := by
  obtain ⟨_, c, hc, _⟩ := Y.hasLength
  exact h c hc

theorem forest_mono (sub : H ≤ G) (h : G.IsAcyclic) : H.IsAcyclic := by
  intro v c hc
  exact forest_no_ring h ((Ring.ofWalk hc).up sub)

theorem forest_units_subgraph (sub : C ≤ G) (hw : Weights w) (ha : Avoids G w) :
    (units C hw).IsAcyclic :=
  forest_mono (show units C hw ≤ units G hw from fun _ _ e => ⟨sub e.1, e.2⟩)
    (unit_forest hw ha)

/-- The spanning edge union of all rings of mass at most p. -/
def shortPart (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) : SimpleGraph V where
  Adj x y := ∃ (n : ℕ) (Y : Ring G n) (i : Fin n), Y.mass w ≤ p ∧
    ((Y.v i = x ∧ Y.v (nxt i) = y) ∨ (Y.v i = y ∧ Y.v (nxt i) = x))
  symm := ⟨by
    rintro x y ⟨n,Y,i,h,e⟩
    exact ⟨n,Y,i,h,e.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨n,Y,i,_,⟨rfl,e⟩ | ⟨rfl,e⟩⟩
    all_goals exact (Y.adj i).ne e.symm⟩

theorem shortPart_le (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) :
    shortPart G w p ≤ G := by
  rintro x y ⟨n,Y,i,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact Y.adj i
  · exact (Y.adj i).symm

theorem short_edge {Y : Ring G n} (h : Y.mass w ≤ p) (i : Fin n) :
    (shortPart G w p).Adj (Y.v i) (Y.v (nxt i)) :=
  ⟨n, Y, i, h, .inl ⟨rfl,rfl⟩⟩

/-- A spanning forest obtained by extending the unit edges of the given part. -/
structure Spans (C F : SimpleGraph V) (w : V → V → ℕ) : Prop where
  keeps : Keeps C F w
  forest : F.IsAcyclic
  reaches : F.Reachable = C.Reachable

theorem exists_spans (sub : C ≤ G) (hw : Weights w) (ha : Avoids G w) :
    ∃ F, Spans C F w := by
  obtain ⟨F,a,b,c,d⟩ := C.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
    (keeps_units C hw).sub (forest_units_subgraph sub hw ha)
  exact ⟨F, (keeps_iff hw).mpr ⟨b,a⟩, c, d⟩

/-- Replace C by F, leaving all edges outside C unchanged. -/
def replace (G C F : SimpleGraph V) : SimpleGraph V := G \ (C \ F)

theorem replace_keeps (h : Keeps C F w) : Keeps G (replace G C F) w := by
  refine ⟨sdiff_le, fun e u => ⟨e, ?_⟩⟩
  exact fun bad => bad.2 (h.unit bad.1 u)

theorem replace_high (h : F.IsAcyclic) (cover : shortPart G w p ≤ C) :
    High (replace G C F) w p := by
  intro n Y
  by_contra! low
  let Z := Y.up (show replace G C F ≤ G from sdiff_le)
  have all (i : Fin n) : F.Adj (Y.v i) (Y.v (nxt i)) := by
    have e : C.Adj (Y.v i) (Y.v (nxt i)) :=
      cover (short_edge (Y := Z) low i)
    by_contra a
    exact (Y.adj i).2 ⟨e,a⟩
  exact forest_no_ring h (show Ring F n from ⟨Y.three,Y.v,Y.inj,all⟩)

section Finite
variable [Fintype V]

theorem size_sdiff (sub : H ≤ G) : size (G \ H) + size H = size G := by
  classical
  rw [size_eq, size_eq, size_eq]
  have h : (G \ H).edgeFinset = G.edgeFinset \ H.edgeFinset := by
    ext e
    simp
  rw [h]
  exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono sub)

theorem replace_size (sub : C ≤ G) (h : F ≤ C) :
    size (replace G C F) + (size C - size F) = size G := by
  have e := size_sdiff (show C \ F ≤ G from sdiff_le.trans sub)
  have d := size_sdiff h
  unfold replace
  omega

/-- In particular this is the exact deletion count, with no requirement
on the number of connected components of the cycle support. -/
theorem actual_layer (s : Spans (shortPart G w p) F w) :
    ∃ H : SimpleGraph V, Keeps G H w ∧ High H w p ∧
      size H + (size (shortPart G w p) - size F) = size G := by
  exact ⟨_, replace_keeps s.keeps, replace_high s.forest le_rfl,
    replace_size (shortPart_le G w p) s.keeps.sub⟩

end Finite
end Hobbs
