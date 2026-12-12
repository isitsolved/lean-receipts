
import Hobbs.Intervals

/-! Deleting only weight-two edges. Bounds refer to the actual underlying graph. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G H J : SimpleGraph V} {w : V → V → ℕ} {p n : ℕ}

/-- The weighted girth is strictly above the given threshold, including for forests. -/
def High (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) : Prop :=
  ∀ ⦃n⦄ (Y : Ring G n), p < Y.mass w

structure Keeps (G H : SimpleGraph V) (w : V → V → ℕ) : Prop where
  sub : H ≤ G
  unit : ∀ {x y}, G.Adj x y → w x y = 1 → H.Adj x y

def Ring.up (Y : Ring H n) (sub : H ≤ G) : Ring G n :=
  ⟨Y.three, Y.v, Y.inj, fun i => sub (Y.adj i)⟩

namespace Keeps

theorem refl (G : SimpleGraph V) (w : V → V → ℕ) : Keeps G G w :=
  ⟨le_rfl, fun e _ => e⟩

theorem trans (a : Keeps G H w) (b : Keeps H J w) : Keeps G J w :=
  ⟨b.sub.trans a.sub, fun e hw => b.unit (a.unit e hw) hw⟩

theorem chords (a : Keeps G H w) (Y : Ring H n) :
    (Y.up a.sub).chords w = Y.chords w := by
  ext ⟨i, j⟩
  rw [Ring.mem_chords, Ring.mem_chords]
  constructor
  · rintro ⟨h, e, f, g, k⟩
    exact ⟨h, e, f, a.unit g k, k⟩
  · rintro ⟨h, e, f, g, k⟩
    exact ⟨h, e, f, a.sub g, k⟩

theorem avoids (a : Keeps G H w) (b : Avoids G w) : Avoids H w := by
  intro n Y k hk lo
  have h := b (Y.up a.sub) k hk lo
  rw [a.chords] at h
  exact h

theorem high (a : Keeps G H w) (b : High G w p) : High H w p :=
  fun _ Y => b (Y.up a.sub)

end Keeps

/-- The spanning subgraph consisting of all unit edges. -/
def units (G : SimpleGraph V) (hw : Weights w) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ w x y = 1
  symm := ⟨fun x y h => ⟨h.1.symm, (hw.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem keeps_units (G : SimpleGraph V) (hw : Weights w) : Keeps G (units G hw) w :=
  ⟨fun _ _ h => h.1, fun h e => ⟨h, e⟩⟩

theorem keeps_iff (hw : Weights w) : Keeps G H w ↔ H ≤ G ∧ units G hw ≤ H :=
  ⟨fun h => ⟨h.sub, fun _ _ e => h.unit e.1 e.2⟩,
   fun ⟨h, e⟩ => ⟨h, fun a b => e ⟨a,b⟩⟩⟩

noncomputable def size (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

section Finite
variable [Fintype V]

omit [Fintype V] in
theorem size_eq (G : SimpleGraph V) [Fintype G.edgeSet] :
    size G = G.edgeFinset.card := by rw [size, Nat.card_eq_fintype_card, card_edgeSet]

theorem size_mono (h : H ≤ G) : size H ≤ size G := by
  classical
  rw [size_eq, size_eq]
  exact Finset.card_le_card (edgeFinset_mono h)

theorem cubic_size [DecidableRel G.Adj] (h : ∀ v, G.degree v = 3) :
    2 * size G = 3 * Fintype.card V := by
  classical
  rw [size_eq, ← G.sum_degrees_eq_twice_card_edges]
  simp [h, Nat.mul_comm]

theorem forest_size [Nonempty V] (h : G.IsAcyclic) : size G < Fintype.card V := by
  classical
  obtain ⟨F, sub, _, ht⟩ :=
    (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top h
  have hm := size_mono sub
  rw [size_eq F] at hm
  have := ht.card_edgeFinset
  omega

theorem high_acyclic (hw : Weights w) (h : High G w p)
    (hp : 2 * Fintype.card V ≤ p) : G.IsAcyclic := by
  intro v c hc
  let Y := Ring.ofWalk hc
  have := Y.card_le
  have := (Y.mass_bounds w hw).2
  have := h Y
  omega

/-- Acyclicity of the unit subgraph is sufficient to extend it to a
spanning tree in any connected subgraph under consideration. -/
theorem spanning (hw : Weights w) (h : (units G hw).IsAcyclic) (hc : G.Connected) :
    ∃ T, Keeps G T w ∧ T.IsTree ∧ size T + 1 = Fintype.card V := by
  classical
  obtain ⟨T, h₁, h₂, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic (keeps_units G hw).sub h
  exact ⟨T, (keeps_iff hw).mpr ⟨h₂, h₁⟩, ht, by rw [size_eq, ht.card_edgeFinset]⟩

end Finite
end Hobbs
