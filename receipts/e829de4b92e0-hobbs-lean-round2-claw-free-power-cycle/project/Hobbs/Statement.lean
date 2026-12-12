
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-! The statement and the first obstruction, in terms of mathlib simple cycles. -/

open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u}

def HasLength (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = n

def HasPowerCycle (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasLength G (2 ^ k)

def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ {v a b c}, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

def Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → ClawFree G → HasPowerCycle G

/-- Four-cycle exclusion expressed without walks. -/
def NoFour (G : SimpleGraph V) : Prop :=
  ∀ {a b c d}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

variable {G : SimpleGraph V}

theorem noFour (h : ¬HasPowerCycle G) : NoFour G := by
  intro a b c d ab bc cd da
  by_cases e : a = c
  · exact Or.inl e
  by_cases f : b = d
  · exact Or.inr f
  exfalso
  refine h ⟨2, by decide, a, .cons ab (.cons bc (.cons cd (.cons da .nil))), ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by simp⟩
  simp only [Walk.tail_cons]
  apply Walk.IsPath.mk'
  simp [bc.ne, f, ab.ne', cd.ne, Ne.symm e, da.ne]

/-- Distinct vertices have at most one common neighbor. -/
theorem NoFour.unique {x y z w : V} (h : NoFour G)
    (hne : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (xw : G.Adj x w) (yw : G.Adj y w) : z = w :=
  (h xz yz.symm yw xw.symm).resolve_left hne

end Hobbs


