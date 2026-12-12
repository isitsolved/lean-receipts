import Hobbs.R2.VerifiedLast

/-! # A power-of-two cycle in every nonempty finite claw-free graph
of minimum degree at least three

The first statement uses the definitions in Hobbs.Statement.
The second exposes the hypotheses, simple-cycle predicate and length
directly and does not require decidability of adjacency from the caller. -/
open SimpleGraph
namespace Hobbs
universe u

theorem hobbs : Statement.{u} :=
  Local.of_assembly Line.assemble

theorem claw_free_power_cycle {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (degree : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (free : ∀ {v a b c}, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (v : V) (W : G.Walk v v), W.IsCycle ∧ W.length = 2^k := by
  classical
  let _ := Fintype.ofFinite V
  have lower (v : V) : 3 ≤ G.degree v := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact degree v
  exact hobbs V G lower free

#check @claw_free_power_cycle
#print axioms hobbs
#print axioms claw_free_power_cycle

end Hobbs
