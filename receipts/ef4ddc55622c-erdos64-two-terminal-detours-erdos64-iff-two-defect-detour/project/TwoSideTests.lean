import WedgeDegrees

open SimpleGraph SimpleGraph.Walk
open scoped Sym2

namespace TerminalCycles

universe u
variable {V W Z : Type u} [Finite V] [Finite W]

/-- Conditions for an individual graph with a root and a second designated
vertex. A root may have degree one when used to represent a joining edge. -/
structure TerminalSide (A : SimpleGraph V) (a x : V) : Prop where
  distinct : x ≠ a
  target : 2 ≤ valence A x
  others : ∀ v, v ≠ a → v ≠ x → 3 ≤ valence A v
  noCycle : ¬ hasPowerCycle A

variable (A : SimpleGraph V) (B : SimpleGraph W) (G : SimpleGraph Z)

/-- Identifying the roots and joining the other terminals by one edge
forces two paths whose lengths plus one form a power of two. -/
theorem one_join_sum {a x : V} {b y : W} (left : TerminalSide A a x) (right : TerminalSide B b y)
    (hub : 3 ≤ valence A a + valence B b) (small : Nat.card V + Nat.card W ≤ Nat.card Z)
    (minimal : smaller_graphs_have_cycle G) :
    ∃ k ≥ 2, ∃ (l : A.Walk a x) (r : B.Walk b y), l.IsPath ∧ r.IsPath ∧ l.length+r.length+1=2^k := by
  let yi : ExceptRoot b := ⟨y,right.distinct⟩
  let K := wedge A B a b
  let s : WedgeVertex V b := Sum.inl x
  let t : WedgeVertex V b := Sum.inr yi
  letI : Nonempty (WedgeVertex V b) := ⟨s⟩
  have diff : s ≠ t := Sum.inl_ne_inr
  have missing : ¬ K.Adj s t := wedge_terminals_nonadj A B a b x yi left.distinct
  have sz := wedge_order (V:=V) b
  have below : Nat.card (WedgeVertex V b) < Nat.card Z := by omega
  obtain ⟨ds,dt,rest⟩ := wedge_terminal_degrees A B a b x yi hub left.target right.target left.others right.others
  have yes := minimal _ (completeEdge K s t) below (completed_minimum K s t diff missing ds dt rest)
  have no : ¬ hasPowerCycle K := fun h => (wedge_cycle_from_side A B a b h).elim left.noCycle right.noCycle
  obtain ⟨k,hk,p,simple,len⟩ := path_after_completion K s t missing yes no
  obtain ⟨l,r,hl,hr,add⟩ := wedge_terminal_split A B a b x yi p simple
  exact ⟨k,hk,l,r,hl,hr,by omega⟩

/-- Identifying both pairs of corresponding terminals forces a sum of two
simple path lengths to be a power of two, even when both sides originally
contained a terminal edge (the duplicate edge is suppressed). -/
theorem zero_join_sum {a x : V} {b y : W} (left : TerminalSide A a x) (right : TerminalSide B b y)
    (hub : 4 ≤ valence A a + valence B b) (small : Nat.card V + Nat.card W ≤ Nat.card Z)
    (minimal : smaller_graphs_have_cycle G) :
    ∃ k ≥ 2, ∃ (l : A.Walk a x) (r : B.Walk b y), l.IsPath ∧ r.IsPath ∧ l.length+r.length=2^k := by
  let yi : ExceptRoot b := ⟨y,right.distinct⟩
  let K := wedge A B a b
  let s : WedgeVertex V b := Sum.inl x
  let t : WedgeVertex V b := Sum.inr yi
  have diff : s ≠ t := Sum.inl_ne_inr
  have missing : ¬ K.Adj s t := wedge_terminals_nonadj A B a b x yi left.distinct
  have sz := wedge_order (V:=V) b
  have below : Nat.card (WedgeVertex V b) < Nat.card Z := by omega
  obtain ⟨ds,dt,rest⟩ := wedge_terminal_degrees A B a b x yi (by omega) left.target right.target left.others right.others
  have no : ¬ hasPowerCycle K := fun h => (wedge_cycle_from_side A B a b h).elim left.noCycle right.noCycle
  have full (u v : WedgeVertex V b) (absent : ¬ K.Adj u v) : K.neighborSet u \ {v} = K.neighborSet u := by
    ext z
    exact ⟨fun h => h.1,fun h => ⟨h,fun eq => absent (eq ▸ h)⟩⟩
  have enough := outer_degree_ge_three K diff no (from_s := by rwa [full s t missing])
    (from_t := by rwa [full t s (fun h => missing h.symm)])
  have shared (v : WedgeVertex V b) (vs : K.Adj v s) (vt : K.Adj v t) : 4 ≤ valence K v := by
    rw [wedge_common_root A B a b x yi left.distinct v vs vt]
    exact wedge_root_four A B a b hub
  have yes := minimal _ (identify K s t) (lt_of_le_of_lt (identified_size s t) below)
    (identified_minimum_shared K s t enough rest shared)
  obtain ⟨k,hk,p,simple,len⟩ := identification_forces_dyadic_path K s t diff no yes
  obtain ⟨l,r,hl,hr,add⟩ := wedge_terminal_split A B a b x yi p simple
  exact ⟨k,hk,l,r,hl,hr,add.trans len⟩

end TerminalCycles
