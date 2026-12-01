import CompetitorDegrees

open SimpleGraph SimpleGraph.Walk
open scoped Sym2

namespace TerminalCycles

universe u
variable {V W : Type u}

/-- The full open problem, with the finiteness, adjacency-decision and minimum
degree conventions in FormalConjectures/ErdosProblems/64.lean. -/
def erdos64Statement : Prop :=
  ∀ (T : Type u) (K : SimpleGraph T) [Fintype T] [DecidableRel K.Adj],
    K.minDegree ≥ 3 → hasPowerCycle K

/-- Order minimality among nonempty finite graphs, all of whose degrees
are at least three. Lexicographic minimality by order and size implies this. -/
def smaller_graphs_have_cycle (_G : SimpleGraph W) : Prop :=
  ∀ (T : Type u) [Finite T] [Nonempty T] (K : SimpleGraph T),
    Nat.card T < Nat.card W → (∀ v, 3 ≤ valence K v) → hasPowerCycle K

private theorem absent_below {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G)
    (absent : ¬ hasPowerCycle G) : ¬ hasPowerCycle H := by
  rintro ⟨k,v,p,hk,c,sz⟩
  apply absent
  exact ⟨k,f v,p.map f.toHom,hk,c.map f.injective,(length_map _ _).trans sz⟩

/-- Appending the two incidences of c closes every simple terminal path. -/
theorem forbidden_plus_two {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) {c : W} {s t : V} (different : s ≠ t)
    (outside : ∀ v, f v ≠ c) (cs : G.Adj c (f s)) (ct : G.Adj c (f t))
    (absent : ¬ hasPowerCycle G) (p : H.Walk s t) (simple : p.IsPath) :
    ∀ k ≥ 2, p.length+2 ≠ 2^k := by
  intro k hk he
  let q := p.map f.toHom
  have fresh : c ∉ q.support := by
    intro in_q
    change c ∈ (p.map f.toHom).support at in_q
    rw [Walk.support_map, List.mem_map] at in_q
    obtain ⟨v,_,eq⟩ := in_q
    exact outside v eq
  have good := map_isPath_of_injective (f:=f.toHom) f.injective simple
  have cycle := close_internal q good (fun e => different (f.injective e)) fresh cs ct.symm
  apply absent
  exact ⟨k,c,_,hk,cycle,by simpa [q,Nat.add_assoc] using he⟩

/-- The nonadjacent-terminal conclusion under the single-side conditions
provided by Ducoffe and Dumitru's Theorem 2.3. -/
theorem cut_side_paths [Finite V] [Finite W] (H : SimpleGraph V) (G : SimpleGraph W)
    (f : H ↪g G) (s t : V) (c : W)
    (different : s ≠ t) (missing : ¬ H.Adj s t)
    (outside : ∀ v, f v ≠ c) (cs : G.Adj c (f s)) (ct : G.Adj c (f t))
    (smaller : Nat.card V < Nat.card W)
    (ds : 2 ≤ valence H s) (dt : 2 ≤ valence H t)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence H v)
    (absent : ¬ hasPowerCycle G) (minimal : smaller_graphs_have_cycle G) :
    (∃ i ≥ 2, ∃ p : H.Walk s t, p.IsPath ∧ p.length = 2^i) ∧
    (∃ j ≥ 2, ∃ p : H.Walk s t, p.IsPath ∧ p.length+1 = 2^j) ∧
    (∀ p : H.Walk s t, p.IsPath → ∀ k ≥ 2, p.length+2 ≠ 2^k) := by
  classical
  letI : Nonempty V := ⟨s⟩
  have forbidden := forbidden_plus_two f different outside cs ct absent
  have disj : ∀ v, H.Adj v s → H.Adj v t → False := by
    intro v vs vt
    let p : H.Walk s t := cons vs.symm (cons vt nil)
    have simple : p.IsPath := by
      simp [p,cons_isPath_iff,vs.ne.symm,different,vt.ne]
    exact forbidden p simple 2 (by decide) (by rfl)
  have no_old := absent_below f absent
  have yes_merged := minimal _ (identify H s t)
    (lt_of_le_of_lt (identified_size s t) smaller) (identified_minimum H s t missing disj ds dt rest)
  have yes_added := minimal _ (completeEdge H s t) smaller
    (completed_minimum H s t different missing ds dt rest)
  have no_deleted : ¬ hasPowerCycle ((completeEdge H s t).deleteEdges {s(s,t)}) := by
    rwa [delete_completed H s t missing]
  obtain ⟨j,hj,proof⟩ := critical_edge_forces_path (completeEdge H s t) s t yes_added no_deleted
  rw [delete_completed H s t missing] at proof
  exact ⟨identification_forces_dyadic_path H s t different no_old yes_merged, ⟨j,hj,proof⟩, forbidden⟩

/-- Applying the balanced-cut order identity from Theorem 2.3 gives an
ambient bound from the one-less-than-a-power path in `cut_side_paths`. -/
theorem balanced_order_of_dyadic_distance [Finite V] [Finite W]
    (H : SimpleGraph V) (s t : V) {i : ℕ} (dyadic : H.dist s t = 2^i)
    (balanced : Nat.card W = 2 * Nat.card V + 1)
    (path : ∃ j ≥ 2, ∃ p : H.Walk s t, p.IsPath ∧ p.length+1 = 2^j) :
    2 * H.dist s t ≤ Nat.card V ∧ 4 * H.dist s t + 1 ≤ Nat.card W := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨j,_,p,hp,len⟩ := path
  have side := order_of_dyadic_distance dyadic p hp len
  rw [← Nat.card_eq_fintype_card] at side
  exact ⟨side, by omega⟩

end TerminalCycles
