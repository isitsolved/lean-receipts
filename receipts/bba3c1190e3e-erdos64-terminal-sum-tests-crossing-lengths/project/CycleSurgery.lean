import TerminalCycles

open scoped Sym2
open SimpleGraph SimpleGraph.Walk

namespace TerminalCycles

variable {V : Type*} {G : SimpleGraph V}

theorem cycle_swap {u v : V} (p : G.Walk u v) (q : G.Walk v u)
    (h : (p.append q).IsCycle) : (q.append p).IsCycle := by
  have lower := h.three_le_length
  rw [isCycle_def, isTrail_def, edges_append, tail_support_append] at h ⊢
  refine ⟨List.perm_append_comm.nodup_iff.mp h.1, ?_,
          List.perm_append_comm.nodup_iff.mp h.2.2⟩
  intro bad
  have zero : (q.append p).length = 0 := by rw [bad]; rfl
  simp only [length_append] at lower zero
  omega

/-- Split any walk at a named undirected edge, in one of its two orientations. -/
theorem split_at_edge {u v a b : V} (p : G.Walk u v) (hm : s(a,b) ∈ p.edges) :
    (∃ (l : G.Walk u a) (e : G.Adj a b) (r : G.Walk b v), p = l.append (cons e r)) ∨
    (∃ (l : G.Walk u b) (e : G.Adj b a) (r : G.Walk a v), p = l.append (cons e r)) := by
  induction p with
  | nil => simp at hm
  | @cons u w v e p ih =>
    rw [edges_cons, List.mem_cons] at hm
    rcases hm with he | ht
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨nil,e,p,rfl⟩
      · exact Or.inr ⟨nil,e,p,rfl⟩
    · rcases ih ht with ⟨l,f,r,rfl⟩ | ⟨l,f,r,rfl⟩
      · exact Or.inl ⟨cons e l,f,r,rfl⟩
      · exact Or.inr ⟨cons e l,f,r,rfl⟩

theorem path_from_split_cycle {u a b : V} (left : G.Walk u a)
    (edge : G.Adj a b) (right : G.Walk b u)
    (c : (left.append (cons edge right)).IsCycle) {k : ℕ}
    (size : (left.append (cons edge right)).length = 2^k) :
    ∃ p : (G.deleteEdges {s(a,b)}).Walk b a, p.IsPath ∧ p.length+1 = 2^k := by
  have rotated := cycle_swap left (cons edge right) c
  apply open_dyadic_cycle edge (right.append left)
  · exact rotated
  · simp only [length_append, length_cons] at size ⊢
    omega

/-- A power-of-two cycle through a designated edge gives a Mersenne-length
simple terminal path after deleting that edge. The cycle may start anywhere. -/
theorem delete_edge_from_cycle {u a b : V} (c : G.Walk u u) (simple : c.IsCycle)
    (edge : s(a,b) ∈ c.edges) {k : ℕ} (size : c.length=2^k) :
    ∃ p : (G.deleteEdges {s(a,b)}).Walk a b, p.IsPath ∧ p.length+1=2^k := by
  rcases split_at_edge c edge with ⟨l,e,r,rfl⟩ | ⟨l,e,r,rfl⟩
  · obtain ⟨p,hp,len⟩ := path_from_split_cycle l e r simple size
    exact ⟨p.reverse,hp.reverse,by simpa using len⟩
  · rw [show s(a,b) = s(b,a) from Sym2.eq_swap]
    exact path_from_split_cycle l e r simple size


/-- The conclusion of the original Erdős 64 statement for a single graph. -/
def hasPowerCycle (H : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (u : V) (w : H.Walk u u), k ≥ 2 ∧ w.IsCycle ∧ w.length = 2^k

/-- If deletion of one edge destroys all dyadic cycles, its former endpoints
are joined in the deletion by a simple path one edge short of a power of two. -/
theorem critical_edge_forces_path (G : SimpleGraph V) (a b : V)
    (exists_cycle : hasPowerCycle G)
    (absent : ¬ hasPowerCycle (G.deleteEdges {s(a,b)})) :
    ∃ k ≥ 2, ∃ p : (G.deleteEdges {s(a,b)}).Walk a b, p.IsPath ∧ p.length+1 = 2^k := by
  obtain ⟨k,u,c,hk,cycle,size⟩ := exists_cycle
  have used : s(a,b) ∈ c.edges := by
    by_contra avoided
    apply absent
    refine ⟨k,u,c.toDeleteEdge s(a,b) avoided,hk,cycle.transfer _,?_⟩
    simpa only [toDeleteEdge,toDeleteEdges,length_transfer] using size
  exact ⟨k,hk,delete_edge_from_cycle c cycle used size⟩

end TerminalCycles
