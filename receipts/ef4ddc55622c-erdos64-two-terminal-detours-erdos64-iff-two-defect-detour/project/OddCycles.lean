import TerminalCycles

open SimpleGraph SimpleGraph.Walk
open scoped Sym2

namespace TerminalCycles

variable {V : Type*} {G : SimpleGraph V} {s t : V}

private theorem terminal_edge_length {u v : V} (e : G.Adj u v) (p : G.Walk v u)
    (simple : p.IsPath) (mem : s(u,v) ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => simp at mem
  | @cons _ w _ a q =>
    obtain ⟨hq,fresh⟩ := (cons_isPath_iff _ _).mp simple
    simp only [edges_cons,List.mem_cons] at mem
    rcases mem with eq | inside
    · rcases Sym2.eq_iff.mp eq with ⟨same,_⟩ | ⟨same,_⟩
      · exact (e.ne same).elim
      · subst w
        rw [(isPath_iff_eq_nil q).mp hq]
        rfl
    · exact (fresh (q.snd_mem_support_of_mem_edges inside)).elim

/-- When all simple cycles are even, loop erasure preserves walk parity. -/
private theorem bypass_parity [DecidableEq V]
    (even : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length % 2 = 0)
    {u v : V} (p : G.Walk u v) : p.bypass.length % 2 = p.length % 2 := by
  induction p with
  | nil => rfl
  | @cons u w v e p ih =>
    rw [Walk.bypass]
    split_ifs with hs
    · let q := p.bypass.takeUntil u hs
      let r := p.bypass.dropUntil u hs
      have split : q.length + r.length = p.bypass.length := by
        rw [← length_append]; exact congrArg Walk.length (take_spec p.bypass hs)
      have simple : q.IsPath := p.bypass_isPath.takeUntil hs
      have first : (q.length + 1) % 2 = 0 := by
        by_cases hit : s(u,w) ∈ q.edges
        · rw [terminal_edge_length e q simple hit]
        · exact even u (cons e q) ((cons_isCycle_iff q e).mpr ⟨simple,hit⟩)
      change r.length % 2 = (p.length+1) % 2
      omega
    · simp only [length_cons]; omega

/-- The odd-cycle conclusion of iis:2611.00573, from its two-path test. -/
theorem odd_cycle_of_sum_tests (h : sumTests (lengths G s t)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length % 2 = 1 := by
  classical
  by_contra missing
  have even : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length % 2 = 0 := by
    intro u w hw
    have no : w.length % 2 ≠ 1 := fun bad => missing ⟨u,w,hw,bad⟩
    omega
  obtain ⟨a, ⟨p,_,rfl⟩, b, ⟨q,_,rfl⟩, k, hk, total⟩ := h 1 (by decide)
  let loop := p.append q.reverse
  have erased : loop.bypass = nil := (isPath_iff_eq_nil _).mp loop.bypass_isPath
  have par := bypass_parity even loop
  rw [erased] at par
  simp only [loop,length_nil,length_append,length_reverse] at par
  have powEven := dyadic_mod_two hk
  omega

end TerminalCycles
