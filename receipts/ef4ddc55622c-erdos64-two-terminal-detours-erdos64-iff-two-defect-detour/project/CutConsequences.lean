import TwoCopy
import OddCycles

open SimpleGraph SimpleGraph.Walk

namespace TerminalCycles

universe u
variable {V W Z : Type u} [Finite V] [Finite W]

/-- The arithmetic and odd-cycle conclusions of iis:2611.00573 now follow
from the structural hypotheses, with no sum test assumed. -/
theorem cut_side_conclusions (A : SimpleGraph V) (G : SimpleGraph Z)
    (f : A ↪g G) {a x : V} (ne : x ≠ a) (da : 2 ≤ valence A a) (dx : 2 ≤ valence A x)
    (rest : ∀ v, v ≠ a → v ≠ x → 3 ≤ valence A v) (balanced : Nat.card Z=2*Nat.card V+1)
    (absent : ¬ hasPowerCycle G) (minimal : smaller_graphs_have_cycle G) :
    sumTests (lengths A a x) ∧ (∃ v, ∃ p : A.Walk v v, p.IsCycle ∧ p.length % 2 = 1) ∧
      ∀ r : Fin 3, ¬ ∀ i ∈ lengths A a x, i % 3 = r.val := by
  have tests := cut_side_sum_tests A G f ne da dx rest balanced absent minimal
  exact ⟨tests,odd_cycle_of_sum_tests tests, no_constant_residue _ tests⟩

/-- The two original sides provide two vertex-disjoint odd simple cycles
in the ambient graph. Their disjointness is about the support after embedding. -/
theorem cut_disjoint_odd_cycles (A : SimpleGraph V) (B : SimpleGraph W) (G : SimpleGraph Z)
    (f : A ↪g G) (g : B ↪g G) (apart : ∀ v w, f v ≠ g w)
    {a x : V} {b y : W} (left : TerminalSide A a x) (right : TerminalSide B b y)
    (da : 2 ≤ valence A a) (db : 2 ≤ valence B b)
    (balanceA : Nat.card Z=2*Nat.card V+1) (balanceB : Nat.card Z=2*Nat.card W+1)
    (minimal : smaller_graphs_have_cycle G) :
    ∃ (v w : Z) (p : G.Walk v v) (q : G.Walk w w), p.IsCycle ∧ q.IsCycle ∧
      p.length%2=1 ∧ q.length%2=1 ∧ ∀ z ∈ p.support, z ∉ q.support := by
  have testA : sumTests (lengths A a x) := mixed_sum_tests A A G left left da da (by omega) minimal
  have testB : sumTests (lengths B b y) := mixed_sum_tests B B G right right db db (by omega) minimal
  obtain ⟨v,p,hp,pos⟩ := odd_cycle_of_sum_tests testA
  obtain ⟨w,q,hq,odd⟩ := odd_cycle_of_sum_tests testB
  refine ⟨f v,g w,p.map f.toHom,q.map g.toHom,hp.map f.injective,hq.map g.injective,by simpa using pos,by simpa using odd,?_⟩
  intro z h1 h2
  rw [Walk.support_map,List.mem_map] at h1 h2
  obtain ⟨i,_,hi⟩ := h1
  obtain ⟨j,_,hj⟩ := h2
  exact apart i j (hi.trans hj.symm)

end TerminalCycles
