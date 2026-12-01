import TwoTerminals
import OddCycles

namespace TerminalCycles.RootedBlock
open SimpleGraph SimpleGraph.Walk
universe u
variable {V W : Type u}

/-- The two guaranteed paths of opposite parity force an odd simple cycle in the remaining graph. -/
theorem odd_cycle_of_lengths {B : SimpleGraph V} {x y : V}
    (evenPath : ∃ i ≥ 2, ∃ p : B.Walk x y, p.IsPath ∧ p.length=2^i)
    (oddPath : ∃ j ≥ 2, ∃ p : B.Walk x y, p.IsPath ∧ p.length+1=2^j) :
    ∃ (v : V) (w : B.Walk v v), w.IsCycle ∧ w.length % 2 = 1 := by
  classical
  by_contra no
  have even : ∀ (v : V) (w : B.Walk v v), w.IsCycle → w.length % 2 = 0 := by
    intro v w hw
    have bad : w.length % 2 ≠ 1 := fun h => no ⟨v,w,hw,h⟩
    omega
  obtain ⟨i,hi,p,_,hp⟩ := evenPath
  obtain ⟨j,hj,q,_,hq⟩ := oddPath
  let loop := p.append q.reverse
  have erased : loop.bypass = nil := (isPath_iff_eq_nil _).mp loop.bypass_isPath
  have parity := bypass_parity even loop
  rw [erased] at parity
  simp only [loop,length_nil,length_append,length_reverse] at parity
  have ei := dyadic_mod_two hi
  have ej := dyadic_mod_two hj
  omega

private theorem fresh {R : SimpleGraph V} {G : SimpleGraph W} (f : R ↪g G) {a b : V} {z : W}
    (outside : ∀ v, f v ≠ z) (p : R.Walk a b) : z ∉ (p.map f.toHom).support := by
  rw [Walk.support_map,List.mem_map]
  rintro ⟨v,_,eq⟩
  exact outside v eq

/-- Fixed outside paths of lengths three and four give both forbidden translates. -/
theorem triangle_closures {R : SimpleGraph V} {G : SimpleGraph W} (f : R ↪g G)
    {x y : V} {s t c : W} (st : G.Adj s t) (cs : G.Adj c s) (ct : G.Adj c t)
    (sx : G.Adj s (f x)) (yt : G.Adj (f y) t)
    (os : ∀ v, f v ≠ s) (ot : ∀ v, f v ≠ t) (oc : ∀ v, f v ≠ c)
    (absent : ¬ hasPowerCycle G) (p : R.Walk x y) (hp : p.IsPath) :
    (∃ q : G.Walk s t, q.IsPath ∧ q.length = p.length+2) ∧
    (∀ k ≥ 2, p.length+3 ≠ 2^k ∧ p.length+4 ≠ 2^k) := by
  let q := p.map f.toHom
  have simpQ : q.IsPath := map_isPath_of_injective (f:=f.toHom) f.injective hp
  have hs : s ∉ q.support := fresh f os p
  have ht : t ∉ q.support := fresh f ot p
  have hc : c ∉ q.support := fresh f oc p
  let r := cons sx (q.concat yt)
  have simple : r.IsPath := open_internal q simpQ st.ne hs ht sx yt
  have sz : r.length = p.length+2 := by simp [r,q,Nat.add_assoc]
  refine ⟨⟨r,simple,sz⟩,?_⟩
  intro k hk
  constructor
  · intro len
    have outside : s ∉ (q.concat yt).support := by simpa [support_concat,st.ne] using hs
    have cyc := close_internal (q.concat yt) (simpQ.concat ht yt) (ot x) outside sx st.symm
    exact absent ⟨k,s,_,hk,cyc,by simpa [q,Nat.add_assoc] using len⟩
  · intro len
    have outside : c ∉ r.support := by simpa [r,support_concat,cs.ne,ct.ne] using hc
    have cyc := close_internal r simple st.ne outside cs ct.symm
    exact absent ⟨k,c,_,hk,cyc,by simpa [sz,Nat.add_assoc] using len⟩

/-- The order bound at a dyadic threshold improves upon a path's trivial distance bound. -/
theorem distance_at_power_order [Fintype V] {B : SimpleGraph V} {x y : V} {m : ℕ}
    (ord : Fintype.card V = 2^(m+1))
    (h : ∃ i ≥ 2, ∃ p : B.Walk x y, p.IsPath ∧ p.length=2^i) : B.dist x y ≤ 2^m := by
  obtain ⟨i,_,p,hp,len⟩ := h
  have cap := hp.length_lt
  have l : i ≤ m := by
    by_contra! contra
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ i by omega)
    omega
  exact (SimpleGraph.dist_le p).trans (len ▸ (Nat.pow_le_pow_right (by decide) l))

#print axioms odd_cycle_of_lengths
#print axioms triangle_closures
#print axioms distance_at_power_order
end TerminalCycles.RootedBlock
