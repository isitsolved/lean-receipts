import Hobbs.R2.VerifiedMiddle
import HobbsExact.Estimates
import Hobbs.Rings
import Hobbs.ShortForest
import Hobbs.R2.Word
import Hobbs.Middle
import Hobbs.R2.HRead
import Hobbs.R2.WTable
import Hobbs.R2.HAssign
import Hobbs.R2.HVerified
import Hobbs.R2.WCheck
import Hobbs.R2.WData0
import Hobbs.R2.WData1
import Hobbs.R2.WData2
import Hobbs.R2.WData3
import Hobbs.R2.WData4
import Hobbs.R2.WData5
import Hobbs.R2.WData6

set_option Elab.async false

-- Hobbs.R2.DBlocks
section FileDBlocks
/-! Weighted cyclic concatenation. Each block includes its initial vertex
for the disjointness check and omits its terminal vertex. -/

open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k : ℕ} {a b c d : V}

theorem route_copy (w : V → V → ℕ) (P : G.Walk a b) (h : a = c) (g : b = d) :
    route w (P.copy h g) = route w P := by subst c; subst d; rfl

theorem route_cons (w : V → V → ℕ) (P : G.Walk b c) (h : G.Adj a b) :
    route w (Walk.cons h P) = w a b + route w P := by
  rw [route_darts,Walk.darts_cons,List.map_cons,List.sum_cons,route_darts]

theorem route_cycle {P : G.Walk a a} (h : P.IsCycle) (w : V → V → ℕ) :
    (Ring.ofWalk h).mass w = route w P := by
  unfold Ring.mass route
  apply Finset.sum_congr rfl
  intro i _
  change w (P.getVert i.val) (P.getVert (nxt i).val) = _
  rw [val_nxt]
  split
  · rfl
  · rename_i h'
    rw [P.getVert_of_length_le (show P.length ≤ i.val+1 by omega)]
    simp

theorem Chain.realize (A : Chain G n) (w : V → V → ℕ) :
    ∃ P : G.Walk A.start A.finish, P.IsPath ∧ P.length = n ∧ route w P = A.cost w ∧
      ∀ x ∈ P.support, ∃ i, x = A.v i := by
  induction n with
  | zero =>
    have e : A.start = A.finish := rfl
    let P := (Walk.nil : G.Walk A.start A.start).copy rfl e
    refine ⟨P,by simp [P, Walk.isPath_def],by simp [P],?_,?_⟩
    · rw [route_copy,route_darts]
      simp [cost]
    intro x hx
    simp [P] at hx
    exact ⟨0,hx⟩
  | succ n ih =>
    obtain ⟨P,hp,len,val,mem⟩ := ih A.tail
    have e : G.Adj A.start A.tail.start := A.adj 0
    rw [show A.finish = A.tail.finish from rfl]
    refine ⟨Walk.cons e P,?_,by rw [Walk.length_cons,len],?_,?_⟩
    · refine (Walk.cons_isPath_iff ..).mpr ⟨hp,?_⟩
      intro h
      obtain ⟨i,g⟩ := mem _ h
      have u : (0 : Fin (n+1+1)) = i.succ := A.inj g
      simpa using congrArg Fin.val u
    · rw [route_cons,val,cost_tail]
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨0,h⟩
    obtain ⟨i,g⟩ := mem _ h
    exact ⟨i.succ,g⟩

theorem drop_mem {P : G.Walk a b} (h : P.IsPath) {x} (hx : x ∈ P.support.dropLast) :
    x ∈ P.support ∧ x ≠ b := by
  have hd := h.support_nodup
  rw [← P.dropLast_support_concat,List.nodup_append'] at hd
  exact ⟨by rw [← P.dropLast_support_concat]; exact List.mem_append_left _ hx,
    fun e => hd.2.2 hx (List.mem_singleton.mpr e)⟩

private theorem weighted_prefix (hn : 0 < n) (v : Fin n → V)
    (P : ∀ i, G.Walk (v i) (v (nxt i))) (w : V → V → ℕ)
    (nd : ∀ i, (P i).support.dropLast.Nodup)
    (dis : ∀ i j, i ≠ j → ∀ x ∈ (P i).support.dropLast, x ∉ (P j).support.dropLast)
    (k : ℕ) (hk : k ≤ n) :
    ∃ Q : G.Walk (v (wrap hn 0)) (v (wrap hn k)),
      Q.support.dropLast.Nodup ∧
      (∀ x ∈ Q.support.dropLast, ∃ i : Fin n, i.val < k ∧ x ∈ (P i).support.dropLast) ∧
      Q.length = (∑ i : Fin n with i.val < k, (P i).length) ∧
      route w Q = ∑ i : Fin n with i.val < k, route w (P i) := by
  induction k with
  | zero => exact ⟨.nil, by simp, by simp, by simp, by rw [route_darts]; simp⟩
  | succ k ih =>
    obtain ⟨Q,simple,mem,len,val⟩ := ih (by omega)
    let j : Fin n := ⟨k,hk⟩
    have e : wrap hn k = j := dif_pos (show k < n from hk)
    let R := Q.copy rfl (congrArg v e)
    have supp : (R.append (P j)).support.dropLast =
        Q.support.dropLast ++ (P j).support.dropLast := by
      rw [Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil (P j).support_ne_nil]
      simp [R]
    have step (f : Fin n → ℕ) : (∑ i : Fin n with i.val < k + 1, f i) =
        (∑ i : Fin n with i.val < k, f i) + f j := by
      have eq : Finset.univ.filter (fun i : Fin n => i.val < k+1) =
          insert j (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i
        simp [Fin.ext_iff,j]
        omega
      rw [eq,Finset.sum_insert (by simp [j]),Nat.add_comm]
    refine ⟨R.append (P j),?_,?_,?_,?_⟩
    · rw [supp,List.nodup_append']
      refine ⟨simple,nd j,?_⟩
      intro x hx hy
      obtain ⟨i,hi,u⟩ := mem _ hx
      exact dis i j (fun h => hi.ne (congrArg Fin.val h)) x u hy
    · rw [supp]
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨i,hi,u⟩ := mem _ h
        exact ⟨i,by omega,u⟩
      exact ⟨j,Nat.lt_succ_self _,h⟩
    · rw [Walk.length_append,Walk.length_copy,len,step]
    · rw [route_append,route_copy,val,step]

theorem weighted_blocks (hn : 0 < n) (v : Fin n → V)
    (P : ∀ i, G.Walk (v i) (v (nxt i))) (w : V → V → ℕ)
    (nd : ∀ i, (P i).support.dropLast.Nodup)
    (dis : ∀ i j, i ≠ j → ∀ x ∈ (P i).support.dropLast, x ∉ (P j).support.dropLast)
    (hl : 3 ≤ ∑ i, (P i).length) :
    ∃ Y : Ring G (∑ i, (P i).length), Y.mass w = ∑ i, route w (P i) := by
  obtain ⟨Q,simple,_,len,val⟩ := weighted_prefix hn v P w nd dis n le_rfl
  have e : wrap hn n = wrap hn 0 := by simp [wrap,hn]
  let W := Q.copy rfl (congrArg v e)
  have l : W.length = ∑ i, (P i).length := by simpa [W] using len
  have b : 3 ≤ W.length := l.symm ▸ hl
  have h : W.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,b⟩
    have nz : ¬W.Nil := fun h => by have := h.length_eq_zero; omega
    rw [W.support_tail_of_not_nil nz]
    apply W.tail_support_perm_dropLast_support.nodup_iff.mpr
    simpa [W] using simple
  rw [← l]
  refine ⟨Ring.ofWalk h,?_⟩
  rw [route_cycle,route_copy]
  simpa using val

end Hobbs
end FileDBlocks

-- Hobbs.R2.DAlternate
section FileDAlternate
/-! Section H.3.4. An actual ring from any cyclic sequence of routes in
distinct bridges separated by disjoint rim arcs. A rim arc may be taken
in either orientation. The construction also allows one-edge chords. -/

open SimpleGraph
namespace Hobbs.Ring
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k : ℕ} {C : Ring G n} {a b c d : Fin n} {x : V}

private theorem route_start [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    {P : C.off.Walk (C.v a) (C.v b)} (simple : P.IsPath)
    (h : x ∈ P.support.dropLast) (rim : x ∈ C.vertices) : x = C.v a := by
  obtain ⟨mem,ne⟩ := drop_mem simple h
  obtain ⟨l,e,le⟩ := Walk.mem_support_iff_exists_getVert.mp mem
  have lt : l < P.length := lt_of_le_of_ne le
    (fun t => ne (by rw [← e,t]; simp))
  by_cases z : l = 0
  · rw [← e,z]; simp
  let s : Fin (P.length+1) := ⟨l,by omega⟩
  exact (off_away sub (Chain.ofPath le_rfl P simple) s
    (Nat.pos_of_ne_zero z) lt (by change P.getVert l ∈ C.vertices; rwa [e])).elim

theorem different_bridges {P : C.off.Walk (C.v a) (C.v b)}
    {Q : C.off.Walk (C.v c) (C.v d)} (diff : ¬C.off.Reachable (C.v a) (C.v c))
    (p : x ∈ P.support) (q : x ∈ Q.support) : False := by
  obtain ⟨A,_,_⟩ := P.mem_support_iff_exists_append.mp p
  obtain ⟨B,_,_⟩ := Q.mem_support_iff_exists_append.mp q
  exact diff (A.reachable.trans B.reachable.symm)

private theorem realize_rim {m : ℕ} (A : Chain G m) (w : V → V → ℕ)
    (u : A.start = C.v a) (v : A.finish = C.v b) :
    ∃ P : G.Walk (C.v a) (C.v b), P.IsPath ∧ P.length = m ∧ route w P = A.cost w ∧
      ∀ x ∈ P.support, ∃ i, x = A.v i := by
  obtain ⟨P,hp,l,cost,mem⟩ := A.realize w
  exact ⟨P.copy u v,by simpa [Walk.isPath_def] using hp,by rwa [Walk.length_copy],
    by rw [route_copy,cost],by simpa using mem⟩

theorem alternating_ring [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (w : V → V → ℕ) (hk : 2 ≤ k) (a b : Fin k → Fin n)
    (P : ∀ i, C.off.Walk (C.v (a i)) (C.v (b i)))
    (simple : ∀ i, (P i).IsPath) (neq : ∀ i, a i ≠ b i)
    (diff : ∀ i j, i ≠ j → ¬C.off.Reachable (C.v (a i)) (C.v (a j)))
    (len : Fin k → ℕ) (A : ∀ i, Chain G (len i))
    (start : ∀ i, (A i).start = C.v (b i)) (stop : ∀ i, (A i).finish = C.v (a (nxt i)))
    (rim : ∀ i s, (A i).v s ∈ C.vertices)
    (apart : ∀ i j, i ≠ j → ∀ s t, (A i).v s ≠ (A j).v t) :
    ∃ Y : Ring G (∑ i, ((P i).length + len i)),
      Y.mass w = ∑ i, (route w (P i) + (A i).cost w) := by
  choose W path size mass mem using fun i => realize_rim (A i) w (start i) (stop i)
  have unshared (i j : Fin k) (ne : i ≠ j) {x : V}
      (h : x ∈ (W i).support) (t : x ∈ (W j).support) : False := by
    obtain ⟨r,u⟩ := mem _ _ h
    obtain ⟨s,v⟩ := mem _ _ t
    exact apart i j ne r s (u.symm.trans v)
  have separate (i j : Fin k) {x : V}
      (h : x ∈ (P i).support.dropLast) (t : x ∈ (W j).support.dropLast) : False := by
    obtain ⟨s,ne⟩ := drop_mem (path j) t
    have g : x ∈ C.vertices := by
      obtain ⟨r,u⟩ := mem _ _ s
      rw [u]
      exact rim _ _
    have e := route_start sub (simple i) h g
    by_cases q : j = prv i
    · exact ne (by rw [q,nxt_prv,e])
    apply unshared j (prv i) q s
    have f := (W (prv i)).end_mem_support
    exact (show C.v (a (nxt (prv i))) = x by rw [nxt_prv,e]) ▸ f
  let U (i : Fin k) := ((P i).mapLe C.off_le).append (W i)
  have ds (i : Fin k) : (U i).support.dropLast =
      (P i).support.dropLast ++ (W i).support.dropLast := by
    unfold U
    rw [Walk.support_append_eq_support_dropLast_append,List.dropLast_append_of_ne_nil
      (W i).support_ne_nil]
    simp [Walk.mapLe,Walk.support_map]
  have nodup {x y} {H : G.Walk x y} (h : H.IsPath) : H.support.dropLast.Nodup := by
    have eq := h.support_nodup
    rw [← H.dropLast_support_concat,List.nodup_append'] at eq
    exact eq.1
  have nd (i) : (U i).support.dropLast.Nodup := by
    rw [ds,List.nodup_append']
    refine ⟨?_,nodup (path i),fun _ h t => separate i i h t⟩
    have eq := (simple i).support_nodup
    rw [← (P i).dropLast_support_concat,List.nodup_append'] at eq
    exact eq.1
  have dis (i j) (ne : i ≠ j) (x) (h : x ∈ (U i).support.dropLast)
      (g : x ∈ (U j).support.dropLast) : False := by
    rw [ds,List.mem_append] at h g
    rcases h with h|h <;> rcases g with g|g
    · exact different_bridges (diff i j ne)
        (drop_mem (simple i) h).1 (drop_mem (simple j) g).1
    · exact separate i j h g
    · exact separate j i g h
    · exact unshared i j ne (drop_mem (path i) h).1 (drop_mem (path j) g).1
  have length (i) : (U i).length = (P i).length + len i := by
    rw [show U i = _ from rfl,Walk.length_append,Walk.length_map,size]
  have pos (i) (_ : i ∈ Finset.univ) : 2 ≤ (U i).length := by
    have lp : 0 < (P i).length := by
      by_contra! h
      have e := (P i).getVert_of_length_le h
      rw [Walk.getVert_zero] at e
      exact neq i (C.inj e)
    have ln : 0 < (W i).length := by
      by_contra! h
      have e := (W i).getVert_of_length_le h
      rw [Walk.getVert_zero] at e
      have n : i ≠ nxt i := by
        intro q
        have := congrArg Fin.val q
        rw [val_nxt] at this
        split at this <;> omega
      exact diff i (nxt i) n (e ▸ (P i).reachable)
    rw [length,← size]
    omega
  have large : 3 ≤ ∑ i, (U i).length := by
    have := Finset.sum_le_sum pos
    simp at this
    omega
  have result := weighted_blocks (by omega) (C.v ∘ a) U w nd dis large
  have cost (i) : route w (U i) = route w (P i) + (A i).cost w := by
    rw [show U i = _ from rfl,route_append,route_mono,mass]
  have eq : (∑ i, (U i).length) = ∑ i, ((P i).length + len i) :=
    Finset.sum_congr rfl (fun i _ => length i)
  rw [← eq]
  simpa only [cost] using result

end Hobbs.Ring
end FileDAlternate

-- Hobbs.R2.DPair
section FileDPair
/-! The two alternating phases, and nested routes. These lemmas have no
restriction on the number of edges of a bridge route other than positivity. -/
open SimpleGraph
namespace Hobbs.Ring
open Forks
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n m h p : ℕ} {C : Ring G n} {a b c d : Fin n}

private def pairAt {α : Type*} (A B : α) (i : Fin 2) : α := if i = 0 then A else B

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
include sub

theorem two_bridges (w : V → V → ℕ) (P : C.off.Walk (C.v a) (C.v b))
    (Q : C.off.Walk (C.v c) (C.v d)) (hp : P.IsPath) (hq : Q.IsPath)
    (ab : a ≠ b) (cd : c ≠ d) (diff : ¬C.off.Reachable (C.v a) (C.v c))
    (X : Chain G m) (Y : Chain G h)
    (xb : X.start = C.v b) (xc : X.finish = C.v c)
    (yd : Y.start = C.v d) (ya : Y.finish = C.v a)
    (rx : ∀ i, X.v i ∈ C.vertices) (ry : ∀ i, Y.v i ∈ C.vertices)
    (apart : ∀ i j, X.v i ≠ Y.v j) :
    ∃ R : Ring G (P.length + Q.length + m + h),
      R.mass w = route w P + route w Q + X.cost w + Y.cost w := by
  let U : Fin 2 → (Σ i j, C.off.Walk (C.v i) (C.v j)) :=
    pairAt ⟨a,b,P⟩ ⟨c,d,Q⟩
  let A : Fin 2 → (Σ r, Chain G r) := pairAt ⟨m,X⟩ ⟨h,Y⟩
  have result : ∃ R : Ring G (∑ i, ((U i).2.2.length + (A i).1)),
      R.mass w = ∑ i, (route w (U i).2.2 + (A i).2.cost w) := by
    refine alternating_ring (C:=C) sub w le_rfl (fun i => (U i).1) (fun i => (U i).2.1)
      (fun i => (U i).2.2) ?_ ?_ ?_ (fun i => (A i).1) (fun i => (A i).2) ?_ ?_ ?_ ?_
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact hp
      · exact hq
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact ab
      · exact cd
    · intro i j ne
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (ne rfl).elim
      · exact diff
      · exact fun e => diff e.symm
      · exact (ne rfl).elim
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact xb
      · exact yd
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact xc
      · exact ya
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact rx
      · exact ry
    · intro i j ne
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (ne rfl).elim
      · exact apart
      · exact fun r s => (apart s r).symm
      · exact (ne rfl).elim
  simp only [Fin.sum_univ_two] at result
  change (∃ R : Ring G (P.length+m+(Q.length+h)),
    R.mass w = route w P + X.cost w + (route w Q + Y.cost w)) at result
  rw [show P.length+m+(Q.length+h) = P.length+Q.length+m+h by omega] at result
  obtain ⟨R,r⟩ := result
  exact ⟨R,by omega⟩

theorem nested_ring (hw : Weights w) (o : Order a b c d)
    (P : C.off.Walk (C.v a) (C.v d)) (Q : C.off.Walk (C.v b) (C.v c))
    (hp : P.IsPath) (hq : Q.IsPath) (diff : ¬C.off.Reachable (C.v a) (C.v b)) :
    ∃ R : Ring G (P.length + Q.length + gap a b + gap c d),
      R.mass w = route w P + route w Q + C.arc w a b + C.arc w c d := by
  obtain ⟨_,ad,bc,_,_⟩ := o.ne
  have e := two_bridges sub w P.reverse Q hp.reverse hq ad.symm bc
    (fun e => diff (P.reachable.trans e)) (C.path a b) (C.path c d)
    (C.path_first ..) (C.path_last ..) (C.path_first ..) (C.path_last ..)
    (fun i => C.vertex _) (fun i => C.vertex _) (o.apart C)
  rw [Walk.length_reverse] at e
  simpa only [route_reverse hw,path_cost] using e

theorem crossing_ring (hw : Weights w) (o : Order a b c d)
    (P : C.off.Walk (C.v a) (C.v c)) (Q : C.off.Walk (C.v b) (C.v d))
    (hp : P.IsPath) (hq : Q.IsPath) (diff : ¬C.off.Reachable (C.v a) (C.v b)) :
    ∃ R : Ring G (P.length + Q.length + gap a b + gap c d),
      R.mass w = route w P + route w Q + C.arc w a b + C.arc w c d := by
  obtain ⟨ac,_,_,bd,_⟩ := o.ne
  have e := two_bridges sub w P.reverse Q hp.reverse hq ac.symm bd
    (fun e => diff (P.reachable.trans e)) (C.path a b) (C.path c d).rev
    (C.path_first ..) (C.path_last ..)
    (by rw [Chain.rev_start]; exact C.path_last ..)
    (by rw [Chain.rev_finish]; exact C.path_first ..)
    (fun i => C.vertex _) (fun i => C.vertex _) (fun i j => o.apart C i j.rev)
  rw [Walk.length_reverse] at e
  simpa only [route_reverse hw,Chain.cost_rev _ hw,path_cost] using e

theorem Longest.crossing (long : C.Longest w) (hw : Weights w) (o : Order a b c d)
    (P : C.off.Walk (C.v a) (C.v c)) (Q : C.off.Walk (C.v b) (C.v d))
    (hp : P.IsPath) (hq : Q.IsPath) (diff : ¬C.off.Reachable (C.v a) (C.v b)) :
    route w P + route w Q ≤ C.arc w a b + C.arc w c d ∧
    route w P + route w Q ≤ C.arc w b c + C.arc w d a := by
  obtain ⟨U,u⟩ := crossing_ring sub hw o P Q hp hq diff
  obtain ⟨T,t⟩ := crossing_ring sub hw o.rotate Q P.reverse hq hp.reverse
    (fun e => diff (P.reachable.trans e.symm))
  rw [route_reverse hw] at t
  have := o.split_mass C w
  have := long U
  have := long T
  omega

theorem Longest.no_cross_short (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (small : 3*C.mass w < 4*p) (o : Order a b c d)
    (ac : C.off.Reachable (C.v a) (C.v c)) (bd : C.off.Reachable (C.v b) (C.v d))
    (diff : ¬C.off.Reachable (C.v a) (C.v b)) : False := by
  obtain ⟨P,hp⟩ := ac.exists_isPath
  obtain ⟨Q,hq⟩ := bd.exists_isPath
  have u := (long.off_bounds sub hw hg o.ne.1 P hp le_rfl).1
  have v := (long.off_bounds sub hw hg o.ne.2.2.2.1 Q hq le_rfl).1
  have := o.split_mass C w
  have := C.arc_add w o.ne.1
  have := C.arc_add w o.ne.2.2.2.1
  have := long.crossing sub hw o P Q hp hq diff
  omega

end
end Hobbs.Ring
end FileDPair

-- Hobbs.R2.DChain
section FileDChain
/-! Section H.2. Two-port representatives, nesting by the chosen rim
arcs, and the charge of a chain, using actual lengths in the graph. -/

open SimpleGraph
namespace Hobbs.Ring
open Forks
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {a b c d x y : Fin n}

structure Passage (C : Ring G n) where
  a : Fin n
  b : Fin n
  ne : a ≠ b
  walk : C.off.Walk (C.v a) (C.v b)
  simple : walk.IsPath

namespace Passage
variable (P Q : Passage C)

def Distinct : Prop := ¬ C.off.Reachable (C.v P.a) (C.v Q.a)
def wt (w : V → V → ℕ) := route w P.walk
def span (w : V → V → ℕ) := C.arc w P.a P.b
def item : HobbsExact.High.Arc := ⟨P.walk.length,gap P.a P.b⟩

/-- Chain representatives use the heavy complementary arc when the rim is long.
For a short rim every retained two-port bridge is treated in the same chain argument. -/
def IsR (w : V → V → ℕ) (p : ℕ) : Prop :=
  P.span w ≤ C.arc w P.b P.a ∧ 4*P.walk.length < p+2 ∧
    (3*C.mass w < 4*p ∨ 2*p < P.wt w + C.arc w P.b P.a)

def Within (x y : Fin n) : Prop :=
  gap x P.a < gap x P.b ∧ gap x P.b ≤ gap x y

def Nests : Prop := Order P.a Q.a Q.b P.b ∧ P.Distinct Q

def ChainOf (P : Passage C) : List (Passage C) → Prop
  | [] => True
  | Q::L => P.Nests Q ∧ ChainOf Q L

theorem distinct_ends (h : P.Distinct Q) :
    P.a ≠ Q.a ∧ P.a ≠ Q.b ∧ P.b ≠ Q.a ∧ P.b ≠ Q.b := by
  have e : ∀ {i j : Fin n}, i = j → C.off.Reachable (C.v i) (C.v j) := by
    rintro i _ rfl
    exact .rfl
  exact ⟨fun t => h (e t),fun t => h ((e t).trans Q.walk.reachable.symm),
    fun t => h (P.walk.reachable.trans (e t)),
    fun t => h ((P.walk.reachable.trans (e t)).trans Q.walk.reachable.symm)⟩

theorem rev : ∃ R : Passage C, R.a = P.b ∧ R.b = P.a ∧ R.walk.length = P.walk.length ∧
    ∀ ⦃w⦄, Weights w → R.wt w = P.wt w :=
  ⟨⟨P.b,P.a,P.ne.symm,P.walk.reverse,P.simple.reverse⟩,rfl,rfl,Walk.length_reverse _,
    fun _ hw => route_reverse hw _⟩

theorem orient (w : V → V → ℕ) :
    ∃ R : Passage C, R.span w ≤ C.arc w R.b R.a ∧
      ((R.a = P.a ∧ R.b = P.b) ∨ (R.a = P.b ∧ R.b = P.a)) ∧
      R.walk.length = P.walk.length := by
  rcases le_total (C.arc w P.a P.b) (C.arc w P.b P.a) with h | h
  · exact ⟨P,h,.inl ⟨rfl,rfl⟩,rfl⟩
  exact ⟨⟨P.b,P.a,P.ne.symm,P.walk.reverse,P.simple.reverse⟩,h,
    .inr ⟨rfl,rfl⟩,Walk.length_reverse _⟩

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
variable (hw : Weights w) (hg : High G w p)
include sub hw hg

theorem classify (cap : 3*C.mass w < 8*p) (four : 4 ∣ p)
    (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (short : P.span w ≤ C.arc w P.b P.a) (cost : 4*P.walk.length < p+2) :
    4*P.walk.length ≤ p ∧ 2*P.wt w ≤ p ∧ p < P.wt w + P.span w ∧
    3*(P.wt w + P.span w) < 4*p ∧
    (3*(P.wt w + C.arc w P.b P.a) < 4*p ∨ P.IsR w p) := by
  obtain ⟨⟨A,u⟩,⟨B,v⟩⟩ := off_cycles sub hw P.ne P.walk P.simple le_rfl
  have := (route_bounds hw P.walk).2
  have := hg A
  have := first A
  have := first B
  have := C.arc_add w P.ne
  unfold IsR wt span at *
  omega

theorem r_width (cap : 3*C.mass w < 8*p) (four : 4 ∣ p)
    (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (h : P.IsR w p) :
    p < P.wt w + P.span w ∧ p < 2*P.span w ∧ P.span w < p := by
  have info := P.classify sub hw hg cap four first h.1 h.2.1
  have := C.arc_add w P.ne
  unfold IsR span at *
  omega

theorem chain_valid (even : 2 ∣ p) (L : List (Passage C)) (valid : P.ChainOf L) :
    HobbsExact.High.Nested (p+2) P.item (L.map item) := by
  have low ⦃m⦄ (Y : Ring G m) : p+2 ≤ 2*m := by
    have := hg Y
    have := (Y.mass_bounds w hw).2
    omega
  induction L generalizing P with
  | nil =>
    obtain ⟨⟨Y,_⟩,_⟩ := off_cycles sub hw P.ne P.walk P.simple le_rfl
    exact low Y
  | cons Q L ih =>
    obtain ⟨⟨o,diff⟩,rest⟩ := valid
    obtain ⟨Y,_⟩ := nested_ring sub hw o P.walk Q.walk P.simple Q.simple diff
    have := low Y
    have := gap_concat o.next.le
    have := gap_concat o.last.le
    refine ⟨?_,ih Q rest⟩
    simp only [item]
    omega

theorem charge (even : 2 ∣ p) (L : List (Passage C)) (valid : P.ChainOf L) :
    (p+2)*(1+L.length) + P.wt w ≤
      2*gap P.a P.b + 4*(P.walk.length + (L.map (fun R => R.walk.length)).sum) := by
  have bound := HobbsExact.High.chain_charge (e := P.wt w)
    (P.chain_valid sub hw hg even L valid) (route_bounds hw P.walk).2
  simpa only [item,List.length_map,List.map_map,Function.comp_def] using bound

omit sub hw hg in
private theorem shifted (p₁ : gap x a < gap x b) (p₂ : gap x b < gap x c)
    (p₃ : gap x c < gap x d) : Order a b c d := by
  have := gap_concat p₁.le
  have := gap_concat (p₁.trans p₂).le
  have := gap_concat ((p₁.trans p₂).trans p₃).le
  exact ⟨fun h => p₁.ne (congrArg (gap x) h),by omega,by omega⟩

/-- If the two routes lie in a common arc of mass below p, ordering their
left endpoints already decides containment. The conclusion retains the
strict cyclic order needed for the charge lemma. -/
theorem nest_of_inside (long : C.Longest w) (cap : 3*C.mass w < 8*p) (four : 4 ∣ p)
    (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (hr : P.IsR w p) (hs : Q.IsR w p) (diff : P.Distinct Q)
    (outer : C.arc w x y < p) (pin : P.Within x y) (qin : Q.Within x y)
    (ord : gap x P.a < gap x Q.a) : P.Nests Q := by
  obtain ⟨p₀,p₁,_⟩ := P.r_width sub hw hg cap four first hr
  obtain ⟨q₀,q₁,_⟩ := Q.r_width sub hw hg cap four first hs
  unfold span at *
  have pp := C.arc_concat w pin.1.le
  have qq := C.arc_concat w qin.1.le
  have right := C.arc_concat w qin.2
  have start := C.arc_concat w ord.le
  have overlap : gap x Q.a < gap x P.b := by
    by_contra! h
    have := C.arc_concat w h
    omega
  obtain ⟨_,_,_,ne⟩ := P.distinct_ends Q diff
  have rev : gap x Q.b < gap x P.b := by
    by_contra! g
    have strict := lt_of_le_of_ne g (fun e => ne (gap_injective x e))
    have cross := (long.crossing sub hw (shifted ord overlap strict)
      P.walk Q.walk P.simple Q.simple diff).1
    have := C.arc_concat w g
    unfold wt at *
    omega
  exact ⟨shifted ord qin.1 rev,diff⟩

end
end Passage
end Hobbs.Ring
end FileDChain

-- Hobbs.R2.DReps
section FileDReps
/-! Select a maximal representative for each r chain by removing a
longest remaining arc and all arcs inside it. Accounting uses the same
finite set of actual bridge identifiers before and after removal. -/

open SimpleGraph
namespace Hobbs.Ring.Passage
open scoped Classical
universe u v
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {P Q : Passage C}
variable {ι : Type v} {S : Finset ι} {f : ι → Passage C}

theorem within_self (P : Passage C) : P.Within P.a P.b :=
  ⟨by rw [gap_self]; exact gap_pos P.ne,le_rfl⟩

theorem shorter (diff : P.Distinct Q) (h : P.Within Q.a Q.b) :
    gap P.a P.b < gap Q.a Q.b := by
  have := gap_pos (P.distinct_ends Q diff).1.symm
  have := gap_concat h.1.le
  have := h.2
  omega

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
variable (hw : Weights w) (hg : High G w p) (long : C.Longest w)
variable (cap : 3*C.mass w < 8*p) (four : 4 ∣ p)
variable (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
include sub hw hg long cap four first

/-- Exact chain estimate for a finite set having a designated outer arc.
The route length at the outer arc remains doubled, ready for H.2. -/
theorem family_bill (r : ∀ i ∈ S, (f i).IsR w p)
    (dist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Distinct (f j))
    (i : ι) (hi : i ∈ S)
    (all : ∀ j ∈ S, (f j).Within (f i).a (f i).b) :
    (p+2)*S.card + 2*(f i).walk.length ≤
      2*gap (f i).a (f i).b + 4*(∑ j ∈ S, (f j).walk.length) := by
  have even : 2 ∣ p := dvd_trans (by decide : 2 ∣ 4) four
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    have length := Finset.sum_erase_add S (fun j => (f j).walk.length) hi
    have card : S.card = (S.erase i).card + 1 := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨_,hi⟩
      omega
    by_cases h : (S.erase i).Nonempty
    · obtain ⟨j,hj,min⟩ := Finset.exists_min_image (S.erase i)
        (fun k => gap (f i).a (f k).a) h
      obtain ⟨ji,b⟩ := Finset.mem_erase.mp hj
      have narrow := ((f i).r_width sub hw hg cap four first (r i hi)).2.2
      have top : (f i).Nests (f j) := by
        refine nest_of_inside _ _ sub hw hg long cap four first (r i hi) (r j b)
          (dist i hi j b ji.symm) narrow (within_self _) (all j b) ?_
        rw [gap_self]
        exact gap_pos ((f i).distinct_ends (f j) (dist i hi j b ji.symm)).1
      have inside (k : ι) (hk : k ∈ S.erase i) : (f k).Within (f j).a (f j).b := by
        by_cases eq : j = k
        · subst k
          exact within_self _
        have c := (Finset.mem_erase.mp hk).2
        have diff := dist j b k c eq
        have ord := lt_of_le_of_ne (min k hk) (fun e =>
          ((f j).distinct_ends (f k) diff).1 (gap_injective _ e))
        have nests := nest_of_inside (f j) (f k) sub hw hg long cap four first
          (r j b) (r k c) diff narrow (all j b) (all k c) ord
        exact ⟨nests.1.next,nests.1.last.le⟩
      have inner := ih (S.erase i) (Finset.erase_ssubset hi)
        (fun a ha => r a (Finset.erase_subset _ _ ha))
        (fun a ha b hb => dist a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb))
        j hj inside
      have step := (f i).chain_valid sub hw hg even [f j] ⟨top,trivial⟩
      simp only [List.map_cons,HobbsExact.High.Nested,item] at step
      rw [card,Nat.mul_add,Nat.mul_one]
      omega
    have empty := Finset.not_nonempty_iff_eq_empty.mp h
    rw [empty,Finset.sum_empty] at length
    rw [card,empty,Finset.card_empty,Nat.zero_add,Nat.mul_one]
    have single := (f i).chain_valid sub hw hg even [] trivial
    simp only [List.map_nil,HobbsExact.High.Nested,item] at single
    omega

/-- Select mutually noncontained representatives, covering all the original
arcs and paying the sum of their charges at the representatives only. -/
theorem representatives (r : ∀ i ∈ S, (f i).IsR w p)
    (dist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Distinct (f j)) :
    ∃ R ⊆ S,
      (∀ j ∈ S, ∃ i ∈ R, (f j).Within (f i).a (f i).b) ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬(f i).Within (f j).a (f j).b) ∧
      (p+2)*S.card + (∑ i ∈ R, (f i).wt w) ≤
        2*(∑ i ∈ R, gap (f i).a (f i).b) + 4*(∑ i ∈ S, (f i).walk.length) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases some : S.Nonempty
    · obtain ⟨i,hi,max⟩ := Finset.exists_max_image S (fun j => gap (f j).a (f j).b) some
      let A := S.filter (fun j => (f j).Within (f i).a (f i).b)
      have subA : A ⊆ S := Finset.filter_subset ..
      have ina : i ∈ A := Finset.mem_filter.mpr ⟨hi,within_self _⟩
      have smaller : S \ A ⊂ S :=
        (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨i,hi,fun h => (Finset.mem_sdiff.mp h).2 ina⟩
      obtain ⟨R,subR,cover,no,bill⟩ := ih _ smaller (fun a ha => r a (smaller.1 ha))
        (fun a ha b hb => dist a (smaller.1 ha) b (smaller.1 hb))
      have rs := subR.trans smaller.1
      have outside (j) (hj : j ∈ R) : j ∉ A := (Finset.mem_sdiff.mp (subR hj)).2
      have ni : i ∉ R := fun h => outside _ h ina
      refine ⟨insert i R, Finset.insert_subset hi rs,?_,?_,?_⟩
      · intro j hj
        by_cases h : j ∈ A
        · exact ⟨i,Finset.mem_insert_self ..,(Finset.mem_filter.mp h).2⟩
        obtain ⟨k,hk,u⟩ := cover j (Finset.mem_sdiff.mpr ⟨hj,h⟩)
        exact ⟨k,Finset.mem_insert_of_mem hk,u⟩
      · intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with rfl | u <;>
          rcases Finset.mem_insert.mp hb with rfl | v
        · exact (ne rfl).elim
        · exact fun h => (shorter (dist _ hi _ (rs v) ne) h).not_ge (max _ (rs v))
        · exact fun h => outside _ u (Finset.mem_filter.mpr ⟨rs u,h⟩)
        · exact no _ u _ v ne
      have family := family_bill sub hw hg long cap four first (S:=A) (f:=f)
        (fun a ha => r a (subA ha)) (fun a ha b hb => dist a (subA ha) b (subA hb))
        i ina (fun _ h => (Finset.mem_filter.mp h).2)
      have wt := (route_bounds hw (f i).walk).2
      have sizes := Finset.card_sdiff_add_card_eq_card subA
      have lens := Finset.sum_sdiff (f := fun a => (f a).walk.length) subA
      rw [← sizes,Nat.mul_add,Finset.sum_insert ni,Finset.sum_insert ni]
      unfold Passage.wt at *
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp some]
      exact ⟨∅,by simp⟩

omit sub hw hg long cap four first [Fintype V] [DecidableRel G.Adj] in
theorem representative_side (hw : Weights w) (r : P.IsR w p) (s : Q.IsR w p)
    (no : ¬Q.Within P.a P.b) :
    ¬(Q.a ∈ arcSet P.a P.b ∧ Q.b ∈ arcSet P.a P.b) := by
  rintro ⟨a,b⟩
  rw [mem_arcSet] at a b
  have h : gap P.a Q.b ≤ gap P.a Q.a := le_of_not_gt (fun t => no ⟨t,b.le⟩)
  have v := r.1
  have u := s.1
  have := C.arc_add w P.ne
  have := C.arc_add w Q.ne
  have := C.arc_concat w h
  have := C.arc_strict hw a
  unfold span at *
  omega

omit cap four first in
theorem short_start (small : 3*C.mass w < 4*p) (r : P.IsR w p) (s : Q.IsR w p)
    (dist : P.Distinct Q) (no : ¬Q.Within P.a P.b) : Q.a ∉ arcSet P.a P.b := by
  intro h
  have g := representative_side hw r s no
  have v : Q.b ∉ arcSet P.a P.b := fun e => g ⟨h,e⟩
  obtain ⟨ab,_,_,cd⟩ := P.distinct_ends Q dist
  rw [mem_arcSet] at h v
  have o : Forks.Order P.a Q.a P.b Q.b :=
    ⟨ab,h,lt_of_le_of_ne (le_of_not_gt v) (fun e => cd (gap_injective _ e))⟩
  exact long.no_cross_short sub hw hg small o P.walk.reachable Q.walk.reachable dist

omit cap four first in
theorem short_pack (small : 3*C.mass w < 4*p)
    (r : ∀ i ∈ S, (f i).IsR w p)
    (dist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Distinct (f j))
    (no : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬(f i).Within (f j).a (f j).b) :
    (∑ i ∈ S, gap (f i).a (f i).b) ≤ n := by
  let A (i) := arcSet (f i).a (f i).b
  have dis : Set.PairwiseDisjoint (↑S : Set ι) A := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have g := mem_arcSet.mp hx
    have h := mem_arcSet.mp hy
    rcases le_total (gap (f i).a x) (gap (f j).a x) with z | z
    · exact short_start sub hw hg long small (r _ hj) (r _ hi)
        (dist _ hj _ hi ne.symm) (no _ hi _ hj ne)
        (mem_arcSet.mpr ((gap_to_common z).trans_lt h))
    · exact short_start sub hw hg long small (r _ hi) (r _ hj)
        (dist _ hi _ hj ne) (no _ hj _ hi ne.symm)
        (mem_arcSet.mpr ((gap_to_common z).trans_lt g))
  have size (i) : (A i).card = gap (f i).a (f i).b := by
    have eq := C.path_cost (f i).a (f i).b (fun _ _ => 1)
    simpa [A,Chain.cost,Ring.arc,Ring.edge] using eq.symm
  have sum := Finset.card_le_univ (S.biUnion A)
  rw [Finset.card_biUnion dis,Fintype.card_fin] at sum
  simpa only [size] using sum

end
end Hobbs.Ring.Passage
end FileDReps

-- Hobbs.R2.DTrace
section FileDTrace
/-! Split a closed walk at a chosen list of marked vertices. The order is
constructed from first visits and the sum counts every occurrence of an
edge, including repeated traversals and any backtracking. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
universe u v
variable {V : Type u} {α : Type v} {G : SimpleGraph V} {x y : V}

private theorem first_hit (F : V → Prop) (P : G.Walk x y) (some : ∃ z ∈ P.support, F z) :
    ∃ z, F z ∧ ∃ (A : G.Walk x z) (B : G.Walk z y),
      P = A.append B ∧ ∀ v ∈ P.support, F v → v ∈ B.support := by
  induction P with
  | nil =>
    obtain ⟨z,hz,h⟩ := some
    simp at hz
    subst z
    exact ⟨_,h,.nil,.nil,rfl,fun _ hv _ => hv⟩
  | @cons a b c e P ih =>
    by_cases h : F a
    · exact ⟨a,h,.nil,.cons e P,rfl,fun _ hv _ => hv⟩
    have tail : ∀ v ∈ (Walk.cons e P).support, F v → v ∈ P.support := by
      intro v hv u
      rcases List.mem_cons.mp hv with rfl | t
      · exact (h u).elim
      · exact t
    obtain ⟨w,hw,p⟩ := some
    obtain ⟨z,g,A,B,eq,k⟩ := ih ⟨_,tail _ hw p,p⟩
    exact ⟨z,g,.cons e A,B,by rw [Walk.cons_append,← eq],fun v hv q => k v (tail _ hv q) q⟩

private def after {k : ℕ} (f : Fin k → V) (y : V) (i : Fin k) :=
  if h : i.val + 1 < k then f ⟨i.val+1,h⟩ else y

variable [DecidableEq α] (label : α → V)

private theorem partition_linear (S : Finset α) (a : α) (ha : a ∈ S)
    (P : G.Walk (label a) y) (visit : ∀ s ∈ S, label s ∈ P.support) :
    ∃ k, ∃ f : Fin (k+1) → α, f 0 = a ∧ Function.Injective f ∧ Finset.univ.image f = S ∧
      ∃ X : ∀ i, G.Walk (label (f i)) (after (label ∘ f) y i),
        ∀ e, (∑ i, (X i).edges.count e) = P.edges.count e := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases h : (S.erase a).Nonempty
    · obtain ⟨s,hs⟩ := h
      let F := fun z => ∃ b ∈ S.erase a, label b = z
      obtain ⟨_,⟨b,hb,rfl⟩,A,B,eq,hB⟩ := first_hit F P
        ⟨_,visit s (Finset.mem_erase.mp hs).2,s,hs,rfl⟩
      obtain ⟨k,f,hf,inj,im,X,occ⟩ := ih _ (Finset.erase_ssubset ha) b hb B
        (fun r hr => hB _ (visit _ (Finset.mem_erase.mp hr).2) ⟨r,hr,rfl⟩)
      let g : Fin (k+1+1) → α := Fin.cons a f
      have zero : g 0 = a := Fin.cons_zero ..
      have succ (i : Fin (k+1)) : g i.succ = f i := Fin.cons_succ ..
      have ne (i) : f i ≠ a := (Finset.mem_erase.mp
        (show f i ∈ S.erase a by rw [← im]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).1
      have ginj : Function.Injective g := by
        intro i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · exact fun _ => rfl
          · intro r
            rw [zero,succ]
            exact fun e => (ne r e.symm).elim
        intro r
        refine Fin.cases ?_ ?_ j
        · rw [zero,succ]
          exact fun e => (ne r e).elim
        intro s
        rw [succ,succ]
        exact fun e => congrArg Fin.succ (inj e)
      have image : Finset.univ.image g = S := by
        ext u
        constructor
        · rintro hu
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
          refine Fin.cases ?_ ?_ i
          · rwa [zero]
          intro r
          rw [succ]
          apply Finset.erase_subset a S
          rw [← im]
          exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
        · intro hu
          by_cases e : u = a
          · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,zero.trans e.symm⟩
          obtain ⟨r,_,v⟩ := Finset.mem_image.mp (im.symm ▸ Finset.mem_erase.mpr ⟨e,hu⟩)
          exact Finset.mem_image.mpr ⟨r.succ,Finset.mem_univ _,(succ _).trans v⟩
      have head : after (label ∘ g) y 0 = label b := by
        rw [after,dif_pos (by simp)]
        change label (g (Fin.succ (0 : Fin (k+1)))) = _
        rw [succ,hf]
      have tail (r : Fin (k+1)) : after (label ∘ g) y r.succ = after (label ∘ f) y r := by
        unfold after
        rw [Fin.val_succ]
        split_ifs with e h
        · exact congrArg label (succ ⟨r.val+1,h⟩)
        · omega
        · omega
        · rfl
      let Y : ∀ i, G.Walk (label (g i)) (after (label ∘ g) y i) := Fin.cases
        (A.copy (congrArg label zero.symm) head.symm)
        (fun i => (X i).copy (congrArg label (succ i).symm) (tail i).symm)
      refine ⟨k+1,g,zero,ginj,image,Y,?_⟩
      intro e
      rw [Fin.sum_univ_succ,eq,Walk.edges_append,List.count_append,← occ]
      simp only [Y,Fin.cases_zero,Fin.cases_succ,Walk.edges_copy]
    · have eq : S = {a} := by
        ext s
        refine ⟨fun hs => Finset.mem_singleton.mpr ?_,?_⟩
        · exact Classical.byContradiction fun ne => h ⟨s,Finset.mem_erase.mpr ⟨ne,hs⟩⟩
        · intro hs
          rwa [Finset.mem_singleton.mp hs]
      let f : Fin 1 → α := fun _ => a
      let X (i) := P.copy (show label a = label (f i) from rfl)
        (show y = after (label ∘ f) y i by rw [after,dif_neg (by omega)])
      exact ⟨0,f,rfl,fun _ _ _ => by omega,by simp [f,eq],X,
        fun _ => by rw [Fin.sum_univ_one]; simp only [X,Walk.edges_copy]⟩

theorem partition_loop (S : Finset α) (a : α) (ha : a ∈ S)
    (P : G.Walk (label a) (label a)) (visit : ∀ s ∈ S, label s ∈ P.support) :
    ∃ k, ∃ f : Fin k → α, Function.Injective f ∧ Finset.univ.image f = S ∧
      ∃ X : ∀ i, G.Walk (label (f i)) (label (f (nxt i))),
        ∀ e, (∑ i, (X i).edges.count e) = P.edges.count e := by
  obtain ⟨k,f,hf,inj,im,X,occ⟩ := partition_linear label S a ha P visit
  have e (i : Fin (k+1)) : after (label ∘ f) (label a) i = label (f (nxt i)) := by
    unfold after nxt wrap
    split
    · rfl
    · exact congrArg label hf.symm
  refine ⟨_,f,inj,im,fun i => (X i).copy rfl (e i),?_⟩
  intro d
  simp only [Walk.edges_copy,occ]

private theorem exit_edge (S : List V) (P : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction P with
  | nil => exact (hy hx).elim
  | @cons a b c e P ih =>
    by_cases h : b ∈ S
    · exact ih h hy
    · exact ⟨a,hx,b,h,e⟩

/-- Extend a boundary walk by excursions onto new vertices. Edges already
used by a prescribed interior family have both ends on the old boundary. -/
theorem extend_loop [Fintype V] (con : G.Connected) (used : Sym2 V → ℕ) (P : G.Walk x x)
    (cap : ∀ e, used e + P.edges.count e ≤ 2)
    (touch : ∀ u v, 0 < used s(u,v) → v ∈ P.support) :
    ∃ W : G.Walk x x, (∀ v, v ∈ W.support) ∧ ∀ e, used e + W.edges.count e ≤ 2 := by
  suffices go : ∀ k : ℕ, ∀ Q : G.Walk x x, Fintype.card V ≤ k + Q.support.toFinset.card →
      (∀ e, used e + Q.edges.count e ≤ 2) →
      (∀ u v, 0 < used s(u,v) → v ∈ Q.support) →
      ∃ W : G.Walk x x, (∀ v, v ∈ W.support) ∧ ∀ e, used e + W.edges.count e ≤ 2 from
    go (Fintype.card V) P (by omega) cap touch
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Q hq b t
    by_cases done : ∀ v, v ∈ Q.support
    · exact ⟨Q,done,b⟩
    obtain ⟨z,hz⟩ := not_forall.mp done
    obtain ⟨R⟩ := con.preconnected x z
    obtain ⟨u,hu,v,hv,e⟩ := exit_edge Q.support R Q.start_mem_support hz
    obtain ⟨A,B,eq⟩ := Q.mem_support_iff_exists_append.mp hu
    let U := (A.append (e.toWalk.append e.symm.toWalk)).append B
    have bigger {w} (hw : w ∈ Q.support) : w ∈ U.support := by
      rw [eq,Walk.mem_support_append_iff] at hw
      rw [show U = _ from rfl, Walk.mem_support_append_iff,Walk.mem_support_append_iff]
      exact hw.imp_left Or.inl
    have vU : v ∈ U.support := by
      simp only [U,Walk.mem_support_append_iff]
      exact .inl (.inr (.inl e.toWalk.end_mem_support))
    have gt : Q.support.toFinset.card < U.support.toFinset.card := by
      have sub : Q.support.toFinset ⊆ U.support.toFinset :=
        fun _ h => List.mem_toFinset.mpr (bigger (List.mem_toFinset.mp h))
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
        ⟨v,List.mem_toFinset.mpr vU,fun h => hv (List.mem_toFinset.mp h)⟩)
    have := Finset.card_le_univ U.support.toFinset
    refine ih (k-1) (by omega) U (by omega) ?_ (fun u v h => bigger (t u v h))
    intro d
    have bound := b d
    have gap : d = s(u,v) → used d = 0 ∧ Q.edges.count d = 0 := by
      rintro rfl
      refine ⟨Nat.eq_zero_of_not_pos (fun h => hv (t _ _ h)),List.count_eq_zero.mpr ?_⟩
      exact fun h => hv (Q.snd_mem_support_of_mem_edges h)
    rw [eq, Walk.edges_append,List.count_append] at bound gap
    simp only [U,Walk.edges_append,List.count_append,Adj.edges_toWalk,
      show s(v,u) = s(u,v) from Sym2.eq_swap]
    by_cases ne : d = s(u,v)
    · have := gap ne
      rw [ne] at *
      simp
      omega
    · simp [Ne.symm ne]
      omega

end Hobbs.Boundary
end FileDTrace

-- Hobbs.R2.DFaceSpan
section FileDFaceSpan
/-! A combinatorial replacement for the use of Euler's formula in D.4.
If closed walks generate the cycle space modulo two, then at least the
cycle rank many walks have nonzero edge parity. This holds without an
embedding, connectivity of a dual graph, or linear algebra imports. -/

open SimpleGraph
namespace Hobbs
open scoped Classical
universe u v
variable {V : Type u} {G T : SimpleGraph V} {ι : Type v} {x y : V}

/-- Counting modulo two: generating every singleton on a set of columns
requires at least as many rows as columns. -/
theorem parity_rows {E : Type*} (A : Finset ι) (S : Finset E) (m : ι → E → ℕ)
    (single : ∀ e ∈ S, ∃ B ⊆ A, ∀ f ∈ S, (∑ b ∈ B, m b f)%2 = 1 ↔ f = e) :
    S.card ≤ A.card := by
  have all (D : Finset E) (sub : D ⊆ S) :
      ∃ B ⊆ A, ∀ f ∈ S, (∑ b ∈ B, m b f)%2 = 1 ↔ f ∈ D := by
    induction D using Finset.induction_on with
    | empty => exact ⟨∅,Finset.empty_subset _,by simp⟩
    | @insert e D no ih =>
      obtain ⟨B,hb,u⟩ := single e (sub (Finset.mem_insert_self ..))
      obtain ⟨C,hc,v⟩ := ih ((Finset.subset_insert ..).trans sub)
      refine ⟨(B ∪ C) \ (B ∩ C), Finset.sdiff_subset.trans (Finset.union_subset hb hc), ?_⟩
      intro f hf
      have eq := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := fun b => m b f)
      have dif := Finset.sum_sdiff (f := fun b => m b f)
        (Finset.inter_subset_union (s := B) (t := C))
      have a := u f hf
      have b := v f hf
      rw [Finset.mem_insert]
      by_cases h : f = e
      · have := a.mpr h
        have := mt b.mp (show f ∉ D by rwa [h])
        refine iff_of_true ?_ (.inl h)
        omega
      · have := mt a.mp h
        rw [or_iff_right h,← b]
        omega
  let project (B : Finset ι) := S.filter (fun f => (∑ b ∈ B, m b f)%2 = 1)
  have onto : S.powerset ⊆ A.powerset.image project := by
    intro D hd
    have sub := Finset.mem_powerset.mp hd
    obtain ⟨B,hb,h⟩ := all D sub
    refine Finset.mem_image.mpr ⟨B,Finset.mem_powerset.mpr hb,?_⟩
    ext f
    rw [show project B = _ from rfl,Finset.mem_filter]
    exact ⟨fun p => (h _ p.1).mp p.2,fun p => ⟨sub p,(h _ (sub p)).mpr p⟩⟩
  have le := (Finset.card_le_card onto).trans Finset.card_image_le
  rw [Finset.card_powerset,Finset.card_powerset] at le
  exact le_of_not_gt (fun f => (Nat.pow_lt_pow_right (by decide : 1 < 2) f).not_ge le)

theorem fundamental_cycle (le : T ≤ G) (conn : T.Connected) (e : Sym2 V)
    (hg : e ∈ G.edgeSet) (ht : e ∉ T.edgeSet) :
    ∃ x, ∃ P : G.Walk x x, P.IsCycle ∧ ∀ f ∉ T.edgeSet, f ∈ P.edges ↔ f = e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨Q,hq⟩ := conn.exists_isPath b a
    have lift (e) (h : e ∈ Q.edges) : e ∈ G.edgeSet :=
      edgeSet_mono le (Q.edges_subset_edgeSet h)
    let U := Q.transfer G lift
    have no (f) (hf : f ∉ T.edgeSet) : f ∉ U.edges := by
      rw [show U = _ from rfl, Walk.edges_transfer]
      exact fun h => hf (Q.edges_subset_edgeSet h)
    have g := (G.mem_edgeSet).mp hg
    refine ⟨a, .cons g U, (Walk.cons_isCycle_iff _ _).mpr ⟨hq.transfer lift,no _ ht⟩,?_⟩
    intro f hf
    rw [Walk.edges_cons,List.mem_cons,or_iff_left (no _ hf)]

namespace Boundary
/-- One boundary walk, allowing bridges to be traversed in both directions. -/
structure Loop (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base

noncomputable def mult (P : Loop G) (e : Sym2 V) : ℕ := P.walk.edges.count e

/-- Every simple cycle is a sum of these boundaries modulo two. -/
def Generates (B : ι → Loop G) : Prop :=
  ∀ ⦃x⦄ (P : G.Walk x x), P.IsCycle →
    ∃ S : Finset ι, ∀ e, (∑ i ∈ S, mult (B i) e)%2 = 1 ↔ e ∈ P.edges

variable [Fintype ι] (B : ι → Loop G)

/-- Boundary walks with a nonzero edge parity vector. -/
noncomputable def live : Finset ι :=
  Finset.univ.filter (fun i => ∃ e, mult (B i) e % 2 = 1)

theorem restrict (S : Finset ι) (e : Sym2 V) :
    (∑ i ∈ S ∩ live B, mult (B i) e)%2 = (∑ i ∈ S, mult (B i) e)%2 := by
  have eq := Finset.sum_sdiff (f := fun i => mult (B i) e)
    (Finset.inter_subset_left (s₁ := S) (s₂ := live B))
  have even : (∑ i ∈ S \ (S ∩ live B), mult (B i) e)%2 = 0 := by
    rw [Finset.sum_nat_mod,Finset.sum_eq_zero]
    · rfl
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    have no : mult (B i) e % 2 ≠ 1 :=
      fun h => b (Finset.mem_inter.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h⟩⟩)
    omega
  omega

theorem rank [Fintype V] (con : G.Connected) (gen : Generates B) :
    size G + 1 - Fintype.card V ≤ (live B).card := by
  obtain ⟨T,le,tr⟩ := con.exists_isTree_le
  let S := G.edgeFinset \ T.edgeFinset
  have pick (e) (he : e ∈ S) :
      ∃ A ⊆ live B, ∀ f ∈ S, (∑ b ∈ A, mult (B b) f)%2 = 1 ↔ f = e := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp he
    obtain ⟨_,P,hp,H⟩ := fundamental_cycle le tr.connected e
      (mem_edgeFinset.mp a) (fun h => b (mem_edgeFinset.mpr h))
    obtain ⟨U,h⟩ := gen P hp
    refine ⟨U ∩ live B,Finset.inter_subset_right,?_⟩
    intro f hf
    rw [restrict, h]
    exact H _ (fun g => (Finset.mem_sdiff.mp hf).2 (mem_edgeFinset.mpr g))
  have count := parity_rows (live B) S (fun i => mult (B i)) pick
  have sizeTree := tr.card_edgeFinset
  have eq : S.card + T.edgeFinset.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (edgeFinset_mono le)
  rw [size_eq]
  omega

end Boundary
end Hobbs
end FileDFaceSpan

-- Hobbs.R2.DFaceBound
section FileDFaceBound
/-! Count actual occurrences of edges in boundary walks. A walk with an
edge used exactly once contains a cycle no longer than the walk. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
universe u v
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {ι : Type v} {x y z : V} {t p : ℕ}

private theorem unique_segment (h : G.Adj x y) {W : G.Walk z z}
    (one : W.edges.count s(x,y) = 1) (occ : h.toWalk.IsSubwalk W) :
    ∃ m, ∃ _ : Ring G m, m ≤ W.length := by
  obtain ⟨A,B,rfl⟩ := occ
  have miss : s(x,y) ∉ (B.append A).edges := by
    rw [Walk.edges_append,Walk.edges_append,List.count_append,List.count_append,
      Adj.edges_toWalk] at one
    simp at one
    rw [← List.count_eq_zero,Walk.edges_append,List.count_append]
    omega
  have cyc := (Walk.cons_isCycle_iff (B.append A).bypass h).mpr
    ⟨Walk.bypass_isPath _,fun e => miss ((B.append A).edges_bypass_subset_edges e)⟩
  refine ⟨_,Ring.ofWalk cyc,?_⟩
  have len := (B.append A).length_bypass_le_length
  rw [Walk.length_append] at len
  rw [Walk.length_cons,Walk.length_append,Walk.length_append,Adj.length_toWalk]
  omega

theorem ring_of_once (W : Loop G) (e : Sym2 V) (one : mult W e = 1) :
    ∃ m, ∃ _ : Ring G m, m ≤ W.walk.length := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    unfold mult at one
    have mem := List.count_pos_iff.mp (show 0 < W.walk.edges.count s(x,y) by omega)
    have adj := W.walk.adj_of_mem_edges mem
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges adj).mpr mem with h | h
    · exact unique_segment adj one h
    · exact unique_segment adj.symm (by rwa [Sym2.eq_swap]) h

private theorem list_total {α : Type*} [DecidableEq α] (S : Finset α) (L : List α)
    (sub : ∀ e ∈ L, e ∈ S) : (∑ e ∈ S, L.count e) = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h := sub a (by simp)
    have t := ih (fun e he => sub e (by simp [he]))
    simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,t,List.length_cons]
    simp [h]

theorem length_sum [Fintype V] (W : G.Walk x y) :
    (∑ e ∈ G.edgeFinset, W.edges.count e) = W.length := by
  rw [list_total G.edgeFinset W.edges
    (fun _ he => mem_edgeFinset.mpr (W.edges_subset_edgeSet he)), Walk.length_edges]

/-- A sparse system of closed walks with an exterior walk split at the ports.
The generating condition is over F₂. Neither a rank estimate nor a lower
bound on face lengths is part of the data. -/
structure Filling (G : SimpleGraph V) {t : ℕ} (port : Fin t → V) (m : ℕ) where
  inside : Fin m → Loop G
  outside : ∀ i, G.Walk (port i) (port (nxt i))
  generates : Generates inside
  sparse : ∀ e : Sym2 V,
    (∑ f, mult (inside f) e) + (∑ i, (outside i).edges.count e) ≤ 2

namespace Filling
variable {m : ℕ} {port : Fin t → V} (F : Filling G port m)

theorem total [Fintype V] :
    (∑ f, (F.inside f).walk.length) + (∑ i, (F.outside i).length) ≤ 2 * size G := by
  have bound := Finset.sum_le_sum (s := G.edgeFinset) (fun e _ => F.sparse e)
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := G.edgeFinset),Finset.sum_const,smul_eq_mul,Nat.mul_comm,← size_eq] at bound
  simp only [mult,length_sum] at bound
  exact bound

theorem interior {f : Fin m} (h : f ∈ live F.inside) :
    ∃ j, ∃ _ : Ring G j, j ≤ (F.inside f).walk.length := by
  obtain ⟨_,e,odd⟩ := Finset.mem_filter.mp h
  have up := (Finset.single_le_sum (s := Finset.univ)
    (f := fun i => mult (F.inside i) e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))
  have := F.sparse e
  exact ring_of_once _ e (by omega)

theorem count [Fintype V] (con : G.Connected) {g : ℕ}
    (girth : ∀ ⦃n⦄ (_ : Ring G n), g ≤ n) :
    g * (size G + 1 - Fintype.card V) + (∑ i, (F.outside i).length) ≤ 2 * size G := by
  have a := rank F.inside con F.generates
  have b : g * (live F.inside).card ≤ ∑ f, (F.inside f).walk.length := by
    rw [show g * (live F.inside).card = ∑ _f ∈ live F.inside, g by simp [Nat.mul_comm]]
    refine (Finset.sum_le_sum (s := live F.inside)
      (g := fun f => (F.inside f).walk.length) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
    intro f hf
    obtain ⟨_,Y,h⟩ := F.interior hf
    exact (girth Y).trans h
  exact (Nat.add_le_add_right ((Nat.mul_le_mul_left g a).trans b) _).trans F.total

theorem weighted [Fintype V] (con : G.Connected) (hw : Weights w)
    (hg : High G w p) (even : 2 ∣ p) :
    (p+2) * (size G + 1 - Fintype.card V) + 2 * (∑ i, (F.outside i).length) ≤ 4 * size G := by
  obtain ⟨q,rfl⟩ := even
  have c := F.count con (g := q + 1) (by
    intro n Y
    have := hg Y
    have := (Y.mass_bounds w hw).2
    omega)
  rw [show 2*q + 2 = 2*(q+1) by omega,Nat.mul_assoc]
  omega

end Filling
end Hobbs.Boundary
end FileDFaceBound

-- Hobbs.R2.DThin
section FileDThin
/-! Section D. Construct the required sparse generating system outright
for trees and unicyclic graphs, allowing an arbitrary set of ports. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
universe u v
variable {V : Type u} {α : Type v} {G : SimpleGraph V} {x y : V}

theorem all_cycles_contain [Fintype V] (con : G.Connected) (thin : size G ≤ Fintype.card V)
    {P : G.Walk x x} (hp : P.IsCycle) {Q : G.Walk y y} (hq : Q.IsCycle)
    (e : Sym2 V) (he : e ∈ P.edges) : e ∈ Q.edges := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    let T := G.deleteEdges {s(a,b)}
    have ct : T.Connected := con.connected_delete_edge_of_not_isBridge
      (fun g => g.notMem_edges_of_isCycle hp he)
    have small : size T < size G := by
      rw [size_eq,size_eq]
      apply Finset.card_lt_card
      exact (Finset.ssubset_iff_of_subset (edgeFinset_mono (show T ≤ G from G.deleteEdges_le _))).mpr
        ⟨s(a,b),mem_edgeFinset.mpr (P.edges_subset_edgeSet he),by simp [T]⟩
    have tree : T.IsTree := by
      refine isTree_iff_connected_and_card.mpr ⟨ct,?_⟩
      have lo := ct.card_vert_le_card_edgeSet_add_one
      change size T + 1 = Nat.card V
      rw [Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card] at lo
      change Fintype.card V ≤ size T + 1 at lo
      omega
    by_contra no
    have lift (d) (hd : d ∈ Q.edges) : d ∈ T.edgeSet := by
      rw [show T = _ from rfl,edgeSet_deleteEdges]
      exact ⟨Q.edges_subset_edgeSet hd,fun h => no ((Set.mem_singleton_iff.mp h) ▸ hd)⟩
    exact tree.isAcyclic _ (hq.transfer lift)

/-- A closed boundary before cutting at the ports. -/
structure Surface (G : SimpleGraph V) where
  m : ℕ
  inside : Fin m → Loop G
  outside : Loop G
  generates : Generates inside
  sparse : ∀ e, (∑ i, mult (inside i) e) + mult outside e ≤ 2

def Surface.visits (D : Surface G) (v : V) := v ∈ D.outside.walk.support

theorem thin_surface [Fintype V] (con : G.Connected) (thin : size G ≤ Fintype.card V) :
    ∃ D : Surface G, ∀ v, D.visits v := by
  by_cases f : G.IsAcyclic
  · obtain ⟨a⟩ := con.nonempty
    obtain ⟨W,all,cap⟩ := extend_loop con (fun _ => 0) (.nil : G.Walk a a)
      (by simp) (by simp)
    refine ⟨⟨0,Fin.elim0,⟨a,W⟩,?_,?_⟩,all⟩
    · exact fun _ P h => (f P h).elim
    · intro e
      rw [Fin.sum_univ_zero]
      exact cap e
  unfold SimpleGraph.IsAcyclic at f
  push Not at f
  obtain ⟨a,P,hp⟩ := f
  have once (e) : P.edges.count e ≤ 1 :=
    List.nodup_iff_count_le_one.mp hp.edges_nodup e
  obtain ⟨W,all,cap⟩ := extend_loop con (fun e => P.edges.count e) P
    (fun e => by have := once e; omega)
    (fun _ _ h => P.snd_mem_support_of_mem_edges (List.count_pos_iff.mp h))
  refine ⟨⟨1,fun _ => ⟨a,P⟩,⟨a,W⟩,?_,?_⟩,all⟩
  · intro y Q hq
    refine ⟨{0},?_⟩
    intro e
    rw [Finset.sum_singleton]
    change P.edges.count e % 2 = 1 ↔ e ∈ Q.edges
    have iff : e ∈ P.edges ↔ e ∈ Q.edges :=
      ⟨all_cycles_contain con thin hp hq e,all_cycles_contain con thin hq hp e⟩
    rw [← iff,← List.count_pos_iff]
    have := once e
    omega
  · intro e
    rw [Fin.sum_univ_one]
    exact cap e

theorem Surface.cut [Fintype α] [DecidableEq α] [Nonempty α] (D : Surface G)
    (label : α → V) (h : ∀ a, D.visits (label a)) :
    ∃ (k : ℕ) (f : Fin k → α), Function.Bijective f ∧
      Nonempty (Filling G (label ∘ f) D.m) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨A,B,eq⟩ := D.outside.walk.mem_support_iff_exists_append.mp (h a)
  have visit (s : α) (_ : s ∈ Finset.univ) : label s ∈ (B.append A).support := by
    have t : label s ∈ D.outside.walk.support := h s
    rw [eq,Walk.mem_support_append_iff] at t
    rw [Walk.mem_support_append_iff]
    exact t.symm
  obtain ⟨k,f,inj,im,X,occ⟩ := partition_loop label Finset.univ a (Finset.mem_univ _)
    (B.append A) visit
  have onto (s : α) : ∃ i, f i = s := by
    have m : s ∈ Finset.univ.image f := im.symm ▸ Finset.mem_univ s
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp m
    exact ⟨i,e⟩
  refine ⟨k,f,⟨inj,onto⟩,⟨⟨D.inside,X,D.generates,?_⟩⟩⟩
  intro e
  have orig : mult D.outside e = (B.append A).edges.count e := by
    unfold mult
    rw [eq,Walk.edges_append,Walk.edges_append,List.count_append,List.count_append,Nat.add_comm]
  rw [occ,← orig]
  exact D.sparse e

end Hobbs.Boundary
end FileDThin

-- Hobbs.R2.DCount
section FileDCount
/-! The edge and rank decomposition at a fixed ring. Isolated components
of the complement are kept in the sum and have zero contribution. -/
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n q : ℕ} {i j : Fin n} {x y : V} {C : Ring G n}

def attachments (C : Ring G n) (t : C.off.ConnectedComponent) : Finset (Fin n) :=
  Finset.univ.filter (fun i => C.off.connectedComponentMk (C.v i) = t)

variable {t : C.off.ConnectedComponent}

@[simp] theorem mem_attachments : i ∈ C.attachments t ↔ C.v i ∈ t.supp := by
  simp [attachments,ConnectedComponent.mem_supp_iff]

theorem attachments_eq (hx : x ∈ t.supp) : C.attachments t = C.ports x := by
  ext i
  rw [mem_attachments,mem_ports,ConnectedComponent.mem_supp_iff,← (t.mem_supp_iff _).mp hx,
    ConnectedComponent.eq]
  exact ⟨Reachable.symm,Reachable.symm⟩

theorem attachments_disjoint {s : C.off.ConnectedComponent} (ne : s ≠ t) :
    Disjoint (C.attachments s) (C.attachments t) := by
  apply Finset.disjoint_left.mpr
  intro a u v
  exact ne (ConnectedComponent.eq_of_common_vertex (mem_attachments.mp u) (mem_attachments.mp v))

theorem off_of_external (h : G.Adj x y) (a : x ∉ C.vertices) : C.off.Adj x y :=
  ⟨h,fun i e => (a ⟨i,e⟩).elim,fun i _ e => a ⟨nxt i,e⟩⟩

private theorem reach_rim (C : Ring G n) (P : G.Walk x y) (hy : y ∈ C.vertices) :
    ∃ i, C.off.Reachable x (C.v i) := by
  induction P with
  | nil =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨i,.rfl⟩
  | @cons a b d e P ih =>
    by_cases h : a ∈ C.vertices
    · obtain ⟨i,rfl⟩ := h
      exact ⟨i,.rfl⟩
    obtain ⟨i,f⟩ := ih hy
    exact ⟨i,(off_of_external e h).reachable.trans f⟩

theorem attachments_nonempty (con : G.Connected) (t : C.off.ConnectedComponent) :
    (C.attachments t).Nonempty := by
  obtain ⟨x,hx⟩ := t.nonempty_supp
  let i : Fin n := ⟨0, by have := C.three; omega⟩
  obtain ⟨P⟩ := con.preconnected x (C.v i)
  obtain ⟨j,h⟩ := reach_rim C P (C.vertex i)
  rw [attachments_eq hx]
  exact ⟨j,mem_ports.mpr h⟩

/-- At a sole attachment every non-port vertex of the component is closed
under taking neighbors, even in the whole graph. -/
private theorem closed_except_port (hi : C.v i ∈ t.supp)
    (one : (C.attachments t).card ≤ 1) (hx : x ∈ t.supp) (ne : x ≠ C.v i) :
    x ∉ C.vertices ∧ (∀ y, G.Adj x y → y ∈ t.supp) := by
  have ext : x ∉ C.vertices := by
    rintro ⟨j,rfl⟩
    exact ne (congrArg C.v (Finset.card_le_one.mp one
      _ (mem_attachments.mpr hx) _ (mem_attachments.mpr hi)))
  exact ⟨ext,fun _ e => t.mem_supp_of_adj_mem_supp hx (off_of_external e ext)⟩

theorem attachments_two [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (con : G.Connected) (cover : G ≤ shortPart G w q) (act : active t) :
    2 ≤ (C.attachments t).card := by
  by_contra! few
  have one : (C.attachments t).card ≤ 1 := by omega
  obtain ⟨i,hi⟩ := attachments_nonempty con t
  have hi' := mem_attachments.mp hi
  obtain ⟨y,e⟩ := (supported hi').mpr act
  have hy := t.mem_supp_of_adj_mem_supp hi' e
  have next {z} (hz : z ∈ t.supp) (ne : z ≠ C.v i) :=
    (closed_except_port hi' one hz ne).2
  have force {z} (hz : z ∈ t.supp) (adj : G.Adj (C.v i) z) : z = y :=
    off_unique sub (off_of_external adj.symm (closed_except_port hi' one hz adj.ne.symm).1).symm e
  obtain ⟨m,Y,a,_,o⟩ := cover e.1
  rcases o with ⟨u,v⟩ | ⟨u,v⟩
  · have all (j) : Y.v j ∈ t.supp := by
      apply cyclic_induction (fun j => Y.v j ∈ t.supp) (i:=a) (u.symm ▸ hi')
      intro r hr
      by_cases h : Y.v r = C.v i
      · rw [Y.inj (h.trans u.symm), v]
        exact hy
      exact next hr h _ (Y.adj r)
    have g := Y.back a
    rw [u] at g
    exact Y.sides_distinct a ((force (all _) g).trans v.symm)
  · have all (j) : Y.v j ∈ t.supp := by
      by_contra miss
      have hh := cyclic_induction (fun j => Y.v j ∉ t.supp) miss (j:=a)
      apply hh
      · intro r hr h
        by_cases eq : Y.v (nxt r) = C.v i
        · exact hr (by rw [show r = a by simpa using congrArg prv (Y.inj (eq.trans v.symm)),u]; exact hy)
        exact hr (next h eq _ (Y.adj r).symm)
      · rw [u]
        exact hy
    have g := Y.adj (nxt a)
    rw [v] at g
    have z := Y.sides_distinct (nxt a)
    rw [prv_nxt,u] at z
    exact z (force (all _) g).symm

variable [Fintype V]

theorem degree_off (C : Ring G n) (x : V) :
    G.degree x = C.off.degree x + 2*(if x ∈ C.vertices then 1 else 0) := by
  by_cases h : x ∈ C.vertices
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := h
    have eq : G.neighborFinset (C.v i) =
        C.off.neighborFinset (C.v i) ∪ {C.v (prv i),C.v (nxt i)} := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro e
        by_cases a : y = C.v (prv i)
        · exact .inr (.inl a)
        by_cases b : y = C.v (nxt i)
        · exact .inr (.inr b)
        refine .inl ⟨e,fun j u v => b (by rw [← C.inj u, v]),?_⟩
        intro j u v
        apply a
        rw [← C.inj v,prv_nxt,u]
      · rintro (e|rfl|rfl)
        · exact e.1
        · exact C.back _
        · exact C.adj _
    have dis : Disjoint (C.off.neighborFinset (C.v i)) {C.v (prv i),C.v (nxt i)} := by
      apply Finset.disjoint_left.mpr
      intro y u v
      have z := off_not_sides ((mem_neighborFinset ..).mp u)
      simp only [Finset.mem_insert,Finset.mem_singleton] at v
      exact v.elim (fun h => z.1 h.symm) (fun h => z.2 h.symm)
    rw [← card_neighborFinset_eq_degree, eq, Finset.card_union_of_disjoint dis,
      Finset.card_pair (C.sides_distinct i),card_neighborFinset_eq_degree,Nat.mul_one]
  · have eq : G.neighborFinset x = C.off.neighborFinset x := by
      ext y
      rw [mem_neighborFinset,mem_neighborFinset]
      exact ⟨fun e => off_of_external e h,fun e => e.1⟩
    rw [if_neg h, ← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree]
    simp

theorem size_off (C : Ring G n) : size C.off + n = size G := by
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => degree_off C x)
  have id : Finset.univ.filter (fun x => x ∈ C.vertices) = C.vertices.toFinset := by ext; simp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,id,Set.toFinset_card,
    ← Nat.card_eq_fintype_card,C.vertex_count,Nat.cast_id,sum_degrees_eq_twice_card_edges,
    sum_degrees_eq_twice_card_edges,← size_eq,← size_eq] at sum
  omega

omit [Fintype V] in
theorem count_attachments (C : Ring G n) [Fintype C.off.ConnectedComponent] :
    ∑ t, (C.attachments t).card = n := by
  simp only [attachments,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem bridge_edges (C : Ring G n) [Fintype C.off.ConnectedComponent] :
    (∑ t : C.off.ConnectedComponent, edges t) + n = size G := by
  rw [count_edges,size_off]

theorem isolated_contribution (no : ¬active t) :
    rank t + ((C.attachments t).card - 1) = 0 := by
  have one : (C.attachments t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have u := mem_attachments.mp ha
    have v := mem_attachments.mp hb
    apply C.inj
    exact (show ∀ x y, x ∈ t.supp → C.off.Walk x y → x = y by
      intro x y hx P
      cases P with
      | nil => rfl
      | cons e _ => exact (no ⟨_,hx,_,e⟩).elim) _ _ u
        (Classical.choice (t.reachable_of_mem_supp u v))
  rw [isolated no]
  omega

theorem bridge_rank (C : Ring G n) [Fintype C.off.ConnectedComponent] (con : G.Connected) :
    1 + (∑ t : C.off.ConnectedComponent, (rank t + ((C.attachments t).card - 1))) =
      size G + 1 - Fintype.card V := by
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun t : C.off.ConnectedComponent => fun _ => relation t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, count_vertices,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at eq
  have pos (t : C.off.ConnectedComponent) (_ : t ∈ Finset.univ) : 1 ≤ (C.attachments t).card :=
    Finset.card_pos.mpr (attachments_nonempty con t)
  have le := Finset.sum_le_sum pos
  rw [count_attachments,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at le
  rw [Finset.sum_add_distrib,Finset.sum_tsub_distrib _ pos,count_attachments,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one]
  have := bridge_edges C
  omega

end
end Hobbs.Ring
end FileDCount

-- Hobbs.R2.DBridge
section FileDBridge
/-! Section H.1. Apply the closed-walk count to a component of the actual
rim complement. The remaining topological premise is made explicit as a
sparse generating family on that component with one exterior port tour. -/

open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}
variable {i j : Fin n}

def PortOrder (C : Ring G n) (t : C.off.ConnectedComponent) {k : ℕ} (σ : Fin k → Fin n) : Prop :=
  Function.Injective σ ∧ Finset.univ.image σ = C.attachments t

variable {σ : Fin k → Fin n}

theorem PortOrder.mem (h : C.PortOrder t σ) (i : Fin k) : σ i ∈ C.attachments t :=
  h.2 ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem PortOrder.count (h : C.PortOrder t σ) : k = (C.attachments t).card := by
  rw [← h.2,Finset.card_image_of_injective _ h.1,Finset.card_univ,Fintype.card_fin]

def PortOrder.point (h : C.PortOrder t σ) (i : Fin k) : t.supp :=
  ⟨C.v (σ i),mem_attachments.mp (h.mem i)⟩

def tour (C : Ring G n) (w : V → V → ℕ) {k : ℕ} (σ : Fin k → Fin n) :=
  ∑ i, C.offDist w (σ i) (σ (nxt i))

def minTour (C : Ring G n) (w : V → V → ℕ) (t : C.off.ConnectedComponent) :=
  sInf {m | ∃ k, ∃ σ : Fin k → Fin n, C.PortOrder t σ ∧ C.tour w σ = m}

theorem PortOrder.tour_le (h : C.PortOrder t σ) (w : V → V → ℕ) :
    C.minTour w t ≤ C.tour w σ :=
  Nat.sInf_le (s := {m | ∃ k, ∃ f : Fin k → Fin n, C.PortOrder t f ∧ C.tour w f = m})
    ⟨k,σ,h,rfl⟩

theorem PortOrder.optimal (h : C.PortOrder t σ) (w : V → V → ℕ) :
    ∃ π : Fin k → Fin n, C.PortOrder t π ∧ C.tour w π = C.minTour w t := by
  obtain ⟨m,π,b,e⟩ := Nat.sInf_mem
    (s := {m | ∃ r, ∃ π : Fin r → Fin n, C.PortOrder t π ∧ C.tour w π = m})
    ⟨_,k,σ,h,rfl⟩
  have eq := b.count.trans h.count.symm
  subst m
  exact ⟨π,b,e⟩

/-- The open construction problem for a bridge. The data are walks in the
induced component graph. Generation and sparsity concern individual edges. -/
structure BridgeDisk (C : Ring G n) (t : C.off.ConnectedComponent) (k : ℕ) where
  order : Fin k → Fin n
  lists : C.PortOrder t order
  cells : ℕ
  filling : Boundary.Filling t.toSimpleGraph lists.point cells

namespace BridgeDisk
variable (D : C.BridgeDisk t k)

def segment (i : Fin k) : C.off.Walk (C.v (D.order i)) (C.v (D.order (nxt i))) :=
  (D.filling.outside i).map t.toSimpleGraph_hom

theorem length_segment (i : Fin k) :
    (D.segment i).length = (D.filling.outside i).length :=
  Walk.length_map _ _

theorem segment_le (hw : Weights w) (i : Fin k) :
    C.offDist w (D.order i) (D.order (nxt i)) ≤ 2*(D.filling.outside i).length := by
  rw [← D.length_segment]
  exact (shortest_le w (D.segment i)).trans (route_bounds hw _).2

theorem girth (hg : High G w p) : High t.toSimpleGraph (weight t w) p := by
  intro m Y
  let Z : Ring G m := {
    three := Y.three
    v i := (Y.v i).val
    inj := fun _ _ h => Y.inj (Subtype.ext h)
    adj i := C.off_le (Y.adj i) }
  exact hg Z

variable [Fintype V]
theorem raw (hw : Weights w) (hg : High G w p) (even : 2 ∣ p) :
    (p+2)*rank t + 2*(∑ i, (D.filling.outside i).length) ≤ 4*edges t := by
  have wt : Weights (weight t w) :=
    ⟨fun _ _ => hw.symm _ _,fun _ _ => hw.cases _ _⟩
  have bill := D.filling.weighted t.connected_toSimpleGraph wt (girth hg) even
  rw [rank,Parts.order,Nat.card_eq_fintype_card]
  exact bill

include D in
/-- Unweighted statement (D.1) with the minimum over all cyclic orders. -/
theorem unweighted {g : ℕ} (low : ∀ ⦃b⦄ (_ : Ring G b), g ≤ b) :
    g * rank t + C.minTour (fun _ _ => 1) t ≤ 2 * edges t := by
  have lower ⦃b⦄ (Y : Ring t.toSimpleGraph b) : g ≤ b :=
    low (show Ring G b from ⟨Y.three,fun i => (Y.v i).val,
      fun _ _ h => Y.inj (Subtype.ext h),fun i => C.off_le (Y.adj i)⟩)
  have bound := D.filling.count t.connected_toSimpleGraph lower
  have each (i : Fin k) :
      C.offDist (fun _ _ => 1) (D.order i) (D.order (nxt i)) ≤ (D.filling.outside i).length := by
    refine (shortest_le (fun _ _ => 1) (D.segment i)).trans ?_
    simp [route,D.length_segment]
  have h := (D.lists.tour_le (fun _ _ => 1)).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i))
  rw [rank,Parts.order,Nat.card_eq_fintype_card]
  exact (Nat.add_le_add_left h _).trans bound

include D in
/-- The weighted bill for any number of ports. -/
theorem multi (hw : Weights w) (hg : High G w p) (even : 2 ∣ p) :
    (p+2)*rank t + C.minTour w t ≤ 4*edges t := by
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => D.segment_le hw i)
  rw [← Finset.mul_sum] at sum
  have bound := (D.lists.tour_le w).trans sum
  have := D.raw hw hg even
  omega

/-- The two-port case selects a path by number of edges, independently of
the weight used to determine which rim is longest. -/
theorem two (E : C.BridgeDisk t 2) (hw : Weights w) (hg : High G w p) (even : 2 ∣ p) :
    ∃ i ∈ C.attachments t, ∃ j ∈ C.attachments t, i ≠ j ∧
      ∃ P : C.off.Walk (C.v i) (C.v j), P.IsPath ∧
        (∀ Q : C.off.Walk (C.v i) (C.v j), P.length ≤ Q.length) ∧
        (p+2)*rank t + 4*P.length ≤ 4*edges t ∧ route w P ≤ 2*P.length := by
  let i := E.order 0
  let j := E.order 1
  have ne : i ≠ j := E.lists.1.ne (by decide)
  let A : C.off.Walk (C.v i) (C.v j) := E.segment 0
  let B : C.off.Walk (C.v j) (C.v i) := E.segment 1
  let costs : Set ℕ := {d | ∃ P : C.off.Walk (C.v i) (C.v j), P.length = d}
  obtain ⟨P,hP⟩ := Nat.sInf_mem (s := costs) ⟨_,A,rfl⟩
  have least (Q : C.off.Walk (C.v i) (C.v j)) : P.bypass.length ≤ Q.length :=
    P.length_bypass_le_length.trans (hP.le.trans (Nat.sInf_le (s := costs) ⟨Q,rfl⟩))
  have a := (least A).trans (E.length_segment 0).le
  have b := least B.reverse
  rw [Walk.length_reverse] at b
  have c := b.trans (E.length_segment 1).le
  have bound := E.raw hw hg even
  rw [Fin.sum_univ_two] at bound
  exact ⟨i,E.lists.mem 0,j,E.lists.mem 1,ne,P.bypass,P.bypass_isPath,least,
    by omega,(route_bounds hw _).2⟩

end BridgeDisk
end
end Hobbs.Ring
end FileDBridge

-- Hobbs.R2.DDisk
section FileDDisk
/-! Convert a common exterior walk into a cyclic order on bridge ports.
This discharges the remaining surface hypothesis for rank at most one. -/

open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p k : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

/-- A vertex of an actual bridge corresponding to a port index. -/
def atPort (t : C.off.ConnectedComponent) (i : C.attachments t) : t.supp :=
  ⟨C.v i.val,mem_attachments.mp i.property⟩

theorem disk_of_surface (ports : (C.attachments t).Nonempty)
    (D : Boundary.Surface t.toSimpleGraph) (on : ∀ a, D.visits (atPort t a))
    (hk : (C.attachments t).card = k) : Nonempty (C.BridgeDisk t k) := by
  have : Nonempty (C.attachments t) := ports.to_subtype
  obtain ⟨r,f,bij,⟨F⟩⟩ := D.cut (atPort t) on
  let σ : Fin r → Fin n := fun i => (f i).val
  have order : C.PortOrder t σ := by
    refine ⟨fun i j h => bij.1 (Subtype.ext h),?_⟩
    ext i
    constructor
    · intro u
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp u
      exact (f j).property
    · intro u
      obtain ⟨j,h⟩ := bij.2 ⟨i,u⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val h⟩
  have eq := order.count.trans hk
  rw [← eq]
  exact ⟨⟨σ,order,D.m,F⟩⟩

theorem disk_of_rank_le_one [Fintype V] (con : G.Connected) (low : rank t ≤ 1)
    (hk : (C.attachments t).card = k) : Nonempty (C.BridgeDisk t k) := by
  have thin : size t.toSimpleGraph ≤ Fintype.card t.supp := by
    have e := relation t
    rw [Parts.order,Nat.card_eq_fintype_card] at e
    change edges t ≤ _
    omega
  obtain ⟨D,hD⟩ := Boundary.thin_surface t.connected_toSimpleGraph thin
  exact disk_of_surface (attachments_nonempty con t) D (fun _ => hD _) hk

theorem thin_bridge_bill [Fintype V] (con : G.Connected) (low : rank t ≤ 1)
    (hw : Weights w) (hg : High G w p) (even : 2 ∣ p) :
    (p+2)*rank t + C.minTour w t ≤ 4*edges t := by
  obtain ⟨E⟩ := disk_of_rank_le_one con low rfl
  exact E.multi hw hg even

end Hobbs.Ring
end FileDDisk

-- Hobbs.R2.DFinance
section FileDFinance
/-! Section H. Local charges at the components remaining after rim edge
deletion. The only structural premise on a bridge with positive charge
and rank at least two is the existence of a sparse generating system. -/

open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

def extra (C : Ring G n) (t : C.off.ConnectedComponent) :=
  rank t + ((C.attachments t).card - 1)

def deficit (C : Ring G n) (p : ℕ) (t : C.off.ConnectedComponent) :=
  (p+2)*C.extra t - 4*edges t

def Passage.owner (P : Passage C) := C.off.connectedComponentMk (C.v P.a)

theorem Passage.at_left (P : Passage C) : P.a ∈ C.attachments P.owner :=
  mem_attachments.mpr rfl

theorem Passage.at_right (P : Passage C) : P.b ∈ C.attachments P.owner :=
  mem_attachments.mpr (ConnectedComponent.sound P.walk.reachable.symm)

theorem Passage.distinct_of_owner {P Q : Passage C} (h : P.owner ≠ Q.owner) :
    P.Distinct Q := fun e => h (ConnectedComponent.sound e)

def Passage.Eligible (P : Passage C) (w : V → V → ℕ) (p : ℕ) : Prop :=
  (C.attachments P.owner).card = 2 ∧ P.span w ≤ C.arc w P.b P.a ∧
  4*P.walk.length < p+2

def Passage.mFee (P : Passage C) (w : V → V → ℕ) (p : ℕ) :=
  p+2 - 2*P.wt w

def Passage.rFee (P : Passage C) (w : V → V → ℕ) :=
  2*gap P.a P.b - P.wt w

def multiFee (C : Ring G n) (w : V → V → ℕ) (p : ℕ) (t : C.off.ConnectedComponent) :=
  (p+2)*((C.attachments t).card - 1) - C.minTour w t

/-- The residue of D. Ranks zero and one are handled constructively. -/
def BridgeSystems (C : Ring G n) (p : ℕ) : Prop :=
  ∀ t : C.off.ConnectedComponent, active t → 0 < C.deficit p t → 2 ≤ rank t →
    Nonempty (C.BridgeDisk t (C.attachments t).card)

structure RimRules (C : Ring G n) [Fintype V] [DecidableRel G.Adj] (w : V → V → ℕ) (p : ℕ) :
    Prop where
  sub : ∀ v, G.degree v ≤ 3
  hw : Weights w
  con : G.Connected
  cover : G ≤ shortPart G w (2*p)
  hg : High G w p
  first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p
  cap : 3*C.mass w < 8*p
  long : C.Longest w
  four : 4 ∣ p

namespace RimRules
variable [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
include H

theorem width (active : Parts.active t) :
    2 ≤ (C.attachments t).card ∧ (C.attachments t).card ≤ 4 ∧
    (3*C.mass w < 4*p → (C.attachments t).card = 2) := by
  have low := attachments_two H.sub H.con H.cover active
  obtain ⟨x,hx⟩ := t.nonempty_supp
  have hi := H.long.four_ports H.sub H.hw H.hg H.first H.cap x
  have sm := (H.long.port_bounds H.sub H.hw H.hg x H.cap).2
  rw [← attachments_eq hx] at hi sm
  exact ⟨low,hi,by omega⟩

omit H [Fintype V] [DecidableRel G.Adj] in
theorem active_of_deficit [Fintype V] (pos : 0 < C.deficit p t) : active t := by
  by_contra none
  have eq := isolated_contribution none
  unfold deficit extra at pos
  rw [eq] at pos
  simp at pos

theorem disk (supply : C.BridgeSystems p) (pos : 0 < C.deficit p t) :
    Nonempty (C.BridgeDisk t (C.attachments t).card) := by
  by_cases h : rank t ≤ 1
  · exact disk_of_rank_le_one H.con h rfl
  exact supply t (active_of_deficit pos) pos (by omega)

theorem more (supply : C.BridgeSystems p) (pos : 0 < C.deficit p t)
    (ne : (C.attachments t).card ≠ 2) :
    ((C.attachments t).card = 3 ∨ (C.attachments t).card = 4) ∧
    C.minTour w t < (p+2)*((C.attachments t).card - 1) ∧
    C.deficit p t ≤ C.multiFee w p t := by
  obtain ⟨D⟩ := H.disk supply pos
  have count := H.width (active_of_deficit pos)
  have b := D.multi H.hw H.hg (dvd_trans (by decide : 2 ∣ 4) H.four)
  unfold deficit extra multiFee at *
  rw [Nat.mul_add] at pos ⊢
  omega

theorem passage (supply : C.BridgeSystems p) (pos : 0 < C.deficit p t)
    (two : (C.attachments t).card = 2) :
    ∃ P : Passage C, P.owner = t ∧ P.Eligible w p ∧
      C.deficit p t + 4*P.walk.length ≤ p+2 := by
  have existsD := H.disk supply pos
  rw [two] at existsD
  obtain ⟨D⟩ := existsD
  obtain ⟨a,ha,b,hb,ne,P,hp,_,bill,_⟩ := D.two H.hw H.hg
    (dvd_trans (by decide : 2 ∣ 4) H.four)
  let U : Passage C := ⟨a,b,ne,P,hp⟩
  obtain ⟨Q,ord,ends,len⟩ := U.orient w
  have owner : Q.owner = t := by
    unfold Passage.owner
    rcases ends with h | h
    · rw [h.1]
      exact mem_attachments.mp ha
    rw [h.1]
    exact mem_attachments.mp hb
  have bound : C.deficit p t + 4*Q.walk.length ≤ p+2 := by
    rw [len]
    change C.deficit p t + 4*P.length ≤ _
    unfold deficit extra at pos ⊢
    rw [two,Nat.mul_add] at pos ⊢
    simp only [show (2:ℕ)-1=1 from rfl,Nat.mul_one] at pos ⊢
    omega
  exact ⟨Q,owner,⟨by rw [owner,two],ord,by omega⟩,bound⟩

end RimRules
end
end Hobbs.Ring
end FileDFinance

-- Hobbs.R2.UBudget
section FileUBudget
/-! A bound on the length of any closed walk visiting the ports suffices
for the long-rim argument. Edges may occur on the walk with multiplicity. -/
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

def TourBudget (C : Ring G n) (p : ℕ) (t : C.off.ConnectedComponent) : Prop :=
  ∃ x, ∃ P : t.toSimpleGraph.Walk x x, (∀ i, atPort t i ∈ P.support) ∧
    2*P.length + (p+2)*rank t ≤ 4*edges t

structure Measured (C : Ring G n) (p : ℕ) (t : C.off.ConnectedComponent) (k : ℕ) where
  order : Fin k → Fin n
  lists : C.PortOrder t order
  outside : ∀ i, C.off.Walk (C.v (order i)) (C.v (order (nxt i)))
  cost : (p+2)*rank t + 2*(∑ i, (outside i).length) ≤ 4*edges t

theorem BridgeDisk.measured [Fintype V] (D : C.BridgeDisk t k) (hw : Weights w)
    (hg : High G w p) (even : 2 ∣ p) : Nonempty (C.Measured p t k) := by
  refine ⟨D.order,D.lists,D.segment,?_⟩
  simp only [D.length_segment]
  exact D.raw hw hg even

theorem TourBudget.measured [Fintype V] (con : G.Connected) (h : C.TourBudget p t) :
    Nonempty (C.Measured p t (C.attachments t).card) := by
  obtain ⟨x,P,on,bound⟩ := h
  obtain ⟨a,ha⟩ := attachments_nonempty con t
  let b : C.attachments t := ⟨a,ha⟩
  obtain ⟨A,B,eq⟩ := P.mem_support_iff_exists_append.mp (on b)
  have visit (s : C.attachments t) (_ : s ∈ Finset.univ) :
      atPort t s ∈ (B.append A).support := by
    have q := on s
    rw [eq,Walk.mem_support_append_iff] at q
    rw [Walk.mem_support_append_iff]
    exact q.symm
  obtain ⟨r,f,inj,im,X,occ⟩ := Boundary.partition_loop (atPort t) Finset.univ b
    (Finset.mem_univ _) (B.append A) visit
  let σ : Fin r → Fin n := fun i => (f i).val
  have order : C.PortOrder t σ := by
    refine ⟨fun i j h => inj (Subtype.ext h),?_⟩
    ext i
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact (f j).property
    · intro h
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp
        (show (⟨i,h⟩ : C.attachments t) ∈ Finset.univ.image f by rw [im]; exact Finset.mem_univ _)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val e⟩
  have sum : ∑ i, (X i).length = P.length := by
    have s := Finset.sum_congr (s₁ := t.toSimpleGraph.edgeFinset) rfl (fun e _ => occ e)
    rw [Finset.sum_comm,Boundary.length_sum,Walk.length_append] at s
    simp only [Boundary.length_sum] at s
    rw [eq,Walk.length_append,Nat.add_comm]
    exact s
  rw [← order.count]
  refine ⟨σ,order,fun i => (X i).map t.toSimpleGraph_hom,?_⟩
  change (p+2)*rank t + 2*(∑ i, ((X i).map t.toSimpleGraph_hom).length) ≤ 4*edges t
  simp only [Walk.length_map,sum]
  omega

theorem Measured.multi (D : C.Measured p t k) (hw : Weights w) :
    (p+2)*rank t + C.minTour w t ≤ 4*edges t := by
  have h (i) : C.offDist w (D.order i) (D.order (nxt i)) ≤ 2*(D.outside i).length :=
    (shortest_le w (D.outside i)).trans (route_bounds hw _).2
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum] at s
  exact (Nat.add_le_add_left ((D.lists.tour_le w).trans s) _).trans D.cost

theorem Measured.two (E : C.Measured p t 2) :
    ∃ i ∈ C.attachments t, ∃ j ∈ C.attachments t, i ≠ j ∧
    ∃ P : C.off.Walk (C.v i) (C.v j), P.IsPath ∧
      (p+2)*rank t + 4*P.length ≤ 4*edges t := by
  let i := E.order 0
  let j := E.order 1
  have ne : i ≠ j := E.lists.1.ne (by decide)
  let A : C.off.Walk (C.v i) (C.v j) := E.outside 0
  let B : C.off.Walk (C.v j) (C.v i) := E.outside 1
  have cost := E.cost
  rw [Fin.sum_univ_two] at cost
  change (p+2)*rank t + 2*(A.length+B.length) ≤ 4*edges t at cost
  refine ⟨i,E.lists.mem 0,j,E.lists.mem 1,ne,?_⟩
  rcases le_total A.length B.length with h|h
  · exact ⟨A.bypass,A.bypass_isPath,by have := A.length_bypass_le_length; omega⟩
  · have := B.reverse.length_bypass_le_length
    rw [Walk.length_reverse] at this
    exact ⟨B.reverse.bypass,B.reverse.bypass_isPath,by omega⟩
end
end Hobbs.Ring
end FileUBudget

-- Hobbs.R2.UCosts
section FileUCosts
/-! Joint interface for the face count and direct closed-walk bound. -/
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

def CostSystems (C : Ring G n) (p : ℕ) : Prop :=
  ∀ t : C.off.ConnectedComponent, 0 < C.deficit p t →
    Nonempty (C.Measured p t (C.attachments t).card)

namespace RimRules
variable [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
include H

theorem costs_of_disks (supply : C.BridgeSystems p) : C.CostSystems p := by
  intro t pos
  obtain ⟨D⟩ := H.disk supply pos
  exact D.measured H.hw H.hg (dvd_trans (by decide : 2 ∣ 4) H.four)

theorem more_cost (supply : C.CostSystems p) (pos : 0 < C.deficit p t)
    (ne : (C.attachments t).card ≠ 2) :
    ((C.attachments t).card = 3 ∨ (C.attachments t).card = 4) ∧
    C.minTour w t < (p+2)*((C.attachments t).card - 1) ∧
    C.deficit p t ≤ C.multiFee w p t := by
  obtain ⟨D⟩ := supply t pos
  have count := H.width (active_of_deficit pos)
  have b := D.multi H.hw
  unfold deficit extra multiFee at *
  rw [Nat.mul_add] at pos ⊢
  omega

omit H [Fintype V] [DecidableRel G.Adj] in
theorem passage_cost (w : V → V → ℕ) (supply : C.CostSystems p) (pos : 0 < C.deficit p t)
    (two : (C.attachments t).card = 2) :
    ∃ P : Passage C, P.owner = t ∧ P.Eligible w p ∧
      C.deficit p t + 4*P.walk.length ≤ p+2 := by
  have existsD := supply t pos
  rw [two] at existsD
  obtain ⟨D⟩ := existsD
  obtain ⟨a,ha,b,hb,ne,P,hp,bill⟩ := D.two
  let U : Passage C := ⟨a,b,ne,P,hp⟩
  obtain ⟨Q,ord,ends,len⟩ := U.orient w
  have owner : Q.owner = t := by
    unfold Passage.owner
    rcases ends with h | h
    · rw [h.1]
      exact mem_attachments.mp ha
    rw [h.1]
    exact mem_attachments.mp hb
  have bound : C.deficit p t + 4*Q.walk.length ≤ p+2 := by
    rw [len]
    change C.deficit p t + 4*P.length ≤ _
    unfold deficit extra at pos ⊢
    rw [two,Nat.mul_add] at pos ⊢
    simp only [show (2:ℕ)-1=1 from rfl,Nat.mul_one] at pos ⊢
    omega
  exact ⟨Q,owner,⟨by rw [owner,two],ord,by omega⟩,bound⟩

end RimRules
end
end Hobbs.Ring
end FileUCosts

-- Hobbs.R2.DLedger
section FileDLedger
/-! The actual bridges that still incur a positive charge. All sums are
over finite sets, with no ordering or numerical certification assumed. -/
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {P : Passage C}

def Multi (C : Ring G n) (w : V → V → ℕ) (p : ℕ)
    (B : Finset C.off.ConnectedComponent) : Prop :=
  ∀ t ∈ B, ((C.attachments t).card = 3 ∨ (C.attachments t).card = 4) ∧
    C.minTour w t < (p+2)*((C.attachments t).card-1)

/-- The port data used by the circular-order argument. Only single
routes appear at two-port representatives. -/
structure Display (C : Ring G n) (w : V → V → ℕ) (p : ℕ)
    (M R : Finset (Passage C)) (B : Finset C.off.ConnectedComponent) : Prop where
  eligible : ∀ P ∈ M ∪ R, P.Eligible w p
  kindM : ∀ P ∈ M, 3*(P.wt w + C.arc w P.b P.a) < 4*p
  kindR : ∀ P ∈ R, 2*p < P.wt w + C.arc w P.b P.a
  disjoint : Disjoint M R
  unique : Set.InjOn Passage.owner (↑(M ∪ R) : Set (Passage C))
  separate : ∀ P ∈ M ∪ R, P.owner ∉ B
  multi : C.Multi w p B
  maximal : ∀ P ∈ R, ∀ Q ∈ R, P ≠ Q → ¬ Q.Within P.a P.b

/-- Remaining numerical estimate for a long rim. -/
def DisplayBound (C : Ring G n) (w : V → V → ℕ) (p : ℕ) : Prop :=
  ∀ (M R : Finset (Passage C)) (B : Finset C.off.ConnectedComponent),
    C.Display w p M R B →
      (p+2) + (∑ P ∈ M, P.mFee w p) + (∑ P ∈ R, P.rFee w) +
        (∑ t ∈ B, C.multiFee w p t) ≤ 4*n

namespace RimRules
variable [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
include H

theorem gap_charge (P : Passage C) : P.wt w ≤ 2*gap P.a P.b := by
  have a := (H.long.off_bounds H.sub H.hw H.hg P.ne P.walk P.simple le_rfl).2.1
  have b := (C.path P.a P.b).cost_le H.hw
  rw [path_cost] at b
  exact (a.trans (min_le_left ..)).trans b

theorem gap_sum (S : Finset (Passage C)) :
    (∑ P ∈ S, P.rFee w) + (∑ P ∈ S, P.wt w) = 2*(∑ P ∈ S, gap P.a P.b) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun P _ => Nat.sub_add_cancel (H.gap_charge P))

theorem base_charge : p+2 ≤ 2*n := by
  have := H.hg C
  have := (C.mass_bounds w H.hw).2
  have := H.four
  omega

theorem chain_charges (T : Finset (Passage C))
    (r : ∀ P ∈ T, P.IsR w p)
    (dist : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → P.Distinct Q)
    (all : ∀ P ∈ T, C.deficit p P.owner + 4*P.walk.length ≤ p+2) :
    ∃ R ⊆ T, (∀ P ∈ R, ∀ Q ∈ R, P ≠ Q → ¬Q.Within P.a P.b) ∧
      (∑ P ∈ T, C.deficit p P.owner) ≤ (∑ P ∈ R, P.rFee w) ∧
      (3*C.mass w < 4*p → (∑ P ∈ R, P.rFee w) ≤ 2*n) := by
  obtain ⟨R,rt,_,maximal,charge⟩ :=
    Passage.representatives H.sub H.hw H.hg H.long H.cap H.four H.first (f:=id) r dist
  simp only [id] at charge maximal
  have sum := Finset.sum_le_sum all
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,Nat.mul_comm T.card] at sum
  have eq := H.gap_sum R
  refine ⟨R,rt,fun P a Q b ne => maximal Q b P a ne.symm,by omega,?_⟩
  intro sm
  have pack := Passage.short_pack H.sub H.hw H.hg H.long (S:=R) (f:=id) sm
    (fun _ h => r _ (rt h)) (fun _ a _ b => dist _ (rt a) _ (rt b)) maximal
  simp only [id] at pack
  omega

variable [Fintype C.off.ConnectedComponent]

theorem select (supply : C.CostSystems p) :
    ∃ (S : Finset (Passage C)) (B : Finset C.off.ConnectedComponent),
      (∀ P ∈ S, P.Eligible w p) ∧
      (∀ P ∈ S, C.deficit p P.owner + 4*P.walk.length ≤ p+2) ∧
      Set.InjOn Passage.owner (↑S : Set (Passage C)) ∧
      (∀ P ∈ S, P.owner ∉ B) ∧ C.Multi w p B ∧
      (3*C.mass w < 4*p → B = ∅) ∧
      (∑ t : C.off.ConnectedComponent, C.deficit p t) ≤
        (∑ P ∈ S, C.deficit p P.owner) + (∑ t ∈ B, C.multiFee w p t) := by
  let U := Finset.univ.filter (fun t => 0 < C.deficit p t)
  let A := U.filter (fun t => (C.attachments t).card = 2)
  let B := U \ A
  have pos {t} (h : t ∈ U) := (Finset.mem_filter.mp h).2
  have data (t) (ht : t ∈ B) :
      ((C.attachments t).card = 3 ∨ (C.attachments t).card = 4) ∧
      C.minTour w t < (p+2)*((C.attachments t).card - 1) ∧
      C.deficit p t ≤ C.multiFee w p t := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp ht
    exact H.more_cost supply (pos a) (fun e => b (Finset.mem_filter.mpr ⟨a,e⟩))
  have each (x : A) := passage_cost w supply (pos (Finset.mem_filter.mp x.property).1)
    (Finset.mem_filter.mp x.property).2
  choose f own ok paid using each
  let S := A.attach.image f
  have witness {P} (h : P ∈ S) : ∃ x, f x = P := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp h
    exact ⟨x,e⟩
  have inj : Set.InjOn Passage.owner (↑S : Set (Passage C)) := by
    intro P hp Q hq e
    obtain ⟨x,rfl⟩ := witness hp
    obtain ⟨y,rfl⟩ := witness hq
    rw [own,own] at e
    exact congrArg f (Subtype.ext e)
  have image : S.image Passage.owner = A := by
    ext t
    constructor
    · intro h
      obtain ⟨P,u,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨x,rfl⟩ := witness u
      rw [own]
      exact x.property
    · intro h
      let x : A := ⟨t,h⟩
      exact Finset.mem_image.mpr ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩,own x⟩
  refine ⟨S,B,?_,?_,inj,?_,fun t ht => ⟨(data t ht).1,(data t ht).2.1⟩,?_,?_⟩
  · intro P h
    obtain ⟨x,rfl⟩ := witness h
    exact ok x
  · intro P h
    obtain ⟨x,rfl⟩ := witness h
    rw [own]
    exact paid x
  · intro P h bad
    have m : P.owner ∈ A := by rw [← image]; exact Finset.mem_image.mpr ⟨P,h,rfl⟩
    exact (Finset.mem_sdiff.mp bad).2 m
  · intro sm
    apply Finset.eq_empty_of_forall_notMem
    intro t h
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    exact b (Finset.mem_filter.mpr ⟨a,(H.width (active_of_deficit (pos a))).2.2 sm⟩)
  have total : (∑ t ∈ U, C.deficit p t) = (∑ t, C.deficit p t) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro t _ absent
    exact Nat.eq_zero_of_not_pos (fun h => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have split := Finset.sum_sdiff (f := C.deficit p) (show A ⊆ U from Finset.filter_subset ..)
  have exp : (∑ t ∈ A, C.deficit p t) = ∑ P ∈ S, C.deficit p P.owner := by
    rw [← image,Finset.sum_image inj]
  rw [total,exp] at split
  have le := Finset.sum_le_sum (s := B) (fun t h => (data t h).2.2)
  unfold B at le ⊢
  omega

end RimRules
end
end Hobbs.Ring
end FileDLedger

-- Hobbs.R2.DCharge
section FileDCharge
/-! Section H. Complete graph accounting from the sparse bridge systems
and the remaining inequality about displays on a long rim. The short
rim case is obtained directly by packing disjoint maximal arcs. -/
open SimpleGraph
namespace Hobbs.Ring.RimRules
open scoped Classical
open Parts
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {w : V → V → ℕ} {n p : ℕ} {C : Ring G n}
variable (H : C.RimRules w p)
include H

theorem sum_deficits [Fintype C.off.ConnectedComponent]
    (supply : C.CostSystems p) (bound : 2*p < C.mass w → C.DisplayBound w p) :
    (p+2) + (∑ t : C.off.ConnectedComponent, C.deficit p t) ≤ 4*n := by
  obtain ⟨S,B,ok,all,own,apart,multi,small,total⟩ := H.select supply
  let T := S.filter (fun P => P.IsR w p)
  let M := S \ T
  have ts : T ⊆ S := Finset.filter_subset ..
  have ms : M ⊆ S := Finset.sdiff_subset
  have get {P} (h : P ∈ T) : P.IsR w p := (Finset.mem_filter.mp h).2
  have nget {P} (h : P ∈ M) : ¬P.IsR w p := by
    obtain ⟨u,v⟩ := Finset.mem_sdiff.mp h
    exact fun e => v (Finset.mem_filter.mpr ⟨u,e⟩)
  have distinct (P) (a : P ∈ T) (Q) (b : Q ∈ T) (ne : P ≠ Q) : P.Distinct Q :=
    Passage.distinct_of_owner (fun e => ne (own (ts a) (ts b) e))
  obtain ⟨R,rt,maximal,charge,low⟩ := H.chain_charges T
    (fun _ h => get h) distinct (fun _ h => all _ (ts h))
  have split : (∑ P ∈ M, C.deficit p P.owner) + (∑ P ∈ T, C.deficit p P.owner) =
      ∑ P ∈ S, C.deficit p P.owner :=
    Finset.sum_sdiff ts
  have m_charge : (∑ P ∈ M, C.deficit p P.owner) ≤ ∑ P ∈ M, P.mFee w p := by
    apply Finset.sum_le_sum
    intro P h
    have := all P (ms h)
    have := (route_bounds H.hw P.walk).2
    unfold Passage.mFee Passage.wt
    omega
  by_cases sm : 3*C.mass w < 4*p
  · have none : M = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro P h
      obtain ⟨_,ord,cost⟩ := ok P (ms h)
      exact nget h ⟨ord,cost,.inl sm⟩
    have := low sm
    have := H.base_charge
    rw [none,Finset.sum_empty] at split
    rw [small sm,Finset.sum_empty] at total
    omega
  have large : 2*p < C.mass w := lt_of_not_ge (fun h => sm (H.first C h))
  have subset : M ∪ R ⊆ S := Finset.union_subset ms (rt.trans ts)
  have showM (P) (h : P ∈ M) :
      3*(P.wt w + C.arc w P.b P.a) < 4*p := by
    obtain ⟨_,ord,cost⟩ := ok P (ms h)
    have info := P.classify H.sub H.hw H.hg H.cap H.four H.first ord cost
    exact info.2.2.2.2.resolve_right (nget h)
  have data : C.Display w p M R B := {
    eligible := fun _ h => ok _ (subset h)
    kindM := showM
    kindR := fun _ h => (get (rt h)).2.2.resolve_left sm
    disjoint := Finset.disjoint_left.mpr (fun _ h u => (Finset.mem_sdiff.mp h).2 (rt u))
    unique := fun _ a _ b => own (subset a) (subset b)
    separate := fun _ h => apart _ (subset h)
    multi := multi
    maximal := maximal }
  have := bound large M R B data
  omega

theorem rank_bound_cost (supply : C.CostSystems p) (bound : 2*p < C.mass w → C.DisplayBound w p) :
    (p+2)*(size G + 1 - Fintype.card V) ≤ 4*size G := by
  let _ := Fintype.ofFinite C.off.ConnectedComponent
  have costs := H.sum_deficits supply bound
  have each (t : C.off.ConnectedComponent) :
      (p+2)*C.extra t ≤ 4*edges t + C.deficit p t := by
    unfold deficit
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  have rankeq : 1 + (∑ t : C.off.ConnectedComponent, C.extra t) =
      size G + 1 - Fintype.card V := C.bridge_rank H.con
  have := C.bridge_edges
  rw [← rankeq,Nat.mul_add,Nat.mul_one]
  omega

theorem rank_bound (supply : C.BridgeSystems p) (bound : 2*p < C.mass w → C.DisplayBound w p) :
    (p+2)*(size G + 1 - Fintype.card V) ≤ 4*size G :=
  H.rank_bound_cost (H.costs_of_disks supply) bound

end Hobbs.Ring.RimRules
end FileDCharge

-- Hobbs.R2.DLocal
section FileDLocal
/-! Handoff to the local high-layer inequality. The open premises concern
only higher-rank positive bridge charges and the long-rim display test. -/

open SimpleGraph
namespace Hobbs.Local
universe u

theorem Piece.rim {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℕ} {p n : ℕ} (H : Piece G w p) (four : 4 ∣ p)
    {C : Ring G n} (long : C.Longest w) : C.RimRules w p := by
  refine ⟨H.sub,H.weighted,H.connected,H.covered,H.high,?_,?_,long,four⟩
  · intro m Y hi
    have := H.spectrum Y
    omega
  · have := H.spectrum C
    omega

def LargeDisks : Prop :=
  ∀ {X : Type u} [Fintype X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (w : X → X → ℕ) (k : ℕ), 5 ≤ k → Piece F w (2^k) →
    ∀ {n} (C : Ring F n), C.Longest w → C.BridgeSystems (2^k)

def LargeDisplays : Prop :=
  ∀ {X : Type u} [Fintype X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (w : X → X → ℕ) (k : ℕ), 5 ≤ k → Piece F w (2^k) →
    ∀ {n} (C : Ring F n), C.Longest w → 2*(2^k) < C.mass w → C.DisplayBound w (2^k)

theorem large_of_displays (disk : LargeDisks.{u}) (showing : LargeDisplays.{u}) :
    Large.{u} := by
  intro X _ G _ w k hk H
  obtain ⟨_,_,e⟩ := H.exists_edge
  obtain ⟨_,Y,_,_,_⟩ := H.covered e
  obtain ⟨_,C,long⟩ := Ring.exists_longest H.weighted Y
  have four : 4 ∣ (2:ℕ)^k := by
    exact pow_dvd_pow 2 (show 2 ≤ k by omega)
  have R := H.rim four long
  rw [excess,Nat.card_eq_fintype_card]
  exact R.rank_bound (disk G w k hk H C long) (showing G w k hk H C long)

theorem of_middle_displays (mid : Middle.{u}) (disk : LargeDisks.{u})
    (showing : LargeDisplays.{u}) : Statement.{u} :=
  of_local mid (large_of_displays disk showing)

#print axioms Hobbs.Local.of_middle_displays
end Hobbs.Local
end FileDLocal

-- Hobbs.R2.DSpare
section FileDSpare
/-! Combinatorial construction of the exterior boundary. Remaining edge
multiplicities after subtracting closed walks from a doubled graph have
even incidence at every vertex. A longest feasible walk through the first
port therefore closes and reaches every other port in its component. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c x : V} {m : ℕ}

def used (B : Fin m → Loop G) (e : Sym2 V) := ∑ i, mult (B i) e

def spare (B : Fin m → Loop G) := G.deleteEdges {e | 2 ≤ used B e}

def Fits (B : Fin m → Loop G) (P : G.Walk a b) : Prop :=
  ∀ e, used B e + P.edges.count e ≤ 2

def LongTrace (B : Fin m → Loop G) (x : V) (P : G.Walk a b) : Prop :=
  x ∈ P.support ∧ Fits B P ∧
  ∀ ⦃u v⦄ (Q : G.Walk u v), x ∈ Q.support → Fits B Q → Q.length ≤ P.length

variable {B : Fin m → Loop G} {P : G.Walk a b}

theorem LongTrace.full (h : LongTrace B x P) (e : G.Adj b c) :
    used B s(b,c) + P.edges.count s(b,c) = 2 := by
  have up := h.2.1 s(b,c)
  by_contra bad
  have valid : Fits B (P.concat e) := by
    intro d
    rw [Walk.concat_eq_append,Walk.edges_append,List.count_append]
    by_cases t : s(b,c) = d
    · subst d
      simp
      omega
    · simpa [t] using h.2.1 d
  have gt := h.2.2 (P.concat e) (by rw [Walk.support_concat]; exact List.mem_append_left _ h.1)
    valid
  rw [Walk.length_concat] at gt
  omega

variable [Fintype V]

def incident (G : SimpleGraph V) (x : V) := G.edgeFinset.filter (fun e => x ∈ e)

private theorem incidence (P : G.Walk a b) (x : V) :
    (∑ e ∈ incident G x, P.edges.count e)%2 =
      ((if x = a then 1 else 0) + (if x = b then 1 else 0))%2 := by
  induction P with
  | @nil y => by_cases h : x = y <;> simp [h]
  | @cons a b c e Q ih =>
    have mem : s(a,b) ∈ incident G x ↔ x = a ∨ x = b := by
      rw [incident,Finset.mem_filter,mem_edgeFinset,G.mem_edgeSet,Sym2.mem_iff,and_iff_right e]
    simp only [Walk.edges_cons,List.count_cons,beq_iff_eq,Finset.sum_add_distrib,
      Finset.sum_ite_eq,mem]
    have := e.ne
    split_ifs at * <;> first | omega | grind

theorem closed_incidence (B : Fin m → Loop G) (x : V) :
    (∑ e ∈ incident G x, used B e)%2 = 0 := by
  unfold used
  rw [Finset.sum_comm,Finset.sum_nat_mod,Finset.sum_eq_zero]
  · rfl
  intro i _
  unfold mult
  rw [incidence]
  split <;> decide

theorem LongTrace.closed (h : LongTrace B x P) : a = b := by
  by_contra ne
  have all (e) (mem : e ∈ incident G b) : used B e + P.edges.count e = 2 := by
    obtain ⟨g,l⟩ := Finset.mem_filter.mp mem
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp l
    exact h.full (mem_edgeFinset.mp g)
  have eq := Finset.sum_congr (s₁ := incident G b) rfl all
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at eq
  have := closed_incidence B b
  have inc := incidence P b
  rw [if_neg (Ne.symm ne),if_pos rfl] at inc
  omega

theorem longest_trace (B : Fin m → Loop G) (sparse : ∀ e, used B e ≤ 2) (x : V) :
    ∃ a, ∃ P : G.Walk a a, LongTrace B x P := by
  let test := fun n => ∃ a b, ∃ P : G.Walk a b, x ∈ P.support ∧ Fits B P ∧ P.length = n
  have nil : test 0 := ⟨x,x,.nil,by simp,fun e => by simpa using sparse e,rfl⟩
  obtain ⟨a,b,P,mem,fit,len⟩ := Nat.findGreatest_spec (P:=test) (Nat.zero_le (2*size G)) nil
  have done : LongTrace B x P := by
    refine ⟨mem,fit,?_⟩
    intro u v Q present ok
    rw [len]
    have bound : Q.length ≤ 2*size G := by
      rw [← length_sum Q,size_eq,Nat.mul_comm,← smul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum (fun e _ => by have := ok e; omega)
    exact Nat.le_findGreatest bound ⟨u,v,Q,present,ok,rfl⟩
  have := done.closed
  subst b
  exact ⟨a,P,done⟩

omit [Fintype V] in
theorem LongTrace.next {P : G.Walk a a} (h : LongTrace B x P) (u : b ∈ P.support)
    (e : (spare B).Adj b c) : c ∈ P.support := by
  obtain ⟨A,Q,eq⟩ := P.mem_support_iff_exists_append.mp u
  have same (d : Sym2 V) : (Q.append A).edges.count d = P.edges.count d := by
    rw [eq,Walk.edges_append,Walk.edges_append,List.count_append,List.count_append,Nat.add_comm]
  have len : (Q.append A).length = P.length := by
    rw [eq,Walk.length_append,Walk.length_append,Nat.add_comm]
  have max : LongTrace B x (Q.append A) := by
    refine ⟨?_,fun d => by rw [same]; exact h.2.1 d,?_⟩
    · have m := h.1
      rw [eq,Walk.mem_support_append_iff] at m
      rw [Walk.mem_support_append_iff]
      exact m.symm
    · intro _ _ R r f
      rw [len]
      exact h.2.2 R r f
  obtain ⟨adj,open'⟩ := deleteEdges_adj.mp e
  have full := max.full adj
  rw [same] at full
  change ¬2 ≤ used B s(b,c) at open'
  exact P.snd_mem_support_of_mem_edges (List.count_pos_iff.mp (by omega : 0 < P.edges.count s(b,c)))

omit [Fintype V] in
theorem LongTrace.spans {P : G.Walk a a} (h : LongTrace B x P)
    (reach : (spare B).Reachable x b) : b ∈ P.support := by
  have walk {y z} (W : (spare B).Walk y z) : y ∈ P.support → z ∈ P.support := by
    induction W with
    | nil => exact id
    | cons e _ ih => exact fun m => ih (h.next m e)
  obtain ⟨W⟩ := reach
  exact walk W h.1

theorem surface_of_spare (B : Fin m → Loop G) (gen : Generates B)
    (sparse : ∀ e, used B e ≤ 2) (x : V) :
    ∃ D : Surface G, ∀ v, (spare B).Reachable x v → D.visits v := by
  obtain ⟨a,P,h⟩ := longest_trace B sparse x
  exact ⟨⟨m,B,⟨a,P⟩,gen,h.2.1⟩,fun _ r => h.spans r⟩

end
end Hobbs.Boundary
end FileDSpare

-- Hobbs.R2.DCactus
section FileDCactus
/-! A bridge with any number of cycles can be filled directly when
distinct cycles have disjoint edge sets. Enumerate the unoriented edge
sets, choose one traversal per set, and apply the spare-edge construction. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : V}

def Cactus (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄ (P : G.Walk a a) (Q : G.Walk b b), P.IsCycle → Q.IsCycle →
    ∀ e ∈ P.edges, e ∈ Q.edges → ∀ d, d ∈ P.edges ↔ d ∈ Q.edges

def cycleSets (G : SimpleGraph V) :=
  {A : Finset (Sym2 V) // ∃ x, ∃ P : G.Walk x x, P.IsCycle ∧ P.edges.toFinset = A}

theorem cyclic_once {P : G.Walk a a} (h : P.IsCycle) (e : Sym2 V) :
    P.edges.count e % 2 = 1 ↔ e ∈ P.edges := by
  have := List.nodup_iff_count_le_one.mp h.edges_nodup e
  rw [← List.count_pos_iff]
  omega

theorem cactus_total {m : ℕ} (B : Fin m → Loop G)
    (simple : ∀ i, (B i).walk.IsCycle)
    (inj : Function.Injective (fun i => (B i).walk.edges.toFinset))
    (h : Cactus G) (e : Sym2 V) : used B e ≤ 1 := by
  by_cases some : ∃ i, e ∈ (B i).walk.edges
  · obtain ⟨i,hi⟩ := some
    have no (j) (_ : j ∈ Finset.univ) (ne : j ≠ i) : mult (B j) e = 0 := by
      apply List.count_eq_zero.mpr
      intro f
      apply ne
      apply inj
      change (B j).walk.edges.toFinset = (B i).walk.edges.toFinset
      ext d
      rw [List.mem_toFinset,List.mem_toFinset]
      exact h _ _ (simple j) (simple i) e f hi d
    rw [used, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) no]
    exact List.nodup_iff_count_le_one.mp (simple i).edges_nodup e
  · have zero (i) (_ : i ∈ Finset.univ) : mult (B i) e = 0 :=
      List.count_eq_zero.mpr (fun h => some ⟨i,h⟩)
    rw [used,Finset.sum_eq_zero zero]
    decide

theorem cactus_loops [Fintype V] (h : Cactus G) :
    ∃ m, ∃ B : Fin m → Loop G, Generates B ∧ (∀ e, used B e ≤ 1) := by
  have : Finite (cycleSets G) := by unfold cycleSets; infer_instance
  let _ := Fintype.ofFinite (cycleSets G)
  let m := Fintype.card (cycleSets G)
  let enum : Fin m ≃ cycleSets G := (Fintype.equivFin (cycleSets G)).symm
  choose v P hp edges using fun i => (enum i).property
  let B : Fin m → Loop G := fun i => ⟨v i,P i⟩
  refine ⟨m,B,?_,cactus_total B hp ?_ h⟩
  · intro x Q hq
    let u : cycleSets G := ⟨Q.edges.toFinset,x,Q,hq,rfl⟩
    obtain ⟨i,eq⟩ := enum.surjective u
    refine ⟨{i},?_⟩
    intro e
    rw [Finset.sum_singleton]
    change (P i).edges.count e % 2 = 1 ↔ e ∈ Q.edges
    rw [cyclic_once (hp i),← List.mem_toFinset,edges,eq]
    exact List.mem_toFinset
  · intro i j e
    apply enum.injective
    apply Subtype.ext
    rw [← edges,← edges]
    exact e

theorem cactus_surface [Fintype V] (con : G.Connected) (h : Cactus G) :
    ∃ D : Surface G, ∀ x, D.visits x := by
  obtain ⟨m,B,gen,cap⟩ := cactus_loops h
  obtain ⟨x⟩ := con.nonempty
  have le : G ≤ spare B := by
    intro a b e
    exact deleteEdges_adj.mpr ⟨e,show ¬2 ≤ used B s(a,b) by have := cap s(a,b); omega⟩
  obtain ⟨D,cover⟩ := surface_of_spare B gen (fun e => (cap e).trans (by decide)) x
  exact ⟨D,fun y => cover y ((con.preconnected x y).mono le)⟩

end
end Hobbs.Boundary
end FileDCactus

-- Hobbs.R2.DResidual
section FileDResidual
/-! Remaining bridge problem in edge-occurrence form. No walks on the
exterior have to be supplied. The spare component is constructed from
the simple graph by deleting edges used twice by the generators. -/

open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts Boundary
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

def Interior (C : Ring G n) (t : C.off.ConnectedComponent) : Prop :=
  ∃ m, ∃ B : Fin m → Loop t.toSimpleGraph, Generates B ∧
    (∀ e, Boundary.used B e ≤ 2) ∧
    ∀ i j, (spare B).Reachable (atPort t i) (atPort t j)

theorem disk_of_interior [Fintype V] (con : G.Connected) (h : C.Interior t) :
    Nonempty (C.BridgeDisk t (C.attachments t).card) := by
  obtain ⟨m,B,gen,cap,connected⟩ := h
  obtain ⟨i,hi⟩ := attachments_nonempty con t
  let a : C.attachments t := ⟨i,hi⟩
  obtain ⟨D,hD⟩ := surface_of_spare B gen cap (atPort t a)
  exact disk_of_surface (attachments_nonempty con t) D (fun j => hD _ (connected a j)) rfl

theorem disk_of_cactus [Fintype V] (con : G.Connected) (h : Cactus t.toSimpleGraph) :
    Nonempty (C.BridgeDisk t (C.attachments t).card) := by
  obtain ⟨D,hD⟩ := cactus_surface t.connected_toSimpleGraph h
  exact disk_of_surface (attachments_nonempty con t) D (fun j => hD _) rfl

/-- Only the non-cactus, positive-deficit, higher-rank case can still
require an interior system. -/
theorem RimRules.systems [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
    (hard : ∀ t : C.off.ConnectedComponent, active t → 0 < C.deficit p t →
      2 ≤ rank t → 2 ≤ (C.attachments t).card → (C.attachments t).card ≤ 4 →
      ¬ Cactus t.toSimpleGraph → C.Interior t) : C.BridgeSystems p := by
  intro t act pos r
  by_cases tree : Cactus t.toSimpleGraph
  · exact disk_of_cactus H.con tree
  obtain ⟨a,b,_⟩ := H.width act
  exact disk_of_interior H.con (hard t act pos r a b tree)

end Hobbs.Ring
end FileDResidual

-- Hobbs.R2.DXor
section FileDXor
/-! Cut parity for walks, with extraction of ordinary paths and cycles
from a family of edges of odd multiplicity. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G H : SimpleGraph V} {a b c : V}
  {m n : Sym2 V → ℕ}

def crosses (S : V → Prop) (e : Sym2 V) :=
  ∃ x y, S x ∧ ¬ S y ∧ e = s(x,y)

theorem crosses_iff (S : V → Prop) :
    crosses S s(a,b) ↔ (S a ∧ ¬ S b) ∨ (S b ∧ ¬ S a) := by
  simp only [crosses,Sym2.eq_iff]
  constructor
  · rintro ⟨x,y,p,q,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨p,q⟩
    · exact Or.inr ⟨p,q⟩
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨a,b,p,q,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,a,p,q,Or.inr ⟨rfl,rfl⟩⟩

variable [Fintype V]

def crossing (G : SimpleGraph V) (S : V → Prop) := G.edgeFinset.filter (crosses S)

structure Code (G : SimpleGraph V) (a b : V) (m : Sym2 V → ℕ) : Prop where
  zero : ∀ e ∉ G.edgeSet, m e = 0
  cut : ∀ S : V → Prop, (∑ e ∈ crossing G S, m e)%2 = if crosses S s(a,b) then 1 else 0

theorem Code.ofWalk (P : G.Walk a b) : Code G a b (fun e => P.edges.count e) := by
  constructor
  · exact fun e no => List.count_eq_zero.mpr (fun mem => no (P.edges_subset_edgeSet mem))
  · intro S
    induction P with
    | @nil x => simp [crosses_iff]
    | @cons a b c h Q ih =>
      have mem : s(a,b) ∈ crossing G S ↔ crosses S s(a,b) := by
        rw [crossing,Finset.mem_filter,mem_edgeFinset,G.mem_edgeSet,and_iff_right h]
      simp only [Walk.edges_cons,List.count_cons,beq_iff_eq,Finset.sum_add_distrib,
        Finset.sum_ite_eq,mem]
      by_cases ha : S a <;> by_cases hb : S b <;> by_cases hc : S c <;>
        simp [crosses_iff,ha,hb,hc] at ih ⊢ <;> omega

theorem Code.add_closed (h : Code G a b m) (k : Code G c c n) :
    Code G a b (fun e => m e + n e) := by
  constructor
  · exact fun e no => by simp [h.zero e no,k.zero e no]
  · intro S
    rw [Finset.sum_add_distrib,Nat.add_mod,h.cut,k.cut]
    by_cases cut : crosses S s(a,b) <;> simp [cut,show ¬crosses S s(c,c) by simp [crosses_iff]]

theorem Code.close (h : Code G a b m) (k : Code G a b n) :
    Code G a a (fun e => m e + n e) := by
  constructor
  · exact fun e no => by simp [h.zero e no,k.zero e no]
  · intro S
    rw [Finset.sum_add_distrib,Nat.add_mod,h.cut,k.cut]
    by_cases cut : crosses S s(a,b) <;> simp [cut,show ¬crosses S s(a,a) by simp [crosses_iff]]

theorem Code.reach (h : Code G a b m)
    (le : ∀ e ∈ G.edgeSet, m e%2 = 1 → e ∈ H.edgeSet) : H.Reachable a b := by
  by_contra no
  let S := H.Reachable a
  have cross : crosses S s(a,b) := crosses_iff _ |>.mpr (.inl ⟨Reachable.refl _,no⟩)
  have eq := h.cut S
  rw [if_pos cross,Finset.sum_nat_mod,Finset.sum_eq_zero] at eq
  · contradiction
  intro e mem
  obtain ⟨hg,x,y,hx,hy,rfl⟩ := Finset.mem_filter.mp mem
  by_contra bad
  have edge : H.Adj x y := le _ (mem_edgeFinset.mp hg) (by omega)
  exact hy (hx.trans edge.reachable)

def oddGraph (G : SimpleGraph V) (m : Sym2 V → ℕ) := G.deleteEdges {e | m e%2 = 0}

omit [Fintype V] in
theorem odd_edge {e : Sym2 V} : e ∈ (oddGraph G m).edgeSet ↔ e ∈ G.edgeSet ∧ m e%2 = 1 := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    rw [mem_edgeSet,mem_edgeSet,oddGraph,deleteEdges_adj,Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    omega

theorem Code.path (h : Code G a b m) :
    ∃ P : G.Walk a b, P.IsPath ∧ ∀ e ∈ P.edges, m e%2 = 1 := by
  have reach : (oddGraph G m).Reachable a b :=
    h.reach (fun _ hg hm => odd_edge.mpr ⟨hg,hm⟩)
  obtain ⟨P,hp⟩ := reach.exists_isPath
  have good (e) (mem : e ∈ P.edges) := odd_edge.mp (P.edges_subset_edgeSet mem)
  have le := fun e he => (good e he).1
  refine ⟨P.transfer G le,hp.transfer le,?_⟩
  rw [Walk.edges_transfer]
  exact fun e he => (good e he).2

theorem Code.cycle (h : Code G a a m) {e : Sym2 V} (ho : m e%2 = 1) :
    ∃ x, ∃ P : G.Walk x x, P.IsCycle ∧ e ∈ P.edges ∧ ∀ f ∈ P.edges, m f%2 = 1 := by
  have hg : e ∈ G.edgeSet := by
    by_contra no
    rw [h.zero e no] at ho
    contradiction
  induction e using Sym2.inductionOn with
  | hf x y =>
    have edge : G.Adj x y := hg
    have use : (oddGraph G m).Adj x y := odd_edge.mpr ⟨hg,ho⟩
    have reach : ((oddGraph G m).deleteEdges {s(x,y)}).Reachable x y := by
      apply ((Code.ofWalk edge.toWalk).add_closed h).reach
      intro d hd odd
      by_cases eq : d = s(x,y)
      · subst d
        simp at odd
        omega
      · have co : m d%2 = 1 := by simpa [Ne.symm eq] using odd
        have hh := odd_edge.mpr ⟨hd,co⟩
        rw [edgeSet_deleteEdges]
        exact ⟨hh,eq⟩
    obtain ⟨u,P,hp,mem⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨use,reach⟩
    have good (f) (hf : f ∈ P.edges) := odd_edge.mp (P.edges_subset_edgeSet hf)
    have le := fun f hf => (good f hf).1
    refine ⟨u,P.transfer G le,hp.transfer le,?_⟩
    rw [Walk.edges_transfer]
    exact ⟨mem,fun f hf => (good f hf).2⟩

theorem Code.even_of_forest (h : Code G a a m) (forest : H.IsAcyclic)
    (zero : ∀ e ∈ G.edgeSet, e ∉ H.edgeSet → m e%2 = 0) (e) : m e%2 = 0 := by
  by_contra no
  obtain ⟨x,P,hp,_,odd⟩ := h.cycle (e := e) (by omega)
  have le (f) (hf : f ∈ P.edges) : f ∈ H.edgeSet := by
    by_contra bad
    have := zero f (P.edges_subset_edgeSet hf) bad
    have := odd f hf
    omega
  exact forest (P.transfer H le) (hp.transfer le)

end
end Hobbs.Boundary
end FileDXor

-- Hobbs.R2.DTwo
section FileDTwo
/-! Classification of the circuits of a connected graph of cycle rank two.
Every circuit has one of the two fundamental supports or their symmetric
difference. When the supports overlap all three possibilities occur. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V}

structure Circuit (G : SimpleGraph V) extends Loop G where
  simple : walk.IsCycle

def Circuit.n (P : Circuit G) := mult P.toLoop

theorem Circuit.at_most (P : Circuit G) (e : Sym2 V) : P.n e ≤ 1 :=
  List.nodup_iff_count_le_one.mp P.simple.edges_nodup e

theorem Circuit.one (P : Circuit G) (e : Sym2 V) : P.n e = 1 ↔ e ∈ P.walk.edges := by
  have := P.at_most e
  rw [← cyclic_once P.simple]
  change P.n e = 1 ↔ P.n e%2 = 1
  omega

theorem Circuit.nonzero (P : Circuit G) : ∃ e, P.n e = 1 := by
  have len := P.simple.three_le_length
  rw [← Walk.length_edges] at len
  obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil _ (show P.walk.edges ≠ [] by
    intro bad
    simp [bad] at len)
  exact ⟨e,(P.one e).mpr h⟩

def duo (P Q : Circuit G) (i : Fin 2) : Loop G :=
  if i = 0 then P.toLoop else Q.toLoop

theorem duo_used (P Q : Circuit G) (e : Sym2 V) : used (duo P Q) e = P.n e + Q.n e := by
  rw [used,Fin.sum_univ_two]
  rfl

theorem duo_sparse (P Q : Circuit G) (e : Sym2 V) : used (duo P Q) e ≤ 2 := by
  rw [duo_used]
  exact Nat.add_le_add (P.at_most _) (Q.at_most _)

def Binary (P Q : Circuit G) : Prop :=
  ∀ R : Circuit G, R.n = P.n ∨ R.n = Q.n ∨ R.n = fun e => (P.n e + Q.n e)%2

theorem Binary.generates {P Q : Circuit G} (h : Binary P Q) : Generates (duo P Q) := by
  intro x W hw
  let R : Circuit G := ⟨⟨x,W⟩,hw⟩
  rcases h R with eq|eq|eq
  · refine ⟨{0},fun e => ?_⟩
    rw [Finset.sum_singleton]
    change P.n e%2 = 1 ↔ e ∈ R.walk.edges
    rw [← R.one,eq]
    have := P.at_most e
    omega
  · refine ⟨{1},fun e => ?_⟩
    rw [Finset.sum_singleton]
    change Q.n e%2 = 1 ↔ e ∈ R.walk.edges
    rw [← R.one,eq]
    have := Q.at_most e
    omega
  · refine ⟨Finset.univ,fun e => ?_⟩
    change used (duo P Q) e%2 = 1 ↔ e ∈ R.walk.edges
    rw [duo_used,← R.one,eq]

structure Triple (P Q R : Circuit G) : Prop where
  parity : ∀ e, (P.n e + Q.n e + R.n e)%2 = 0
  all : ∀ D : Circuit G, D.n = P.n ∨ D.n = Q.n ∨ D.n = R.n

variable {P Q R : Circuit G}

theorem Triple.rotate (h : Triple P Q R) : Triple Q R P := by
  refine ⟨fun e => by have := h.parity e; omega,fun D => ?_⟩
  exact (h.all D).imp_left id |>.elim (fun p => .inr (.inr p)) (Or.imp_right Or.inl)

theorem Triple.swap (h : Triple P Q R) : Triple Q P R := by
  refine ⟨fun e => by have := h.parity e; omega,fun D => ?_⟩
  rcases h.all D with c|c|c
  · exact .inr (.inl c)
  · exact .inl c
  · exact .inr (.inr c)

theorem Triple.binary (h : Triple P Q R) : Binary P Q := by
  intro D
  rcases h.all D with d|d|d
  · exact .inl d
  · exact .inr (.inl d)
  · refine .inr (.inr ?_)
    rw [d]
    funext e
    have := R.at_most e
    have := h.parity e
    omega

variable [Fintype V]

theorem Circuit.code (P : Circuit G) : Code G P.base P.base P.n :=
  Code.ofWalk P.walk

theorem Binary.triple (h : Binary P Q) {e f : Sym2 V}
    (u : P.n e = 1) (v : Q.n e = 0) (w : P.n f = 1) (z : Q.n f = 1) :
    ∃ R, Triple P Q R := by
  obtain ⟨x,W,hw,_,o⟩ := (P.code.add_closed Q.code).cycle (e := e) (by simp [u,v])
  let R : Circuit G := ⟨⟨x,W⟩,hw⟩
  have no : R.n f ≠ 1 := by
    intro yes
    have := o f ((R.one f).mp yes)
    simp [w,z] at this
  have eq : R.n = fun d => (P.n d + Q.n d)%2 := by
    rcases h R with r|r|r
    · exact (no (r ▸ w)).elim
    · exact (no (r ▸ z)).elim
    · exact r
  refine ⟨R,fun d => ?_,fun D => ?_⟩
  · rw [eq]
    dsimp
    omega
  · rw [eq]
    exact h D

private theorem no_forest (P : Circuit G) {T : SimpleGraph V} (forest : T.IsAcyclic)
    (h : ∀ e ∈ G.edgeSet, e ∉ T.edgeSet → P.n e = 0) : False := by
  obtain ⟨e,u⟩ := P.nonzero
  have := P.code.even_of_forest forest (fun f hf ht => by rw [h f hf ht]) e
  omega

theorem binary_of_two (con : G.Connected) (two : size G + 1 - Fintype.card V = 2) :
    ∃ P Q : Circuit G, Binary P Q ∧ ∃ e, P.n e = 1 ∧ Q.n e = 0 := by
  obtain ⟨T,le,tr⟩ := con.exists_isTree_le
  let S := G.edgeFinset \ T.edgeFinset
  have card : S.card = 2 := by
    have sizeTree := tr.card_edgeFinset
    have eq : S.card + T.edgeFinset.card = G.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card (edgeFinset_mono le)
    rw [size_eq] at two
    omega
  obtain ⟨e,f,ne,eq⟩ := Finset.card_eq_two.mp card
  have mem (d) : d ∈ G.edgeSet ∧ d ∉ T.edgeSet ↔ d = e ∨ d = f := by
    rw [← mem_edgeFinset,← mem_edgeFinset,← Finset.mem_sdiff]
    change d ∈ S ↔ _
    rw [eq,Finset.mem_insert,Finset.mem_singleton]
  obtain ⟨ge,te⟩ := (mem e).mpr (.inl rfl)
  obtain ⟨gf,tf⟩ := (mem f).mpr (.inr rfl)
  obtain ⟨x,X,hx,ex⟩ := fundamental_cycle le tr.connected e ge te
  obtain ⟨y,Y,hy,ey⟩ := fundamental_cycle le tr.connected f gf tf
  let P : Circuit G := ⟨⟨x,X⟩,hx⟩
  let Q : Circuit G := ⟨⟨y,Y⟩,hy⟩
  have u : P.n e = 1 := (P.one e).mpr ((ex e te).mpr rfl)
  have v : Q.n f = 1 := (Q.one f).mpr ((ey f tf).mpr rfl)
  have p : P.n f = 0 := List.count_eq_zero.mpr (mt (ex f tf).mp ne.symm)
  have q : Q.n e = 0 := List.count_eq_zero.mpr (mt (ey e te).mp ne)
  refine ⟨P,Q,?_,e,u,q⟩
  intro R
  have er := R.at_most e
  have fr := R.at_most f
  by_cases a : R.n e = 1
  · by_cases b : R.n f = 1
    · have zero := ((R.code.add_closed P.code).add_closed Q.code).even_of_forest tr.isAcyclic
        (fun d hd ht => by rcases (mem d).mp ⟨hd,ht⟩ with rfl|rfl <;> omega)
      refine .inr (.inr ?_)
      funext d
      have := zero d
      have := R.at_most d
      omega
    · have zero := (R.code.add_closed P.code).even_of_forest tr.isAcyclic
        (fun d hd ht => by rcases (mem d).mp ⟨hd,ht⟩ with rfl|rfl <;> omega)
      refine .inl ?_
      funext d
      have := zero d
      have := R.at_most d
      have := P.at_most d
      omega
  · by_cases b : R.n f = 1
    · have zero := (R.code.add_closed Q.code).even_of_forest tr.isAcyclic
        (fun d hd ht => by rcases (mem d).mp ⟨hd,ht⟩ with rfl|rfl <;> omega)
      refine .inr (.inl ?_)
      funext d
      have := zero d
      have := R.at_most d
      have := Q.at_most d
      omega
    · exact (no_forest R tr.isAcyclic
        (fun d hd ht => by rcases (mem d).mp ⟨hd,ht⟩ with rfl|rfl <;> omega)).elim

end
end Hobbs.Boundary
end FileDTwo

-- Hobbs.R2.DStranded
section FileDStranded
/-! In a three-circuit graph, failure of a choice of two interior
circuits means some terminal cannot reach the remaining circuit in the
spare graph. The terminal can then be joined to both chosen circuits
without traversing any circuit edge. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {G : SimpleGraph V} {α : Type v} {x y : V}
  {P Q R : Circuit G}

def Stranded (P Q R : Circuit G) (x : V) : Prop :=
  ¬ (spare (duo P Q)).Reachable x R.base

theorem duo_comm (P Q : Circuit G) : spare (duo P Q) = spare (duo Q P) := by
  have eq : used (duo P Q) = used (duo Q P) := by
    funext e
    rw [duo_used,duo_used,add_comm]
  rw [spare,spare,eq]

theorem Stranded.swap (h : Stranded P Q R x) : Stranded Q P R x := by
  unfold Stranded
  rw [duo_comm]
  exact h

theorem duo_edge (P Q : Circuit G) (e) :
    e ∈ (spare (duo P Q)).edgeSet ↔ e ∈ G.edgeSet ∧ ¬(P.n e = 1 ∧ Q.n e = 1) := by
  rw [spare,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_ofPred_eq,duo_used,and_congr_right_iff]
  intro _
  have := P.at_most e
  have := Q.at_most e
  omega

theorem Triple.survive (h : Triple P Q R) (hx : x ∈ R.walk.support) :
    (spare (duo P Q)).Reachable x R.base := by
  obtain ⟨_,W,eq⟩ := R.walk.mem_support_iff_exists_append.mp hx
  refine ⟨W.transfer _ ?_⟩
  intro e he
  have mem : e ∈ R.walk.edges := by rw [eq,Walk.edges_append]; exact List.mem_append_right _ he
  apply (duo_edge P Q e).mpr
  refine ⟨W.edges_subset_edgeSet he,?_⟩
  have := (R.one _).mpr mem
  have := h.parity e
  omega

private theorem first_circuit (P Q R : Circuit G) (W : G.Walk x y) (endpt : y ∈ R.walk.support) :
    ∃ u, (spare (duo P Q)).Reachable x u ∧ (spare (duo Q R)).Reachable x u ∧
      (spare (duo R P)).Reachable x u ∧
      ((u ∈ P.walk.support ∧ u ∈ Q.walk.support) ∨ u ∈ R.walk.support) := by
  induction W with
  | @nil x =>
    exact ⟨x,.refl _,.refl _,.refl _,.inr endpt⟩
  | @cons a b c e W ih =>
    by_cases r : R.n s(a,b) = 1
    · exact ⟨a,.refl _,.refl _,.refl _,.inr
        (R.walk.fst_mem_support_of_mem_edges ((R.one _).mp r))⟩
    by_cases pq : P.n s(a,b) = 1 ∧ Q.n s(a,b) = 1
    · exact ⟨a,.refl _,.refl _,.refl _,.inl
        ⟨P.walk.fst_mem_support_of_mem_edges ((P.one _).mp pq.1),
        Q.walk.fst_mem_support_of_mem_edges ((Q.one _).mp pq.2)⟩⟩
    have ab : (spare (duo P Q)).Adj a b := (duo_edge P Q _).mpr ⟨e,pq⟩
    have bc : (spare (duo Q R)).Adj a b := (duo_edge Q R _).mpr ⟨e,fun w => r w.2⟩
    have ca : (spare (duo R P)).Adj a b := (duo_edge R P _).mpr ⟨e,fun w => r w.1⟩
    obtain ⟨u,t,v,z,hit⟩ := ih endpt
    exact ⟨u,ab.reachable.trans t,bc.reachable.trans v,ca.reachable.trans z,hit⟩

theorem Stranded.into (dx : Stranded P Q R x) (h : Triple P Q R) (con : G.Connected) :
    (spare (duo Q R)).Reachable x P.base ∧ (spare (duo R P)).Reachable x Q.base := by
  obtain ⟨W⟩ := con.preconnected x R.base
  obtain ⟨u,t,v,z,hit⟩ := first_circuit P Q R W R.walk.end_mem_support
  rcases hit with ⟨p,q⟩|r
  · exact ⟨v.trans (h.rotate.survive p),z.trans (h.rotate.rotate.survive q)⟩
  · exact (dx (t.trans (h.survive r))).elim

theorem Stranded.transition (dx : Stranded P Q R x) (dy : Stranded R P Q y)
    (h : Triple P Q R) (con : G.Connected) :
    x ≠ y ∧ (spare (duo Q R)).Reachable x y ∧
    (spare (duo P Q)).Reachable y R.base ∧ (spare (duo R P)).Reachable x Q.base := by
  obtain ⟨a,b⟩ := dx.into h con
  obtain ⟨c,d⟩ := dy.into h.rotate.rotate con
  exact ⟨fun eq => dx (eq ▸ c),a.trans d.symm,c,b⟩

theorem Stranded.must_hit (dx : Stranded P Q R x)
    (reach : (spare (duo P Q)).Reachable y R.base) (W : G.Walk x y) :
    ∃ e ∈ W.edges, P.n e = 1 ∧ Q.n e = 1 := by
  by_contra no
  apply dx
  refine Reachable.trans (v := y) ⟨W.transfer _ ?_⟩ reach
  intro e he
  exact (duo_edge P Q _).mpr ⟨W.edges_subset_edgeSet he,fun c => no ⟨e,he,c⟩⟩

theorem Stranded.hits (dx : Stranded P Q R x) (dy : Stranded R P Q y)
    (h : Triple P Q R) (con : G.Connected) (W : G.Walk x y) (D : Circuit G) :
    ∃ e ∈ W.edges, D.n e = 1 := by
  obtain ⟨_,_,a,b⟩ := dx.transition dy h con
  obtain ⟨e,he,ep,eq⟩ := dx.must_hit a W
  obtain ⟨f,hf,fr,_⟩ := dy.must_hit b W.reverse
  rw [Walk.edges_reverse,List.mem_reverse] at hf
  rcases h.all D with d|d|d
  · exact ⟨e,he,by rw [d,ep]⟩
  · exact ⟨e,he,by rw [d,eq]⟩
  · exact ⟨f,hf,by rw [d,fr]⟩

theorem Stranded.exact_path [Fintype V] (dx : Stranded P Q R x) (dy : Stranded R P Q y)
    (h : Triple P Q R) (con : G.Connected) {m : Sym2 V → ℕ} (c : Code G x y m) :
    ∃ W : G.Walk x y, W.IsPath ∧ ∀ e, W.edges.count e = m e%2 := by
  obtain ⟨W,hw,odd⟩ := c.path
  refine ⟨W,hw,fun e => ?_⟩
  have le := List.nodup_iff_count_le_one.mp hw.edges_nodup e
  by_contra no
  have v : (m e + W.edges.count e)%2 = 1 := by omega
  obtain ⟨u,D,hd,_,all⟩ := (c.close (Code.ofWalk W)).cycle (e := e) v
  let T : Circuit G := ⟨⟨u,D⟩,hd⟩
  obtain ⟨f,wf,tf⟩ := dx.hits dy h con W T
  have := all f ((T.one _).mp tf)
  have := odd _ wf
  have := List.nodup_iff_count_le_one.mp hw.edges_nodup f
  have := List.count_pos_iff.mpr wf
  omega

end
end Hobbs.Boundary
end FileDStranded

-- Hobbs.R2.DSix
section FileDSix
/-! Two walks between stranded terminals are obtained by toggling a
reference walk with each of two cycles. Both parity vectors are simple
paths and together pay for both cycles. In particular each pair of
differently stranded terminals has a path longer than the girth bound. -/

open SimpleGraph
namespace Hobbs.Boundary
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {G : SimpleGraph V} {α : Type v} {x y : V}
  {P Q R : Circuit G} {w : V → V → ℕ} {p : ℕ}

def edgeFee (hw : Weights w) := Sym2.lift ⟨w,hw.symm⟩

variable [Fintype V]

theorem route_edges (hw : Weights w) (W : G.Walk x y) :
    route w W = ∑ e ∈ G.edgeFinset, W.edges.count e * edgeFee hw e := by
  induction W with
  | nil => simp [route_darts]
  | @cons a b c h W ih =>
    have mem : s(a,b) ∈ G.edgeFinset := mem_edgeFinset.mpr h
    rw [route_cons,ih,Walk.edges_cons]
    simp only [List.count_cons,beq_iff_eq,add_mul,Finset.sum_add_distrib]
    simp [ite_mul,mem,edgeFee,add_comm]

theorem Stranded.path_pair (dx : Stranded P Q R x) (dy : Stranded R P Q y)
    (h : Triple P Q R) (con : G.Connected) (hw : Weights w) :
    ∃ W U : G.Walk x y, W.IsPath ∧ U.IsPath ∧
      route w Q.walk + route w R.walk ≤ route w W + route w U := by
  obtain ⟨_,⟨L⟩,_⟩ := dx.transition dy h con
  have le (e) (he : e ∈ L.edges) := (duo_edge Q R _).mp (L.edges_subset_edgeSet he)
  let T := L.transfer G (fun e he => (le e he).1)
  obtain ⟨W,hw',u⟩ := dx.exact_path dy h con ((Code.ofWalk T).add_closed Q.code)
  obtain ⟨U,hu,v⟩ := dx.exact_path dy h con ((Code.ofWalk T).add_closed R.code)
  refine ⟨W,U,hw',hu,?_⟩
  rw [route_edges hw,route_edges hw,route_edges hw,route_edges hw,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← add_mul,← add_mul,u,v]
  apply Nat.mul_le_mul_right
  change Q.n e + R.n e ≤ _
  have := Q.at_most e
  have := R.at_most e
  by_cases both : Q.n e = 1 ∧ R.n e = 1
  · have zero : T.edges.count e = 0 := by
      unfold T
      rw [Walk.edges_transfer]
      exact List.count_eq_zero.mpr (fun he => (le e he).2 both)
    rw [zero]
    omega
  · omega

def Far (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ ∃ W : G.Walk x y, W.IsPath ∧ p < route w W

theorem Stranded.far (dx : Stranded P Q R x) (dy : Stranded R P Q y)
    (h : Triple P Q R) (con : G.Connected) (hw : Weights w) (hg : High G w p) :
    Far G w p x y := by
  refine ⟨(dx.transition dy h con).1,?_⟩
  obtain ⟨W,U,a,b,c⟩ := dx.path_pair dy h con hw
  have l := hg (Ring.ofWalk Q.simple)
  have r := hg (Ring.ofWalk R.simple)
  rw [route_cycle] at l r
  by_cases yes : p < route w W
  · exact ⟨W,a,yes⟩
  exact ⟨U,b,by omega⟩

def Positioned (G : SimpleGraph V) (label : α → V) : Prop :=
  ∃ m, ∃ B : Fin m → Loop G, Generates B ∧
    (∀ e, used B e ≤ 2) ∧ ∀ i j, (spare B).Reachable (label i) (label j)

omit [Fintype V] in
theorem Binary.stranded {label : α → V} (h : Binary P Q) (bad : ¬Positioned G label)
    (R : Circuit G) : ∃ i, Stranded P Q R (label i) := by
  by_contra no
  apply bad
  have reach (i) : (spare (duo P Q)).Reachable (label i) R.base :=
    by_contra (fun miss => no ⟨i,miss⟩)
  exact ⟨2,duo P Q,h.generates,duo_sparse P Q,fun i j => (reach i).trans (reach j).symm⟩

theorem positioned_two (con : G.Connected) (two : size G + 1 - Fintype.card V = 2)
    (hw : Weights w) (hg : High G w p) (label : α → V)
    (near : ∀ i j k, Far G w p (label i) (label j) → Far G w p (label j) (label k) →
      Far G w p (label k) (label i) → False) : Positioned G label := by
  obtain ⟨P,Q,h,e,u,v⟩ := binary_of_two con two
  by_contra bad
  obtain ⟨i,d⟩ := h.stranded bad P
  have overlap : ∃ f, P.n f = 1 ∧ Q.n f = 1 := by
    by_contra miss
    have le : G ≤ spare (duo P Q) := fun a b t =>
      (duo_edge P Q s(a,b)).mpr ⟨t,fun y => miss ⟨_,y⟩⟩
    exact d ((con.preconnected _ _).mono le)
  obtain ⟨f,s,t⟩ := overlap
  obtain ⟨R,hr⟩ := h.triple u v s t
  obtain ⟨a,da⟩ := h.stranded bad R
  obtain ⟨b,db⟩ := hr.rotate.rotate.binary.stranded bad Q
  obtain ⟨c,dc⟩ := hr.rotate.binary.stranded bad P
  exact near a b c (da.far db hr con hw hg) (db.far dc hr.rotate.rotate con hw hg)
    (dc.far da hr.rotate con hw hg)

end
end Hobbs.Boundary
end FileDSix

-- Hobbs.R2.DHigher
section FileDHigher
/-! The rank-two disk theorem and a reduction to non-cactus bridges
of rank at least three. -/

open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts Boundary
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

theorem component_route (w : V → V → ℕ) {a b : t.supp} (P : t.toSimpleGraph.Walk a b) :
    route w (P.map t.toSimpleGraph_hom) = route (weight t w) P := by
  simp [route, Walk.getVert_map, weight]
  rw [Walk.length_map]
  rfl

variable [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
include H

theorem RimRules.far_spacing {a b : C.attachments t}
    (f : Far t.toSimpleGraph (weight t w) p (atPort t a) (atPort t b)) :
    a.val ≠ b.val ∧ p < C.arc w a.val b.val ∧ p < C.arc w b.val a.val := by
  obtain ⟨ne,P,hp,l⟩ := f
  have neq : a.val ≠ b.val := fun eq => ne (congrArg _ (Subtype.ext eq))
  let W : C.off.Walk (C.v a.val) (C.v b.val) := P.map t.toSimpleGraph_hom
  have path : W.IsPath := Walk.IsPath.map Subtype.val_injective hp
  have h := H.long.off_bounds H.sub H.hw H.hg neq W path le_rfl
  have r : route w W = route (weight t w) P := component_route w P
  exact ⟨neq,by omega,by omega⟩

theorem RimRules.no_far_triple (t : C.off.ConnectedComponent) (a b c : C.attachments t)
    (f : Far t.toSimpleGraph (weight t w) p (atPort t a) (atPort t b))
    (g : Far t.toSimpleGraph (weight t w) p (atPort t b) (atPort t c))
    (h : Far t.toSimpleGraph (weight t w) p (atPort t c) (atPort t a)) : False := by
  obtain ⟨ab,l,r⟩ := H.far_spacing f
  obtain ⟨bc,u,v⟩ := H.far_spacing g
  obtain ⟨ca,m,q⟩ := H.far_spacing h
  have := H.cap
  rcases le_total (gap a.val b.val) (gap a.val c.val) with e|e
  · have := C.arc_concat w e
    have := C.arc_add w ca
    omega
  · have := C.arc_concat w e
    have := C.arc_add w ab
    omega

theorem RimRules.interior_two (h : Parts.rank t = 2) : C.Interior t := by
  rw [Parts.rank,edges,order,Nat.card_eq_fintype_card] at h
  have hw : Weights (weight t w) :=
    ⟨fun a b => H.hw.symm _ _,fun a b => H.hw.cases _ _⟩
  exact positioned_two t.connected_toSimpleGraph h hw (BridgeDisk.girth H.hg) (atPort t)
    (H.no_far_triple t)

theorem RimRules.higher_systems (hard : ∀ t : C.off.ConnectedComponent,
    active t → 0 < C.deficit p t → 3 ≤ Parts.rank t →
    2 ≤ (C.attachments t).card → (C.attachments t).card ≤ 4 →
    ¬ Cactus t.toSimpleGraph → C.Interior t) : C.BridgeSystems p := by
  apply H.systems
  intro t a b c d e f
  rcases c.eq_or_lt with eq | lt
  · exact H.interior_two eq.symm
  exact hard t a b lt d e f

end Hobbs.Ring
end FileDHigher

-- Hobbs.R2.UHigh
section FileUHigh
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

def HigherTours (C : Ring G n) (p : ℕ) : Prop :=
  ∀ t : C.off.ConnectedComponent, active t → 0 < C.deficit p t → 3 ≤ rank t →
    2 ≤ (C.attachments t).card → (C.attachments t).card ≤ 4 →
    ¬ Boundary.Cactus t.toSimpleGraph → C.TourBudget p t

theorem RimRules.costs [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
    (hard : C.HigherTours p) : C.CostSystems p := by
  intro t pos
  have a := RimRules.active_of_deficit pos
  suffices Nonempty (C.BridgeDisk t (C.attachments t).card) ∨ C.TourBudget p t by
    rcases this with dis|tour
    · obtain ⟨D⟩ := dis
      exact D.measured H.hw H.hg (dvd_trans (by decide : 2 ∣ 4) H.four)
    · exact tour.measured H.con
  by_cases thin : rank t ≤ 1
  · exact .inl (disk_of_rank_le_one H.con thin rfl)
  by_cases tree : Boundary.Cactus t.toSimpleGraph
  · exact .inl (disk_of_cactus H.con tree)
  by_cases two : rank t = 2
  · exact .inl (disk_of_interior H.con (H.interior_two two))
  obtain ⟨l,u,_⟩ := H.width a
  exact .inr (hard t a pos (by omega) l u tree)

end
end Hobbs.Ring
end FileUHigh

-- Hobbs.R2.WOrbit
section FileWOrbit
/-! Erasure preserves cyclic order, and any chosen cut of the erased
word can be lifted to a cut of the full word. -/
namespace Hobbs.RimWord
variable {u v w : Word} {x y z a b A B : List ℕ} {i j : ℕ}

theorem Orbit.symm (h : Orbit x y) : Orbit y x := by
  induction h with
  | refl => exact .refl _
  | shift => exact .shift _ _
  | flip x => simpa using Orbit.flip x.reverse
  | trans _ _ p q => exact q.trans p

theorem Orbit.map (h : Orbit x y) (f : ℕ → ℕ) : Orbit (x.map f) (y.map f) := by
  induction h with
  | refl => exact .refl _
  | shift => simp only [List.map_append]; exact .shift _ _
  | flip => rw [List.map_reverse]; exact .flip _
  | trans _ _ p q => exact p.trans q

theorem Orbit.filter (h : Orbit x y) (f : ℕ → Bool) :
    Orbit (x.filter f) (y.filter f) := by
  induction h with
  | refl => exact .refl _
  | shift => simp only [List.filter_append]; exact .shift _ _
  | flip => rw [List.filter_reverse]; exact .flip _
  | trans _ _ p q => exact p.trans q

theorem Orbit.count (h : Orbit x y) (a : ℕ) : x.count a = y.count a := by
  induction h with
  | refl => rfl
  | shift => simp [Nat.add_comm]
  | flip => simp
  | trans _ _ p q => exact p.trans q

theorem filter_split {p : ℕ → Bool} (h : x.filter p = a++b) :
    ∃ l r, x = l++r ∧ l.filter p = a ∧ r.filter p = b := by
  induction x generalizing a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons i x ih =>
    cases a with
    | nil => exact ⟨[],_,rfl,rfl,h⟩
    | cons j a =>
      by_cases e : p i = true
      · rw [List.filter_cons_of_pos e,List.cons_append,List.cons.injEq] at h
        obtain ⟨rfl,h'⟩ := h
        obtain ⟨l,r,eq,u,v⟩ := ih h'
        exact ⟨i::l,r,by rw [eq,List.cons_append],by rw [List.filter_cons_of_pos e,u],v⟩
      · rw [List.filter_cons_of_neg e] at h
        obtain ⟨l,r,eq,u,v⟩ := ih h
        exact ⟨i::l,r,by rw [eq,List.cons_append],by rw [List.filter_cons_of_neg e,u],v⟩

theorem Orbit.lift {p : ℕ → Bool} (h : Orbit x y) (eq : z.filter p = x) :
    ∃ w, Orbit z w ∧ w.filter p = y := by
  induction h generalizing z with
  | refl => exact ⟨_,.refl _,eq⟩
  | shift a b =>
    obtain ⟨l,r,rfl,u,v⟩ := filter_split eq
    exact ⟨_,.shift _ _,by rw [List.filter_append,u,v]⟩
  | flip => exact ⟨_,.flip _,by rw [List.filter_reverse,eq]⟩
  | trans _ _ ih jk =>
    obtain ⟨w,p,hw⟩ := ih eq
    obtain ⟨r,q,hr⟩ := jk hw
    exact ⟨r,p.trans q,hr⟩

theorem name_eq (h : i < A.length) : name A i = A[i] := by
  simp [name,List.getElem?_eq_getElem h]
theorem name_mem (h : i < A.length) : name A i ∈ A := by
  rw [name_eq h]
  exact List.getElem_mem h
theorem name_extend (h : i < A.length) (b : ℕ) : name (A++[b]) i = name A i := by
  rw [name_eq (by simp; omega),List.getElem_append_left h,name_eq h]
theorem name_last (A : List ℕ) (b : ℕ) : name (A++[b]) A.length = b := by
  rw [name_eq (by simp),List.getElem_append_right (by omega)]
  simp
theorem name_injective (nd : A.Nodup) (hi : i < A.length) (hj : j < A.length)
    (same : name A i = name A j) : i = j := by
  rw [name_eq hi,name_eq hj] at same
  have inj := List.nodup_iff_injective_getElem.mp nd
  exact congrArg Fin.val (@inj ⟨i,hi⟩ ⟨j,hj⟩ same)
theorem Frame.length (h : Frame u v A) : A.length = v.kinds.length := by
  simpa using congrArg List.length h.kinds

theorem Frame.kind_at (h : Frame u v A) (hi : i < v.kinds.length) :
    u.kind (name A i) = v.kind i := by
  have valid : i < A.length := h.length.symm ▸ hi
  change u.kind (name A i) = name v.kinds i
  rw [name_eq valid,← h.kinds,name_eq (A := A.map u.kind) (by simpa using valid),List.getElem_map]

theorem Frame.full (h : Frame u v A) (len : u.kinds.length = v.kinds.length) :
    A.toFinset = Finset.range u.kinds.length := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (h.valid i (List.mem_toFinset.mp hi))
  · rw [List.toFinset_card_of_nodup h.distinct,Finset.card_range,h.length,len]

/-- Re-index an extracted word without losing any of its letters. -/
theorem Frame.align (h : Frame u v A) (g : Frame v w B)
    (len : v.kinds.length = w.kinds.length) :
    ∃ C, Frame u w C ∧ C.toFinset = A.toFinset := by
  let C := B.map (name A)
  have lo (i) (hi : i ∈ B) : i < A.length := h.length.symm ▸ g.valid i hi
  have sub : C ⊆ A := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact name_mem (lo _ hi)
  have nd : C.Nodup := List.Nodup.map_on
    (fun i hi j hj => name_injective h.distinct (lo i hi) (lo j hj)) g.distinct
  have eq : C.toFinset = A.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro i mem
      exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp mem))
    · rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup h.distinct]
      simp [C,h.length,g.length,len]
  refine ⟨C,⟨nd,fun i hi => h.valid i (sub hi),?_,g.labels,?_⟩,eq⟩
  · rw [← g.kinds]
    unfold C
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => h.kind_at (g.valid i hi))
  · have cf : u.order.filter (fun a => a ∈ C) = u.order.filter (fun a => a ∈ A) := by
      apply List.filter_congr
      intro i _
      simp only [decide_eq_decide]
      exact (show i ∈ C ↔ i ∈ A by rw [← List.mem_toFinset,eq,List.mem_toFinset])
    have ff : v.order.filter (fun a => a ∈ B) = v.order := by
      rw [List.filter_eq_self]
      intro i hi
      apply decide_eq_true
      rw [← List.mem_toFinset,g.full len,Finset.mem_range]
      exact h.labels i hi
    have comp : w.order.map (name C) = (w.order.map (name B)).map (name A) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      have il : i < B.length := g.length.symm ▸ g.labels i hi
      rw [name_eq (show i < C.length by simpa [C] using il),Function.comp_apply,name_eq il]
      exact List.getElem_map ..
    have go := g.order
    rw [ff] at go
    rw [cf,comp]
    exact h.order.trans (go.map _)

end Hobbs.RimWord
end FileWOrbit

-- Hobbs.R2.WCyclic
section FileWCyclic
/-! Oriented circular order on an actual list of distinct rim vertices. -/
namespace Hobbs.RimWord
variable {n : ℕ} {a b c : Fin n} {L R : List (Fin n)} {rev : Bool}

def dist (rev : Bool) (a b : Fin n) : ℕ := if rev then gap b a else gap a b

theorem dist_self (rev : Bool) (a : Fin n) : dist rev a a = 0 := by simp [dist]
theorem dist_add (rev : Bool) (ne : a ≠ b) : dist rev a b + dist rev b a = n := by
  cases rev
  · exact gap_add ne
  · exact gap_add ne.symm
theorem dist_lt (rev : Bool) (a b : Fin n) : dist rev a b < n := by
  cases rev
  · exact gap_lt a b
  · exact gap_lt b a
theorem dist_pos (rev : Bool) (ne : a ≠ b) : 0 < dist rev a b := by
  cases rev
  · exact gap_pos ne
  · exact gap_pos ne.symm
theorem dist_inj (rev : Bool) (a : Fin n) : Function.Injective (dist rev a) := by
  cases rev
  · exact gap_injective a
  · intro i j eq
    change gap i a = gap j a at eq
    by_cases ai : a = i
    · subst i
      by_contra ne
      rw [gap_self] at eq
      have := gap_pos (Ne.symm ne)
      omega
    by_cases aj : a = j
    · subst j
      rw [gap_self] at eq
      have := gap_pos (Ne.symm ai)
      omega
    apply gap_injective a
    have := gap_add ai
    have := gap_add aj
    omega

theorem dist_concat (h : dist rev a b ≤ dist rev a c) :
    dist rev a b + dist rev b c = dist rev a c := by
  cases rev
  · exact gap_concat h
  · change gap b a ≤ gap c a at h
    change gap b a + gap c b = gap c a
    by_cases e : gap c b ≤ gap c a
    · have := gap_concat e
      omega
    have := gap_concat (le_of_not_ge e)
    have ne : a ≠ b := by rintro rfl; omega
    have := gap_add ne
    have := gap_lt c b
    omega

theorem dist_rotate (ne : a ≠ b) (h : dist rev a b < dist rev a c) :
    dist rev b c < dist rev b a := by
  have := dist_add rev ne
  have := dist_concat h.le
  have := dist_lt rev a c
  omega

theorem dist_flip (rev : Bool) (a b : Fin n) : dist (!rev) a b = dist rev b a := by
  cases rev <;> rfl

structure Oriented (rev : Bool) (l : List (Fin n)) : Prop where
  nd : l.Nodup
  cyclic : ∀ a b c, [a,b,c].Sublist l → dist rev a b < dist rev a c

theorem Oriented.sub (h : Oriented rev L) (sub : R.Sublist L) : Oriented rev R :=
  ⟨h.nd.sublist sub,fun a b c g => h.cyclic a b c (g.trans sub)⟩

theorem Oriented.flip (h : Oriented rev L) : Oriented (!rev) L.reverse := by
  refine ⟨by simpa using h.nd,?_⟩
  intro a b c hs
  have mem : [c,b,a].Sublist L := by simpa using hs.reverse
  have ne : c ≠ b := by have := h.nd.sublist mem; simp at this; tauto
  have := dist_concat (h.cyclic _ _ _ mem).le
  have := dist_pos rev ne
  rw [dist_flip,dist_flip]
  omega

theorem Oriented.swap (h : Oriented rev (L++R)) : Oriented rev (R++L) := by
  refine ⟨h.nd.perm List.perm_append_comm,?_⟩
  intro a b c sub
  obtain ⟨x,y,eq,hx,hy⟩ := List.sublist_append_iff.mp sub
  have whole := hy.append hx
  have split : [a,b,c] = y++x ∨ [b,c,a] = y++x ∨ [c,a,b] = y++x := by
    have t := eq.symm
    rcases List.append_eq_cons_iff.mp t with ⟨rfl,rfl⟩|⟨p,rfl,hp⟩
    · simp
    rcases List.append_eq_cons_iff.mp hp.symm with ⟨rfl,rfl⟩|⟨q,rfl,hq⟩
    · simp
    rcases List.append_eq_cons_iff.mp hq.symm with ⟨rfl,rfl⟩|⟨r,rfl,hr⟩
    · simp
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hr.symm
    simp
  rcases split with eq|eq|eq <;> rw [← eq] at whole
  · exact h.cyclic _ _ _ whole
  · have nd := h.nd.sublist whole
    simp at nd
    exact dist_rotate (by tauto : c ≠ a) (dist_rotate (by tauto : b ≠ c) (h.cyclic _ _ _ whole))
  · have nd := h.nd.sublist whole
    simp at nd
    exact dist_rotate (by tauto : c ≠ a) (h.cyclic _ _ _ whole)

theorem Oriented.increasing (h : L.Pairwise (· < ·)) : Oriented false L := by
  refine ⟨h.imp (fun lt => ne_of_lt lt),?_⟩
  intro a b c sub
  have ordered := h.sublist sub
  have ab : a < b := (List.pairwise_cons.mp ordered).1 _ (by simp)
  have bc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).1 _ (by simp)
  change gap a b < gap a c
  unfold gap
  split_ifs <;> omega

theorem Orbit.realign {x y : List ℕ} {I : List (ℕ × Fin n)}
    (h : Orbit x y) (old : I.map Prod.fst = x) (o : Oriented rev (I.map Prod.snd)) :
    ∃ J : List (ℕ × Fin n), ∃ r, I.Perm J ∧ J.map Prod.fst = y ∧
      Oriented r (J.map Prod.snd) := by
  induction h generalizing I rev with
  | refl => exact ⟨I,rev,List.Perm.refl _,old,o⟩
  | shift a b =>
    obtain ⟨l,r,rfl,el,er⟩ := List.map_eq_append_iff.mp old
    rw [List.map_append] at o
    exact ⟨_,rev,List.perm_append_comm,by rw [List.map_append,el,er],by rw [List.map_append]; exact o.swap⟩
  | flip =>
    exact ⟨I.reverse,!rev,List.perm_reverse.mpr (List.Perm.refl _),
      by rw [List.map_reverse,old],by rw [List.map_reverse]; exact o.flip⟩
  | trans _ _ first last =>
    obtain ⟨J,r,p,eq,ord⟩ := first old o
    obtain ⟨K,s,q,eq',ord'⟩ := last eq ord
    exact ⟨K,s,p.trans q,eq',ord'⟩

end Hobbs.RimWord
end FileWCyclic

-- Hobbs.R2.WEncode
section FileWEncode
/-! Realizations of words on a family of disjoint sets of actual ports.
Passage to a subfamily retains the same underlying ports. -/
namespace Hobbs.RimWord
universe v
variable {J : Type v} {n : ℕ} {pool : Finset J} {typ : J → ℕ} {pins : J → Finset (Fin n)}
variable {u w : Word} {A : List ℕ}

structure Encoding (pool : Finset J) (typ : J → ℕ) (pins : J → Finset (Fin n))
    (u : Word) where
  idx : Fin u.kinds.length → J
  inj : Function.Injective idx
  inside : ∀ i, idx i ∈ pool
  kind : ∀ i, typ (idx i) = u.kind i.val
  points : List (ℕ × Fin n)
  rev : Bool
  ordered : Oriented rev (points.map Prod.snd)
  labels : points.map Prod.fst = u.order
  bounded : ∀ i ∈ u.order, i < u.kinds.length
  attached : ∀ i p, (i.val,p) ∈ points ↔ p ∈ pins (idx i)

theorem index_name (nd : A.Nodup) {i : ℕ} (hi : i < A.length) :
    A.idxOf (name A i) = i := by
  rw [name_eq hi]
  exact nd.idxOf_getElem i hi

theorem name_index {i : ℕ} (hi : i ∈ A) : name A (A.idxOf i) = i := by
  rw [name_eq (List.idxOf_lt_length_of_mem hi)]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)

namespace Encoding
variable (E : Encoding pool typ pins u)

def Full := ∀ j ∈ pool, ∃ i, E.idx i = j

theorem project (h : Frame u w A) :
    ∃ F : Encoding pool typ pins w, ∀ i, F.idx i = E.idx
      ⟨name A i.val,h.valid _ (name_mem (h.length.symm ▸ i.isLt))⟩ := by
  let g (i : Fin w.kinds.length) : Fin u.kinds.length :=
    ⟨name A i.val,h.valid _ (name_mem (h.length.symm ▸ i.isLt))⟩
  let p := E.points.filter (fun t => t.1 ∈ A)
  have old : p.map Prod.fst = u.order.filter (fun a => a ∈ A) := by
    rw [← E.labels,List.filter_map]
    rfl
  obtain ⟨q,r,perm,same,ord⟩ := h.order.realign old
    (E.ordered.sub (List.filter_sublist.map Prod.snd))
  let rename : ℕ × Fin n → ℕ × Fin n := fun t => (A.idxOf t.1,t.2)
  have label : (q.map rename).map Prod.fst = w.order := by
    have eq : (q.map rename).map Prod.fst = (q.map Prod.fst).map (A.idxOf ·) := by
      rw [List.map_map,List.map_map]
      rfl
    rw [eq,same,List.map_map]
    exact (List.map_congr_left (l := w.order)
      (g := id) (fun i hi => index_name h.distinct (h.length.symm ▸ h.labels i hi))).trans
      (List.map_id _)
  have att (i : Fin w.kinds.length) (x) :
      (i.val,x) ∈ q.map rename ↔ x ∈ pins (E.idx (g i)) := by
    have im := name_mem (A := A) (show i.val < A.length by rw [h.length]; omega)
    rw [← E.attached]
    constructor
    · intro mem
      obtain ⟨⟨b,y⟩,m,eq⟩ := List.mem_map.mp mem
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
      change A.idxOf b = i.val at e₁
      change y = x at e₂
      obtain ⟨q',b'⟩ := List.mem_filter.mp (perm.mem_iff.mpr m)
      have ba : b ∈ A := of_decide_eq_true b'
      change (name A i.val,x) ∈ E.points
      rw [← e₁,name_index ba,← e₂]
      exact q'
    · intro m
      refine List.mem_map.mpr ⟨((g i).val,x),perm.mem_iff.mp
        (List.mem_filter.mpr ⟨m,decide_eq_true im⟩),?_⟩
      exact Prod.ext (index_name h.distinct (h.length.symm ▸ i.isLt)) rfl
  refine ⟨⟨E.idx ∘ g,?_,fun i => E.inside (g i),fun i => (E.kind (g i)).trans
    (h.kind_at i.isLt),q.map rename,r,?_,label,h.labels,att⟩,fun _ => rfl⟩
  · exact E.inj.comp (fun i j eq => Fin.ext (name_injective h.distinct
      (h.length.symm ▸ i.isLt) (h.length.symm ▸ j.isLt) (congrArg Fin.val eq)))
  · rw [List.map_map]
    exact ord

theorem project_full (full : E.Full) (eq : EquivOrder u w) :
    ∃ F : Encoding pool typ pins w, F.Full := by
  obtain ⟨⟨A,h⟩,len⟩ := eq
  obtain ⟨F,g⟩ := E.project h
  refine ⟨F,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := full x hx
  have mem : i.val ∈ A := by rw [← List.mem_toFinset,h.full len,Finset.mem_range]; exact i.isLt
  let j : Fin w.kinds.length := ⟨A.idxOf i.val,by
    rw [← h.length]
    exact List.idxOf_lt_length_of_mem mem⟩
  exact ⟨j,(g j).trans (congrArg E.idx (Fin.ext (name_index mem)))⟩

end Encoding
end Hobbs.RimWord
end FileWEncode

-- Hobbs.R2.WBuild
section FileWBuild
/-! Enumerate an arbitrary family of disjoint port sets and read off a
word. The construction scans the actual rim indices in increasing order. -/
namespace Hobbs.RimWord
universe v
variable {J : Type v} {n : ℕ} {pool : Finset J} {typ : J → ℕ} {pins : J → Finset (Fin n)}
variable {u : Word}

theorem encode (pool : Finset J) (typ : J → ℕ) (pins : J → Finset (Fin n))
    (sep : ∀ i ∈ pool, ∀ j ∈ pool, ∀ p, p ∈ pins i → p ∈ pins j → i = j) :
    ∃ u, ∃ E : Encoding pool typ pins u, E.Full := by
  classical
  let kinds := pool.toList.map typ
  let idx : Fin kinds.length → J := fun i => pool.toList.get
    ⟨i.val,by simpa [kinds] using i.isLt⟩
  have inj : Function.Injective idx := by
    intro i j eq
    have same := List.nodup_iff_injective_get.mp pool.nodup_toList eq
    have ev := congrArg Fin.val same
    exact Fin.ext ev
  have inside (i) : idx i ∈ pool :=
    Finset.mem_toList.mp (List.get_mem ..)
  have full (j) (hj : j ∈ pool) : ∃ i, idx i = j := by
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hj)
    exact ⟨⟨i.val,by simpa [kinds] using i.isLt⟩,eq⟩
  let used (p : Fin n) := ∃ i, p ∈ pins (idx i)
  let tag (p : Fin n) := if h : used p then h.choose.val else 0
  have hit (i : Fin kinds.length) (p : Fin n) (m : p ∈ pins (idx i)) : tag p = i.val := by
    have ok : used p := ⟨i,m⟩
    unfold tag
    rw [dif_pos ok]
    exact congrArg Fin.val (inj (sep _ (inside _) _ (inside _) _ ok.choose_spec m))
  let all := List.ofFn (id : Fin n → Fin n)
  let loc := all.filter (fun p => used p)
  let read := loc.map (fun p => (tag p,p))
  have mem (p : Fin n) : p ∈ loc ↔ used p := by
    simp [loc,all,List.mem_ofFn]
  let w : Word := ⟨kinds,loc.map tag⟩
  have sorted : all.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa [all,Fin.lt_def] using lt
  refine ⟨w,⟨idx,inj,inside,?_,read,false,?_,?_,?_,?_⟩,full⟩
  · intro i
    change typ _ = name kinds i.val
    rw [name_eq i.isLt]
    exact (List.getElem_map ..).symm
  · have e : read.map Prod.snd = loc := by simp [read,Function.comp_def]
    rw [e]
    exact (Oriented.increasing sorted).sub List.filter_sublist
  · unfold read
    rw [List.map_map]
    rfl
  · intro i mi
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mi
    obtain ⟨j,hj⟩ := (mem p).mp mp
    rw [hit j p hj]
    exact j.isLt
  · intro i p
    change (i.val,p) ∈ loc.map (fun p => (tag p,p)) ↔ _
    constructor
    · intro h
      obtain ⟨q,mq,e⟩ := List.mem_map.mp h
      obtain ⟨q1,q2⟩ := Prod.mk.inj e
      subst q
      obtain ⟨j,mj⟩ := (mem p).mp mq
      have eq : j = i := Fin.ext ((hit j p mj).symm.trans q1)
      exact eq ▸ mj
    · intro hp
      exact List.mem_map.mpr ⟨p,(mem p).mpr ⟨i,hp⟩,Prod.ext (hit i p hp) rfl⟩

namespace Encoding
variable (E : Encoding pool typ pins u)

theorem count (i : Fin u.kinds.length) :
    u.order.count i.val = (pins (E.idx i)).card := by
  let g := E.points.filter (fun x => x.1 == i.val)
  have eq : (g.map Prod.snd).toFinset = pins (E.idx i) := by
    ext p
    rw [← E.attached]
    simp [g]
  have sub : (g.map Prod.snd).Sublist (E.points.map Prod.snd) := List.filter_sublist.map _
  have nd := E.ordered.nd.sublist sub
  rw [← eq,List.toFinset_card_of_nodup nd,List.length_map,← E.labels,
    List.count_eq_length_filter,List.filter_map,List.length_map]
  rfl

theorem legal (E : Encoding pool typ pins u)
    (info : ∀ j ∈ pool, (1 ≤ typ j ∧ typ j ≤ 4) ∧ (pins j).card = degree (typ j)) : Legal u := by
  refine ⟨?_,E.bounded,?_⟩
  · intro i hi
    have := (info _ (E.inside ⟨i,hi⟩)).1
    rwa [E.kind] at this
  · intro i hi
    have := (info _ (E.inside ⟨i,hi⟩)).2
    rw [E.kind] at this
    exact (E.count ⟨i,hi⟩).trans this

theorem len : E.points.length = u.order.length := by simpa using congrArg List.length E.labels

def slot (i : Fin u.order.length) := (E.points.get ⟨i.val,E.len.symm ▸ i.isLt⟩).2

theorem lookup (i : Fin u.order.length) : (u.order.get i, E.slot i) ∈ E.points := by
  let j : Fin E.points.length := ⟨i.val,E.len.symm ▸ i.isLt⟩
  have same : (E.points.get j).1 = u.order.get i := by
    have a := congrArg (fun l => name l i.val) E.labels
    simpa [name_eq (show i.val < (E.points.map Prod.fst).length by rw [E.labels]; exact i.isLt),
      name_eq i.isLt,j,List.get_eq_getElem] using a
  rw [← same]
  exact E.points.get_mem j

theorem locate {i : ℕ} {p : Fin n} (m : (i,p) ∈ E.points) :
    ∃ j : Fin u.order.length, u.order.get j = i ∧ E.slot j = p := by
  obtain ⟨q,e⟩ := List.mem_iff_get.mp m
  let j : Fin u.order.length := ⟨q.val,E.len ▸ q.isLt⟩
  have pt : E.slot j = p := congrArg Prod.snd e
  have one : ∀ a ∈ E.points, ∀ b ∈ E.points, a.2 = b.2 → a = b :=
    (List.nodup_map_iff_inj_on (E.ordered.nd.of_map _)).mp E.ordered.nd
  have eq := one _ (E.lookup j) _ (show (i,p) ∈ E.points by rw [← e]; exact E.points.get_mem q) pt
  exact ⟨j,congrArg Prod.fst eq,pt⟩

theorem slot_inj : Function.Injective E.slot := by
  intro i j eq
  have inj := List.nodup_iff_injective_getElem.mp E.ordered.nd
  let I : Fin (E.points.map Prod.snd).length := ⟨i.val,by simp [E.len]⟩
  let J : Fin (E.points.map Prod.snd).length := ⟨j.val,by simp [E.len]⟩
  have same := @inj I J (by dsimp only; rw [List.getElem_map,List.getElem_map]; exact eq)
  have ev := congrArg Fin.val same
  exact Fin.ext ev

end Encoding
end Hobbs.RimWord
end FileWBuild

-- Hobbs.R2.WMetric
section FileWMetric
/-! Arc sums on an arbitrary ordered subsequence of the rim. -/
open SimpleGraph
namespace Hobbs.RimWord
universe v
variable {J : Type v} {n m : ℕ} {pool : Finset J} {typ : J → ℕ} {pins : J → Finset (Fin n)}
variable {u : Word} {a b c : Fin n}

theorem Oriented.three {l : List (Fin n)} {rev : Bool} (h : Oriented rev l)
    {i j k : Fin l.length} (ij : i < j) (jk : j < k) :
    dist rev (l.get i) (l.get j) < dist rev (l.get i) (l.get k) := by
  apply h.cyclic
  let t := [l.get i,l.get j,l.get k]
  let f (q : Fin t.length) := if q.val = 0 then i else if q.val = 1 then j else k
  have len : t.length = 3 := rfl
  have mono : StrictMono f := by
    intro x y xy
    unfold f
    split_ifs <;> omega
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono f mono,?_⟩
  intro q
  change t.get q = l.get (f q)
  have qv : q.val < 3 := q.isLt
  have cases : q = ⟨0,by simp⟩ ∨ q = ⟨1,by simp⟩ ∨ q = ⟨2,by simp⟩ := by
    simp only [Fin.ext_iff]; omega
  rcases cases with rfl|rfl|rfl <;> rfl

namespace Encoding
variable (E : Encoding pool typ pins u)

theorem three {i j k : Fin u.order.length} (ij : i < j) (jk : j < k) :
    dist E.rev (E.slot i) (E.slot j) < dist E.rev (E.slot i) (E.slot k) := by
  let f (a : Fin u.order.length) : Fin (E.points.map Prod.snd).length :=
    ⟨a.val,by simp [E.len]⟩
  have eq (a : Fin u.order.length) : (E.points.map Prod.snd).get (f a) = E.slot a := by
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  rw [← eq i,← eq j,← eq k]
  exact E.ordered.three (show f i < f j from ij) (show f j < f k from jk)

theorem ordered_lt {i j k : Fin u.order.length} (h : gap i j < gap i k) :
    dist E.rev (E.slot i) (E.slot j) < dist E.rev (E.slot i) (E.slot k) := by
  have ik : i ≠ k := by rintro rfl; simp at h
  by_cases same : i = j
  · subst j
    rw [dist_self]
    exact dist_pos E.rev (E.slot_inj.ne ik)
  have order : (i < j ∧ j < k) ∨ (k < i ∧ i < j) ∨ (j < k ∧ k < i) := by
    unfold gap at h
    split_ifs at h <;> omega
  rcases order with ⟨ij,jk⟩|⟨ki,ij⟩|⟨jk,ki⟩
  · exact E.three ij jk
  · exact dist_rotate (E.slot_inj.ne ki.ne) (E.three ki ij)
  · exact dist_rotate (E.slot_inj.ne ki.ne) (dist_rotate (E.slot_inj.ne jk.ne) (E.three jk ki))

theorem ordered_le {i j k : Fin u.order.length} (h : gap i j ≤ gap i k) :
    dist E.rev (E.slot i) (E.slot j) ≤ dist E.rev (E.slot i) (E.slot k) := by
  rcases eq_or_lt_of_le h with e|l
  · rw [gap_injective i e]
  · exact (E.ordered_lt l).le

def span (i j : Fin u.order.length) := dist E.rev (E.slot i) (E.slot j)

theorem span_concat {i j k : Fin u.order.length} (h : gap i j ≤ gap i k) :
    E.span i j + E.span j k = E.span i k := dist_concat (E.ordered_le h)

end Encoding

/-- Telescoping over a cyclic interval works for any additive arc valuation. -/
theorem telescope (F : Fin m → Fin m → ℕ)
    (zero : ∀ i, F i i = 0)
    (add : ∀ {i j k}, gap i j ≤ gap i k → F i j + F j k = F i k)
    (i j : Fin m) :
    (∑ x ∈ arcSet i j, F x (nxt x)) = F i j := by
  generalize h : gap i j = t
  induction t generalizing j with
  | zero =>
    have eq : j = i := gap_injective i (h.trans (gap_self i).symm)
    subst j
    simp [arcSet,zero]
  | succ t ih =>
    have bound := gap_lt i j
    let z := shift i t (by omega)
    have az : gap i z = t := gap_shift ..
    have endpt : nxt z = j := gap_injective i ((gap_nxt (show gap i z+1 < m by omega)).trans
      (by omega))
    have miss : z ∉ arcSet i z := by simp
    have defn : arcSet i j = insert z (arcSet i z) := by
      ext x
      rw [mem_arcSet,Finset.mem_insert,mem_arcSet,← (gap_injective i).eq_iff]
      omega
    rw [defn,Finset.sum_insert miss,endpt,ih z az,Nat.add_comm,add (by omega)]

theorem total_arc (F : Fin m → Fin m → ℕ) (zero : ∀ i, F i i = 0)
    (add : ∀ {i j k}, gap i j ≤ gap i k → F i j + F j k = F i k)
    {i j : Fin m} (ne : i ≠ j) :
    (∑ x, F x (nxt x)) = F i j + F j i := by
  rw [← telescope F zero add i j,← telescope F zero add j i]
  have e : arcSet j i = Finset.univ.filter (fun x => ¬gap i x < gap i j) := by
    ext x
    simp [gap_compl ne]
  rw [e]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

variable {V : Type*} {G : SimpleGraph V}
namespace Encoding
variable (E : Encoding pool typ pins u) (C : Ring G n) (w : V → V → ℕ)

def weight (i j : Fin u.order.length) :=
  if E.rev then C.arc w (E.slot j) (E.slot i) else C.arc w (E.slot i) (E.slot j)

theorem weight_self (i : Fin u.order.length) : E.weight C w i i = 0 := by
  simp [weight,Ring.arc,arcSet]

theorem weight_concat {i j k : Fin u.order.length} (h : gap i j ≤ gap i k) :
    E.weight C w i j + E.weight C w j k = E.weight C w i k := by
  have a := E.ordered_le h
  have d := E.span_concat h
  cases r : E.rev <;> simp only [weight,span,dist,r,Bool.false_eq_true,↓reduceIte] at a d ⊢
  · exact C.arc_concat w a
  · rw [Nat.add_comm]
    exact C.arc_concat w (by omega)

theorem weight_compl {i j : Fin u.order.length} (ne : i ≠ j) :
    E.weight C w i j + E.weight C w j i = C.mass w := by
  unfold weight
  split
  · exact C.arc_add w (E.slot_inj.ne ne.symm)
  · exact C.arc_add w (E.slot_inj.ne ne)

theorem weight_bounds (hw : Weights w) (i j : Fin u.order.length) :
    E.span i j ≤ E.weight C w i j ∧ E.weight C w i j ≤ 2*E.span i j := by
  have lo (x y : Fin n) : gap x y ≤ C.arc w x y := by
    rw [← C.path_cost]
    unfold Chain.cost
    have small (a : Fin (gap x y)) : 1 ≤
        w ((C.path x y).v a.castSucc) ((C.path x y).v a.succ) := by
      have := hw.cases ((C.path x y).v a.castSucc) ((C.path x y).v a.succ)
      omega
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => small i)
  have hi (x y : Fin n) : C.arc w x y ≤ 2*gap x y := by
    rw [← C.path_cost]
    exact (C.path x y).cost_le hw
  unfold span weight dist
  split <;> exact ⟨lo ..,hi ..⟩

end Encoding
end Hobbs.RimWord
end FileWMetric

-- Hobbs.R2.WWindow
section FileWWindow
/-! Natural indices and the half-open lists used by the affine system. -/
open SimpleGraph
namespace Hobbs.RimWord
universe v
variable {J : Type v} {n m i j r : ℕ} {pool : Finset J} {typ : J → ℕ} {pins : J → Finset (Fin n)}
variable {u : Word}

def window (m i j : ℕ) : List ℕ :=
  if i < j then (List.range j).drop i else (List.range m).drop i ++ List.range j

theorem tail_iff : r ∈ (List.range m).drop i ↔ i ≤ r ∧ r < m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t,ht,eq⟩
    rw [List.getElem_drop,List.getElem_range] at eq
    rw [List.length_drop,List.length_range] at ht
    omega
  · rintro ⟨ir,rm⟩
    exact ⟨r-i,by rw [List.length_drop,List.length_range]; omega,
      by rw [List.getElem_drop,List.getElem_range];omega⟩

theorem window_iff {i j : Fin m} (ne : i ≠ j) (r : ℕ) :
    r ∈ window m i.val j.val ↔ ∃ x ∈ arcSet i j, x.val = r := by
  have bound : r ∈ window m i.val j.val → r < m := by
    unfold window
    split <;> simp only [tail_iff,List.mem_append,List.mem_range] <;> omega
  by_cases lt : r < m
  · have eq : (∃ x ∈ arcSet i j, x.val = r) ↔ gap i ⟨r,lt⟩ < gap i j := by
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact mem_arcSet.mp hx
      · exact fun h => ⟨_,mem_arcSet.mpr h,rfl⟩
    rw [eq]
    clear bound eq
    have neq := Fin.val_ne_of_ne ne
    unfold window gap
    simp only
    split_ifs <;> simp only [tail_iff,List.mem_append,List.mem_range] <;> omega
  · exact ⟨fun h => (lt (bound h)).elim,by rintro ⟨x,_,rfl⟩; omega⟩

theorem window_nodup (m i j : ℕ) : (window m i j).Nodup := by
  have nd (m : ℕ) : ((List.range m).drop i).Nodup :=
    List.nodup_range.sublist (List.drop_sublist ..)
  unfold window
  split
  · exact nd _
  · rw [List.nodup_append']
    refine ⟨nd _,List.nodup_range,?_⟩
    intro x hx hy
    have := tail_iff.mp hx
    have := List.mem_range.mp hy
    omega

theorem list_fin_sum (L : List ℕ) (D : Finset (Fin m)) (g : ℕ → ℕ) (nd : L.Nodup)
    (eq : ∀ r, r ∈ L ↔ ∃ x ∈ D, x.val = r) :
    (L.map g).sum = ∑ x ∈ D, g x.val := by
  rw [← List.sum_toFinset g nd]
  symm
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i hi => List.mem_toFinset.mpr ((eq _).mpr ⟨i,hi,rfl⟩)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    obtain ⟨x,hx,e⟩ := (eq _).mp (List.mem_toFinset.mp hi)
    exact ⟨x,hx,e⟩

theorem all_sum (m : ℕ) (g : ℕ → ℕ) : ((List.range m).map g).sum = ∑ i : Fin m, g i.val := by
  refine list_fin_sum _ _ _ List.nodup_range ?_
  intro r
  rw [List.mem_range]
  exact ⟨fun h => ⟨⟨r,h⟩,Finset.mem_univ _,rfl⟩,by rintro ⟨i,_,rfl⟩; exact i.isLt⟩

namespace Encoding
variable {V : Type*} {G : SimpleGraph V}
variable (E : Encoding pool typ pins u) (C : Ring G n) (w : V → V → ℕ)

def a (i : ℕ) :=
  if h : i < u.order.length then E.weight C w ⟨i,h⟩ (nxt ⟨i,h⟩) else 0

def units (i : ℕ) :=
  if h : i < u.order.length then 2*E.span ⟨i,h⟩ (nxt ⟨i,h⟩) - E.a C w i else 0

theorem gap_bounds (hw : Weights w) (size : 2 ≤ u.order.length)
    (hi : i < u.order.length) : 1 ≤ E.a C w i ∧ E.units C w i ≤ E.a C w i := by
  let t : Fin u.order.length := ⟨i,hi⟩
  have ne : t ≠ nxt t := by
    intro eq
    have := congrArg Fin.val eq
    rw [val_nxt] at this
    split at this <;> omega
  have pos : 0 < E.span t (nxt t) := dist_pos E.rev (E.slot_inj.ne ne)
  have := E.weight_bounds C w hw t (nxt t)
  rw [units,dif_pos hi,a,dif_pos hi]
  change 1 ≤ E.weight C w t (nxt t) ∧ 2*E.span t (nxt t) - E.weight C w t (nxt t) ≤ E.weight C w t (nxt t)
  omega

theorem twice_step (hw : Weights w) (i : Fin u.order.length) :
    E.a C w i.val + E.units C w i.val = 2 * E.span i (nxt i) := by
  rw [units,dif_pos i.isLt,a,dif_pos i.isLt]
  exact Nat.add_sub_of_le (E.weight_bounds C w hw i (nxt i)).2

theorem arc_sum {i j : Fin u.order.length} (ne : i ≠ j) :
    ((window u.order.length i.val j.val).map (E.a C w)).sum = E.weight C w i j := by
  rw [list_fin_sum _ (arcSet i j) _ (window_nodup ..) (window_iff ne)]
  simp only [a,dif_pos (Fin.isLt _),Fin.eta]
  exact telescope (E.weight C w) (E.weight_self C w) (E.weight_concat C w) i j

theorem doubled_sum (hw : Weights w) {i j : Fin u.order.length} (ne : i ≠ j) :
    ((window u.order.length i.val j.val).map (E.a C w)).sum +
    ((window u.order.length i.val j.val).map (E.units C w)).sum = 2 * E.span i j := by
  rw [list_fin_sum _ (arcSet i j) _ (window_nodup ..) (window_iff ne),
      list_fin_sum _ (arcSet i j) _ (window_nodup ..) (window_iff ne),← Finset.sum_add_distrib]
  simp_rw [E.twice_step C w hw]
  rw [← Finset.mul_sum]
  exact congrArg (2*·) (telescope E.span (fun _ => dist_self ..) E.span_concat i j)

theorem whole (hw : Weights w) (size : 2 ≤ u.order.length) :
    ((List.range u.order.length).map (E.a C w)).sum = C.mass w ∧
    C.mass w + ((List.range u.order.length).map (E.units C w)).sum = 2*n := by
  let i : Fin u.order.length := ⟨0,by omega⟩
  let j : Fin u.order.length := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  rw [all_sum,all_sum]
  have a_sum : (∑ x : Fin u.order.length, E.a C w x.val) = C.mass w := by
    simp only [a,dif_pos (Fin.isLt _),Fin.eta]
    exact (total_arc (E.weight C w) (E.weight_self C w) (E.weight_concat C w) ne).trans
      (E.weight_compl C w ne)
  refine ⟨a_sum,?_⟩
  rw [← a_sum,← Finset.sum_add_distrib]
  simp_rw [E.twice_step C w hw]
  rw [← Finset.mul_sum,total_arc E.span (fun _ => dist_self ..) E.span_concat ne]
  exact congrArg (2*·) (dist_add E.rev (E.slot_inj.ne ne))

end Encoding
end Hobbs.RimWord
end FileWWindow

-- Hobbs.R2.WLayout
section FileWLayout
/-! Reading a display from the actual rim. A projection may omit any
number of bridges. Equivalence of full words preserves the entire bill. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word}

abbrev Bridge (C : Ring G n) := Ring.Passage C ⊕ C.off.ConnectedComponent

namespace Bridge

def owner : Bridge C → C.off.ConnectedComponent
  | .inl P => P.owner
  | .inr t => t

def pool (M R : Finset (Ring.Passage C)) (B : Finset C.off.ConnectedComponent) :=
  (M ∪ R).disjSum B

def typ (M : Finset (Ring.Passage C)) : Bridge C → ℕ
  | .inl P => if P ∈ M then 2 else 1
  | .inr t => (C.attachments t).card

def pins (b : Bridge C) := C.attachments (owner b)

@[simp] theorem mem_left {P : Ring.Passage C} :
    Sum.inl P ∈ pool M R B ↔ P ∈ M ∪ R := by simp [pool]
@[simp] theorem mem_right {t : C.off.ConnectedComponent} :
    Sum.inr t ∈ pool M R B ↔ t ∈ B := by simp [pool]

variable (D : C.Display w p M R B)
include D

theorem injective : Set.InjOn owner (↑(pool M R B) : Set (Bridge C)) := by
  rintro (P|t) hx (Q|s) hy eq <;> simp only [Finset.mem_coe,mem_left,mem_right] at hx hy
  · exact congrArg Sum.inl (D.unique hx hy eq)
  · exact (D.separate P hx ((show P.owner = s from eq).symm ▸ hy)).elim
  · exact (D.separate Q hy ((show t = Q.owner from eq) ▸ hx)).elim
  · exact congrArg Sum.inr eq

theorem info (j) (hj : j ∈ pool M R B) :
    (1 ≤ typ M j ∧ typ M j ≤ 4) ∧ (pins j).card = degree (typ M j) := by
  cases j with
  | inl P =>
    have card := (D.eligible P (mem_left.mp hj)).1
    simp only [typ,pins,owner,card,degree]
    split <;> decide
  | inr t =>
    have card := (D.multi t (mem_right.mp hj)).1
    simp only [typ,pins,owner,degree]
    omega

theorem separate (i) (hi : i ∈ pool M R B) (j) (hj : j ∈ pool M R B)
    (a) (ai : a ∈ pins i) (aj : a ∈ pins j) : i = j :=
  injective D hi hj (ConnectedComponent.eq_of_common_vertex
    (Ring.mem_attachments.mp ai) (Ring.mem_attachments.mp aj))

end Bridge

abbrev Layout (C : Ring G n) (M R : Finset (Ring.Passage C))
    (B : Finset C.off.ConnectedComponent) (z : Word) :=
  Encoding (Bridge.pool M R B) (Bridge.typ M) Bridge.pins z

theorem display_layout (D : C.Display w p M R B) :
    ∃ z, ∃ E : Layout C M R B z, E.Full :=
  encode _ _ _ (Bridge.separate D)

namespace Encoding
variable (E : Layout C M R B z)

include E in
theorem valid (D : C.Display w p M R B) : Legal z :=
  E.legal (Bridge.info D)

def tag (i : Fin z.order.length) : Fin z.kinds.length :=
  ⟨z.order.get i,E.bounded _ (List.get_mem ..)⟩

theorem pin (i : Fin z.order.length) :
    E.slot i ∈ C.attachments (Bridge.owner (E.idx (E.tag i))) :=
  (E.attached (E.tag i) (E.slot i)).mp (E.lookup i)

def e (w : V → V → ℕ) (i j : ℕ) : ℕ :=
  if hi : i < z.order.length then
    if hj : j < z.order.length then
      if z.order[i] = z.order[j] then
        match E.idx (E.tag ⟨i,hi⟩) with
        | .inl P => P.wt w
        | .inr _ => C.offDist w (E.slot ⟨i,hi⟩) (E.slot ⟨j,hj⟩)
      else 0
    else 0
  else 0

def y (w : V → V → ℕ) (g : ℕ) : ℕ :=
  if hg : g < z.kinds.length then
    match E.idx ⟨g,hg⟩ with
    | .inl P => if P ∈ M then 0 else 2*gap P.a P.b
    | .inr t => C.minTour w t
  else 0

theorem e_at (i j : Fin z.order.length) (eq : E.tag i = E.tag j) :
    E.e w i.val j.val = match E.idx (E.tag i) with
      | .inl P => P.wt w
      | .inr _ => C.offDist w (E.slot i) (E.slot j) := by
  rw [e,dif_pos i.isLt,dif_pos j.isLt,if_pos (show z.order[i.val] = z.order[j.val]
    from congrArg Fin.val eq)]

theorem e_symm (hw : Weights w) (i j : ℕ) : E.e w i j = E.e w j i := by
  by_cases hi : i < z.order.length
  · by_cases hj : j < z.order.length
    · by_cases same : E.tag ⟨i,hi⟩ = E.tag ⟨j,hj⟩
      · rw [E.e_at _ _ same,E.e_at _ _ same.symm,← same]
        have a := E.pin ⟨i,hi⟩
        have b := E.pin ⟨j,hj⟩
        rw [← same] at b
        obtain ⟨x,hx⟩ := (Bridge.owner (E.idx (E.tag ⟨i,hi⟩))).nonempty_supp
        rw [Ring.attachments_eq hx] at a b
        cases E.idx (E.tag ⟨i,hi⟩)
        · rfl
        · exact Ring.offDist_symm hw a b
      · have neq : z.order[i] ≠ z.order[j] := fun h => same (Fin.ext h)
        simp [e,hi,hj,neq,Ne.symm neq]
    · simp [e,hi,hj]
  · by_cases hj : j < z.order.length <;> simp [e,hi,hj]

end Encoding
end
end Hobbs.RimWord
end FileWLayout

-- Hobbs.R2.RSlots
section FileRSlots
/-! Positions carrying one label in the word, and their realization as
the actual attachment set of a multiport bridge. -/
open SimpleGraph
namespace Hobbs.RimWord
namespace Model
open Hobbs.Expressions
variable {z : Word} {i g : ℕ}

theorem mem_slots : i ∈ slots z g ↔ i < z.order.length ∧ idx z i = g := by
  simp [slots]

theorem slots_nodup (z : Word) (g : ℕ) : (slots z g).Nodup :=
  List.nodup_range.filter _

theorem slots_count (h : Legal z) (hg : g < z.kinds.length) :
    (slots z g).length = degree (z.kind g) := by
  have eq : (List.range z.order.length).map (idx z) = z.order := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [idx,name_eq hj]
  rw [← h.count _ hg,List.count_eq_length_filter,← eq,List.filter_map,List.length_map]
  rfl

def Checks (x : ℕ → ℤ) (r : Group) : Prop := Satisfied x r.1 ∧ Covers x r.2

theorem checks_empty (x : ℕ → ℤ) : Checks x empty := by
  simp [Checks,empty,Satisfied,Covers]

theorem check_one {x : ℕ → ℤ} {a : Expr} (h : a.eval x ≤ 0) : Satisfied x [a] := by
  intro b hb
  rwa [List.mem_singleton.mp hb]

theorem check_none (x : ℕ → ℤ) : Covers x [[]] := by simp [Covers,Satisfied]

end Model

open scoped Classical
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word}

namespace Encoding
variable (E : Layout C M R B z)
variable {g : Fin z.kinds.length} {i j : Fin z.order.length}
variable {t : C.off.ConnectedComponent}

theorem tag_val (i : Fin z.order.length) : (E.tag i).val = Model.idx z i.val := by
  rw [Model.idx,name_eq i.isLt]
  rfl

theorem multi_kind (high : 3 ≤ z.kind g.val) :
    ∃ t : C.off.ConnectedComponent, E.idx g = .inr t ∧
      t ∈ B ∧ (C.attachments t).card = z.kind g.val := by
  have mem := E.inside g
  have eq := E.kind g
  cases id : E.idx g with
  | inl P =>
    rw [id,Bridge.typ] at eq
    split at eq <;> omega
  | inr t =>
    rw [id] at eq mem
    exact ⟨t,rfl,Bridge.mem_right.mp mem,eq⟩

theorem multi_pin (id : E.idx g = .inr t) (a : E.tag i = g) :
    E.slot i ∈ C.attachments t := by
  have h := E.pin i
  rw [a,id] at h
  exact h

theorem multi_value (id : E.idx g = .inr t) (a : E.tag i = g) (b : E.tag j = g)
    (w : V → V → ℕ) :
    E.e w i.val j.val = C.offDist w (E.slot i) (E.slot j) := by
  rw [E.e_at _ _ (a.trans b.symm),a,id]

theorem multi_cost (id : E.idx g = .inr t) (w : V → V → ℕ) :
    E.y w g.val = C.minTour w t := by
  rw [y,dif_pos g.isLt,id]

end Encoding
end
end Hobbs.RimWord
end FileRSlots

-- Hobbs.R2.HNumeric
section FileHNumeric
namespace Hobbs.Expressions

theorem sat_cons {x : ℕ → ℤ} {a : Expr} {L : Clause} :
    Satisfied x (a::L) ↔ a.eval x ≤ 0 ∧ Satisfied x L := by
  simp [Satisfied]

theorem sat_nil (x : ℕ → ℤ) : Satisfied x [] := by simp [Satisfied]

theorem val_plus (x : ℕ → ℤ) (a b : Expr) : (a+b).eval x = a.eval x + b.eval x := rfl
theorem val_sub (x : ℕ → ℤ) (a b : Expr) : (a-b).eval x = a.eval x - b.eval x := rfl
theorem val_neg (x : ℕ → ℤ) (a : Expr) : (-a).eval x = -a.eval x := rfl
theorem val_scale (x : ℕ → ℤ) (k : ℕ) (a : Expr) : (a.scale k).eval x = (k:ℤ)*a.eval x := rfl
theorem val_1 (x : ℕ → ℤ) : Expr.eval x 1 = 1 := rfl
theorem val_2 (x : ℕ → ℤ) : Expr.eval x 2 = 2 := rfl
theorem val_4 (x : ℕ → ℤ) : Expr.eval x 4 = 4 := rfl
end Hobbs.Expressions

open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Encoding
variable (E : Layout C M R B z)
variable [Fintype V] [DecidableRel G.Adj]
variable (H : C.RimRules w p)
variable (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))

omit [Fintype V] [DecidableRel G.Adj] in
include r in
theorem read_arc {i j : Fin z.order.length} (ne : i ≠ j) :
    (Model.arc z i.val j.val).eval x = (E.weight C w i j : ℤ) := by
  rw [r.arc_eq i.isLt j.isLt]
  exact congrArg Nat.cast (E.arc_sum C w ne)

omit [Fintype V] [DecidableRel G.Adj] in
include r in
theorem read_twice (hw : Weights w) {i j : Fin z.order.length} (ne : i ≠ j) :
    (Model.twice z i.val j.val).eval x = ((2 * E.span i j : ℕ) : ℤ) := by
  rw [r.twice_eq i.isLt j.isLt]
  exact congrArg Nat.cast (E.doubled_sum C w hw ne)

omit [Fintype V] [DecidableRel G.Adj] in
include r in
theorem read_circ (hw : Weights w) (size : 2 ≤ z.order.length) :
    (Model.circ z).eval x = (C.mass w : ℤ) := by
  rw [r.circ_eq]
  exact congrArg Nat.cast (E.whole C w hw size).1

include H r
theorem rim_rule (size : 2 ≤ z.order.length) (lo : 4 ≤ p) (long : 2*p < C.mass w)
    (flag : Bool) : Model.Checks x (Model.system z flag .rim) := by
  refine ⟨?_,Model.check_none _⟩
  have := H.cap
  simp only [Model.system,sat_cons,sat_nil,and_true,val_sub,val_plus,val_1,val_4,val_scale,r.pval_eq,
    E.read_circ r H.hw size]
  repeat' first | constructor | omega

theorem slot_rule (size : 2 ≤ z.order.length) (flag : Bool) (i : ℕ) :
    Model.Checks x (Model.system z flag (.slot i)) := by
  rw [Model.system]
  split
  · rename_i hi
    have := E.gap_bounds C w H.hw size hi
    refine ⟨?_,Model.check_none _⟩
    simp only [sat_cons,sat_nil,and_true,val_sub,val_1,val_neg,r.aval i hi,r.uval i hi]
    repeat' first | constructor | omega
  · exact Model.checks_empty _

theorem allowed_cycle (size : 2 ≤ z.order.length) (v : Expr) {m} (Y : Ring G m)
    (mass : v.eval x = (Y.mass w : ℤ)) : Model.Checks x (Model.allowed z v) := by
  have low := H.hg Y
  have up := H.long Y
  simp only [Model.Checks,Model.allowed,sat_cons,sat_nil,and_true,Covers,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · simp only [val_sub,val_plus,val_1,r.pval_eq,E.read_circ r H.hw size,mass]
    repeat' first | constructor | omega
  · by_cases short : Y.mass w ≤ 2*p
    · have := H.first Y short
      refine ⟨_,Or.inl rfl,Model.check_one ?_⟩
      simp only [val_sub,val_scale,val_plus,val_1,r.pval_eq,mass]
      repeat' first | constructor | omega
    · refine ⟨_,Or.inr rfl,Model.check_one ?_⟩
      simp only [val_sub,val_scale,val_plus,val_1,r.pval_eq,mass]
      repeat' first | constructor | omega
end Encoding
end
end Hobbs.RimWord
end FileHNumeric

-- Hobbs.R2.WRoute
section FileWRoute
/-! Realizing a prescribed pair of ports within one bridge. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word}

namespace Encoding
variable (E : Layout C M R B z)

theorem pair_ends (D : C.Display w p M R B) (i j : Fin z.order.length) (ne : i ≠ j)
    (eq : E.tag i = E.tag j) {P : Ring.Passage C} (id : E.idx (E.tag i) = .inl P) :
    (E.slot i = P.a ∧ E.slot j = P.b) ∨ (E.slot i = P.b ∧ E.slot j = P.a) := by
  have mem := E.inside (E.tag i)
  have a := E.pin i
  have b := E.pin j
  rw [← eq] at b
  rw [id] at mem a b
  have card := (D.eligible P (Bridge.mem_left.mp mem)).1
  have both : ({P.a,P.b} : Finset (Fin n)) = C.attachments P.owner := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair P.ne,card])
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact P.at_left
    · rw [Finset.mem_singleton.mp m]
      exact P.at_right
  change E.slot i ∈ C.attachments P.owner at a
  change E.slot j ∈ C.attachments P.owner at b
  simp only [← both,Finset.mem_insert,Finset.mem_singleton] at a b
  have ab := E.slot_inj.ne ne
  rcases a with a|a <;> rcases b with b|b
  · exact (ab (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (ab (a.trans b.symm)).elim

theorem route_exists (D : C.Display w p M R B) (hw : Weights w)
    (i j : Fin z.order.length) (ne : i ≠ j) (eq : E.tag i = E.tag j) :
    ∃ P : C.off.Walk (C.v (E.slot i)) (C.v (E.slot j)),
      P.IsPath ∧ route w P = E.e w i.val j.val := by
  rw [E.e_at _ _ eq]
  cases id : E.idx (E.tag i) with
  | inl P =>
    change ∃ Q : C.off.Walk _ _, Q.IsPath ∧ route w Q = P.wt w
    rcases E.pair_ends D i j ne eq id with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact ⟨P.walk,P.simple,rfl⟩
    · exact ⟨P.walk.reverse,P.simple.reverse,route_reverse hw P.walk⟩
  | inr t =>
    have a := E.pin i
    have b := E.pin j
    rw [← eq] at b
    obtain ⟨x,hx⟩ := (Bridge.owner (E.idx (E.tag i))).nonempty_supp
    rw [Ring.attachments_eq hx] at a b
    exact Ring.offDist_path w a b

theorem separate (D : C.Display w p M R B) (i j : Fin z.order.length)
    (ne : E.tag i ≠ E.tag j) : ¬ C.off.Reachable (C.v (E.slot i)) (C.v (E.slot j)) := by
  intro reach
  have a := Ring.mem_attachments.mp (E.pin i)
  have b := Ring.mem_attachments.mp (E.pin j)
  have eq : Bridge.owner (E.idx (E.tag i)) = Bridge.owner (E.idx (E.tag j)) :=
    ((ConnectedComponent.mem_supp_iff _ _).mp a).symm.trans
      ((ConnectedComponent.sound reach).trans ((ConnectedComponent.mem_supp_iff _ _).mp b))
  exact ne (E.inj (Bridge.injective D (E.inside _) (E.inside _) eq))

end Encoding
end
end Hobbs.RimWord
end FileWRoute

-- Hobbs.R2.HLeg
section FileHLeg
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Encoding
variable (E : Layout C M R B z)
variable [Fintype V] [DecidableRel G.Adj]
variable (H : C.RimRules w p)
variable (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))

variable (D : C.Display w p M R B)

omit [Fintype V] [DecidableRel G.Adj] in
theorem from_link {i j : ℕ} (ok : Model.linked z i j = true) :
    ∃ a b : Fin z.order.length, i = a.val ∧ j = b.val ∧ a ≠ b ∧ E.tag a = E.tag b := by
  simp only [Model.linked,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨hi,hj⟩,ne⟩,eq⟩ := ok
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,rfl,rfl,fun e => ne (congrArg Fin.val e),
    Fin.ext (by rw [E.tag_val,E.tag_val]; exact eq)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem two_end {i j : Fin z.order.length} {P : Ring.Passage C}
    (D : C.Display w p M R B) (ne : i ≠ j) (eq : E.tag i = E.tag j)
    (id : E.idx (E.tag i) = .inl P) :
    (E.weight C w i j = P.span w ∧ E.weight C w j i = C.arc w P.b P.a ∧
      E.span i j = gap P.a P.b) ∨
    (E.weight C w j i = P.span w ∧ E.weight C w i j = C.arc w P.b P.a ∧
      E.span j i = gap P.a P.b) := by
  rcases E.pair_ends D i j ne eq id with ⟨a,b⟩|⟨a,b⟩ <;>
    cases hr : E.rev <;> simp [weight,span,dist,hr,a,b,Ring.Passage.span]

include H D in
theorem through_pair {i j : Fin z.order.length} (ne : i ≠ j) (eq : E.tag i = E.tag j) :
    1 ≤ E.e w i.val j.val ∧
    ∃ m, ∃ Y : Ring G m, Y.mass w = E.e w i.val j.val + E.weight C w i j := by
  obtain ⟨P,s,l⟩ := E.route_exists D H.hw i j ne eq
  have diff := E.slot_inj.ne ne
  have len : 0 < P.length := by
    by_contra! h
    have e : C.v (E.slot i) = C.v (E.slot j) := by
      simpa using
        (show P.getVert 0 = P.getVert P.length by rw [show P.length = 0 by omega])
    exact diff (C.inj e)
  have lb := (route_bounds H.hw P).1
  obtain ⟨⟨A,ha⟩,⟨B',hb⟩⟩ := Ring.off_cycles H.sub H.hw diff P s le_rfl
  rw [← l,weight]
  refine ⟨by omega,?_⟩
  split
  · exact ⟨_,B',hb⟩
  · exact ⟨_,A,ha⟩

include H r D
theorem alt_rule (size : 2 ≤ z.order.length) (flag : Bool) (i j : ℕ) :
    Model.Checks x (Model.system z flag (.alt i j)) := by
  rw [Model.system]
  split
  · rename_i h
    obtain ⟨a,b,rfl,rfl,ne,eq⟩ := E.from_link h
    obtain ⟨_,_,Y,m⟩ := E.through_pair H D ne eq
    apply E.allowed_cycle H r size _ Y
    rw [val_plus,r.eval _ _ a.isLt b.isLt (Fin.val_ne_of_ne ne),E.read_arc r ne,m,Int.natCast_add]
  · exact Model.checks_empty _

theorem leg_rule (flag : Bool) (i j : ℕ) :
    Model.Checks x (Model.system z flag (.leg i j)) := by
  rw [Model.system]
  by_cases ok : Model.linked z i j = true
  · rw [if_pos ok]
    obtain ⟨a,b,rfl,rfl,ne,eq⟩ := E.from_link ok
    have v := r.eval _ _ a.isLt b.isLt (Fin.val_ne_of_ne ne)
    have u := r.eval _ _ b.isLt a.isLt (Fin.val_ne_of_ne ne.symm)
    rw [E.e_symm H.hw b.val a.val] at u
    have l := E.read_arc r ne
    have m := E.read_arc r ne.symm
    have t := E.read_twice r H.hw ne
    have s := E.read_twice r H.hw ne.symm
    obtain ⟨pos,_,A,mA⟩ := E.through_pair H D ne eq
    obtain ⟨_,_,B',mB⟩ := E.through_pair H D ne.symm eq.symm
    rw [E.e_symm H.hw b.val a.val] at mB
    have total := E.weight_compl C w ne
    have lA := H.hg A
    have lB := H.hg B'
    have uA := H.long A
    have uB := H.long B'
    have pre : Satisfied x [1-Model.e z a.val b.val,
        Model.e z a.val b.val-Model.arc z a.val b.val,
        Model.e z a.val b.val-Model.arc z b.val a.val] := by
      simp only [sat_cons,sat_nil,and_true,val_sub,val_1,v,l,m]
      omega
    have ki := E.kind (E.tag a)
    have mem := E.inside (E.tag a)
    rw [E.tag_val] at ki
    cases id : E.idx (E.tag a) with
    | inr t' =>
      rw [id] at ki mem
      have c := (D.multi t' (Bridge.mem_right.mp mem)).1
      change (C.attachments t').card = _ at ki
      rcases c with h|h <;> rw [← ki,h] <;> exact ⟨pre,Model.check_none _⟩
    | inl P =>
      rw [id] at ki mem
      have mem' := Bridge.mem_left.mp mem
      have hP := D.eligible P mem'
      have ev := E.e_at (w := w) a b eq
      rw [id] at ev
      change E.e w a.val b.val = P.wt w at ev
      have cls := P.classify H.sub H.hw H.hg H.cap H.four H.first hP.2.1 hP.2.2
      have ends := E.two_end D ne eq id
      rw [Bridge.typ] at ki
      by_cases mark : P ∈ M
      · rw [if_pos mark] at ki
        rw [← ki]
        have both := D.kindM P mark
        refine ⟨?_,Model.check_none _⟩
        simp only [List.cons_append,List.nil_append,sat_cons,sat_nil,and_true,val_scale,val_plus,
          val_sub,val_1,r.pval_eq,l,m,v]
        omega
      · rw [if_neg mark] at ki
        rw [← ki]
        have far := D.kindR P ((Finset.mem_union.mp mem').resolve_left mark)
        have fee : (Model.y z (E.tag a).val).eval x = ((2*gap P.a P.b : ℕ):ℤ) := by
          rw [r.yval _ (E.tag a).isLt,y,dif_pos (E.tag a).isLt,id]
          simp [mark]
        have fee' := fee
        rw [eq,E.tag_val] at fee'
        rw [E.tag_val] at fee
        constructor
        · simp only [List.cons_append,List.nil_append,sat_cons,sat_nil,and_true,val_scale,val_plus,
            val_sub,val_1,r.pval_eq,l,m,v]
          omega
        · rcases ends with h|h
          · refine ⟨_,List.mem_cons_self,?_⟩
            simp only [Model.side,sat_cons,sat_nil,and_true,val_scale,val_plus,val_sub,val_1,
              r.pval_eq,v,l,m,fee,t]
            omega
          · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
            simp only [Model.side,sat_cons,sat_nil,and_true,val_scale,val_plus,val_sub,val_1,
              r.pval_eq,u,l,m,fee',s]
            omega
  · rw [if_neg ok]
    exact Model.checks_empty _

end Encoding
end
end Hobbs.RimWord
end FileHLeg

-- Hobbs.R2.HOutside
section FileHOutside
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Encoding
variable (E : Layout C M R B z)
variable [Fintype V] [DecidableRel G.Adj]
variable (H : C.RimRules w p)
variable (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))

variable (D : C.Display w p M R B)

omit [Fintype V] [DecidableRel G.Adj] in
theorem pair_indices (D : C.Display w p M R B) (g : Fin z.kinds.length)
    (low : z.kind g.val ≤ 2) :
    ∃ a b : Fin z.order.length, Model.slots z g.val = [a.val,b.val] ∧
      a ≠ b ∧ E.tag a = g ∧ E.tag b = g := by
  have len := Model.slots_count (E.valid D) g.isLt
  rw [degree,max_eq_left low] at len
  obtain ⟨i,j,ij⟩ : ∃ i j, Model.slots z g.val = [i,j] := by
    cases h : Model.slots z g.val with
    | nil => simp [h] at len
    | cons i L =>
      cases L with
      | nil => simp [h] at len
      | cons j L =>
        simp [h] at len
        subst L
        exact ⟨i,j,rfl⟩
  have a := Model.mem_slots.mp (show i ∈ Model.slots z g.val by simp [ij])
  have b := Model.mem_slots.mp (show j ∈ Model.slots z g.val by simp [ij])
  have nd := Model.slots_nodup z g.val
  simp [ij] at nd
  exact ⟨⟨i,a.1⟩,⟨j,b.1⟩,ij,fun h => nd (congrArg Fin.val h),
    Fin.ext ((E.tag_val _).trans a.2), Fin.ext ((E.tag_val _).trans b.2)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem red (D : C.Display w p M R B) {g : Fin z.kinds.length} (tg : z.kind g.val = 1) :
    ∃ P : Ring.Passage C, E.idx g = .inl P ∧ P ∈ R ∧ P.IsR w p := by
  have kind := (E.kind g).trans tg
  have mem := E.inside g
  cases id : E.idx g with
  | inl P =>
    rw [id] at mem kind
    have m := Bridge.mem_left.mp mem
    have hr : P ∈ R := (Finset.mem_union.mp m).resolve_left (by
      intro h
      simp [Bridge.typ,h] at kind)
    have q := (D.eligible _ m).2
    exact ⟨P,rfl,hr,q.1,q.2,.inr (D.kindR _ hr)⟩
  | inr t =>
    rw [id] at mem kind
    have card := (D.multi _ (Bridge.mem_right.mp mem)).1
    change (C.attachments t).card = 1 at kind
    omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem between_pins {a b c : Fin z.order.length} (ab : a ≠ b) (ac : a ≠ c)
    (h : c.val ∈ Model.span z a.val b.val) :
    (E.rev = false → E.slot c ∈ arcSet (E.slot a) (E.slot b)) ∧
    (E.rev = true → E.slot c ∈ arcSet (E.slot b) (E.slot a)) := by
  obtain ⟨t,ht,eq⟩ := (window_iff ab c.val).mp h
  have e : t = c := Fin.ext eq
  subst t
  have lt := E.ordered_lt (mem_arcSet.mp ht)
  constructor
  · intro f
    simpa [dist,f,mem_arcSet] using lt
  · intro f
    simp only [dist,f,↓reduceIte] at lt
    have ba := gap_add (E.slot_inj.ne ab)
    have ca := gap_add (E.slot_inj.ne ac)
    have add := gap_concat (show gap (E.slot a) (E.slot b) ≤ gap (E.slot a) (E.slot c) by omega)
    have pos := gap_pos (E.slot_inj.ne ac.symm)
    rw [mem_arcSet]
    omega

include H D in
theorem larger {a b : Fin z.order.length} {g : Fin z.kinds.length}
    (ne : a ≠ b) (same : E.tag a = E.tag b) (ka : z.kind (E.tag a).val = 1)
    (diff : g ≠ E.tag a) (kg : z.kind g.val = 1)
    (all : ∀ i ∈ Model.slots z g.val, i ∈ Model.span z a.val b.val) :
    E.weight C w b a < E.weight C w a b := by
  obtain ⟨P,id,hp,yp⟩ := E.red D ka
  obtain ⟨Q,iq,hq,yq⟩ := E.red D kg
  have neq : P ≠ Q := by
    rintro rfl
    exact diff (E.inj (iq.trans id.symm))
  have no := Ring.Passage.representative_side H.hw yp yq (D.maximal _ hp _ hq neq)
  have small := (P.classify H.sub H.hw H.hg H.cap H.four H.first yp.1 yp.2.1).2.2.2.1
  have large := D.kindR _ hp
  unfold Ring.Passage.span at small
  have lt : C.arc w P.a P.b < C.arc w P.b P.a := by omega
  obtain ⟨u,v,pair,uv,ug,vg⟩ := E.pair_indices D g (by omega)
  have au : a ≠ u := fun e => diff (ug.symm.trans (congrArg E.tag e.symm))
  have av : a ≠ v := fun e => diff (vg.symm.trans (congrArg E.tag e.symm))
  have hu := E.between_pins ne au (all u.val (by simp [pair]))
  have hv := E.between_pins ne av (all v.val (by simp [pair]))
  have ends := E.pair_ends D u v uv (ug.trans vg.symm) (ug ▸ iq : E.idx (E.tag u) = .inl Q)
  have bad : ¬ (E.slot u ∈ arcSet P.a P.b ∧ E.slot v ∈ arcSet P.a P.b) := by
    rcases ends with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j]
    · exact no
    · exact fun h => no h.symm
  rcases E.pair_ends D a b ne same id with ⟨i,j⟩|⟨i,j⟩
  · cases hr : E.rev
    · have q := And.intro (hu.1 hr) (hv.1 hr)
      rw [i,j] at q
      exact (bad q).elim
    · simpa [weight,hr,i,j] using lt
  · cases hr : E.rev
    · simpa [weight,hr,i,j] using lt
    · have q := And.intro (hu.2 hr) (hv.2 hr)
      rw [i,j] at q
      exact (bad q).elim

include H r D in
theorem outside_rule (flag : Bool) (i j g : ℕ) :
    Model.Checks x (Model.system z flag (.outside i j g)) := by
  rw [Model.system]
  split
  · rename_i h
    simp only [Model.inside,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne,
      List.all_eq_true,List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨link,ka⟩,hg⟩,diff⟩,kg⟩,all⟩ := h
    obtain ⟨a,b,rfl,rfl,ne,eq⟩ := E.from_link link
    have lt := E.larger H D (g := ⟨g,hg⟩) ne eq (by rw [E.tag_val]; exact ka)
      (fun e => diff (by rw [← E.tag_val]; exact congrArg Fin.val e)) kg all
    refine ⟨Model.check_one ?_,Model.check_none _⟩
    rw [val_plus,val_1,val_sub,E.read_arc r ne.symm,E.read_arc r ne]
    omega
  · exact Model.checks_empty _

end Encoding
end
end Hobbs.RimWord
end FileHOutside

-- Hobbs.R2.WReduction
section FileWReduction
/-! Transfer from wordwise estimates to a full graph display. False
flags may only use the necessary conditions of a projected display. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word}

def Bill (w : V → V → ℕ) (p : ℕ) (M R : Finset (Ring.Passage C))
    (B : Finset C.off.ConnectedComponent) :=
  (p+2) + (∑ P ∈ M, P.mFee w p) + (∑ P ∈ R, P.rFee w) +
    (∑ t ∈ B, C.multiFee w p t) ≤ 4*n

theorem Legal.size (h : Legal z) (nz : z.kinds ≠ []) : 2 ≤ z.order.length := by
  have b := List.length_pos_of_ne_nil nz
  have eq := h.count 0 b
  have c : z.order.count 0 ≤ z.order.length := List.count_le_length
  unfold degree at eq
  omega

def CellBound (C : Ring G n) (w : V → V → ℕ) (p : ℕ) (rows : List (Word × Bool)) : Prop :=
  ∀ (M R : Finset (Ring.Passage C)) (B : Finset C.off.ConnectedComponent),
  C.Display w p M R B →
    ∀ z flag, (z,flag) ∈ rows → 2 ≤ z.order.length →
      ∀ E : Layout C M R B z, (flag = true → E.Full ∧ ¬ Bill w p M R B) → False

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem row_nonempty (z : Word) (flag : Bool) (m : (z,flag) ∈ table) : z.kinds ≠ [] := by
  have checked : table.all (fun t => !t.1.kinds.isEmpty) = true := by decide +kernel
  simpa using List.all_eq_true.mp checked _ m

theorem display_of_layouts [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
    (represent : ∀ {u : Word} (ok : Word → Prop),
      (∀ {u v}, Projection u v → ok u → ok v) →
      (∀ v, (v,false) ∈ table → ¬ok v) →
      Legal u → u.kinds ≠ [] → ok u →
      ∃ v, (v,true) ∈ table ∧ EquivOrder u v)
    (cells : CellBound C w p table) : C.DisplayBound w p := by
  intro M R B D
  by_cases empty : M = ∅ ∧ R = ∅ ∧ B = ∅
  · rcases empty with ⟨rfl,rfl,rfl⟩
    simp only [Finset.sum_empty,Nat.add_zero]
    have := H.base_charge
    omega
  obtain ⟨z,E,full⟩ := display_layout D
  have nz : z.kinds ≠ [] := by
    intro nil
    have void (j) (m : j ∈ Bridge.pool M R B) : False := by
      obtain ⟨i,_⟩ := full _ m
      have := i.isLt
      have eq : z.kinds.length = 0 := by simp [nil]
      omega
    exact empty ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun P m =>
        void _ (Bridge.mem_left.mpr (Finset.mem_union_left _ m))),
      Finset.eq_empty_iff_forall_notMem.mpr (fun P m =>
        void _ (Bridge.mem_left.mpr (Finset.mem_union_right _ m))),
      Finset.eq_empty_iff_forall_notMem.mpr (fun t m => void _ (Bridge.mem_right.mpr m))⟩
  have shrink : ∀ {a b}, Projection a b → Nonempty (Layout C M R B a) →
      Nonempty (Layout C M R B b) := by
    rintro a b ⟨A,frame⟩ ⟨L⟩
    obtain ⟨F,_⟩ := L.project frame
    exact ⟨F⟩
  have exc (v) (m : (v,false) ∈ table) : ¬ Nonempty (Layout C M R B v) := by
    rintro ⟨F⟩
    exact cells _ _ _ D v false m ((F.valid D).size (row_nonempty _ _ m))
      F (by simp)
  obtain ⟨v,m,eq⟩ := represent (fun z => Nonempty (Layout C M R B z))
    shrink exc (E.valid D) nz ⟨E⟩
  obtain ⟨F,hf⟩ := E.project_full full eq
  by_contra bad
  exact cells _ _ _ D v true m ((F.valid D).size (row_nonempty _ _ m)) F (fun _ => ⟨hf,bad⟩)

end
end Hobbs.RimWord
end FileWReduction

-- Hobbs.R2.HBill
section FileHBill
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Encoding
variable (E : Layout C M R B z)
variable [Fintype V] [DecidableRel G.Adj]
variable (H : C.RimRules w p)
variable (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))

variable (D : C.Display w p M R B)

def price (M : Finset (Ring.Passage C)) (w : V → V → ℕ) (p : ℕ) : Bridge C → ℕ
  | .inl P => if P ∈ M then P.mFee w p else P.rFee w
  | .inr t => C.multiFee w p t

omit [Fintype V] [DecidableRel G.Adj] in
theorem prices (D : C.Display w p M R B) (full : E.Full) :
    ∑ g : Fin z.kinds.length, price M w p (E.idx g) =
    (∑ P ∈ M, P.mFee w p) + (∑ P ∈ R, P.rFee w) + (∑ t ∈ B, C.multiFee w p t) := by
  have all : (∑ g : Fin z.kinds.length, price M w p (E.idx g)) =
      ∑ u ∈ Bridge.pool M R B, price M w p u := by
    refine Finset.sum_bij (fun i _ => E.idx i) (fun i _ => E.inside i)
      (fun _ _ _ _ h => E.inj h) ?_ (fun _ _ => rfl)
    intro u hu
    obtain ⟨i,eq⟩ := full u hu
    exact ⟨i,Finset.mem_univ _,eq⟩
  rw [all,Bridge.pool,Finset.sum_disjSum,Finset.sum_union D.disjoint]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl (fun P hp => if_pos hp)
  · exact Finset.sum_congr rfl (fun P hp => if_neg (fun h => Finset.disjoint_left.mp D.disjoint h hp))

include H r D
theorem charge_eq (g : Fin z.kinds.length) :
    (Model.charge z g.val).eval x = (price M w p (E.idx g) : ℤ) := by
  have k := E.kind g
  have m := E.inside g
  cases id : E.idx g with
  | inl P =>
    rw [id] at k m
    have mem := Bridge.mem_left.mp m
    have small : z.kind g.val ≤ 2 := by rw [← k,Bridge.typ]; split <;> decide
    obtain ⟨a,b,pair,ne,ag,bg⟩ := E.pair_indices D g small
    have val : (Model.e z a.val b.val).eval x = (P.wt w : ℤ) := by
      rw [r.eval _ _ a.isLt b.isLt (Fin.val_ne_of_ne ne),E.e_at _ _ (ag.trans bg.symm),ag,id]
    have fy := r.yval _ g.isLt
    rw [y,dif_pos g.isLt,id] at fy
    have elig := (D.eligible P mem).2
    have hi := (P.classify H.sub H.hw H.hg H.cap H.four H.first elig.1 elig.2).2.1
    unfold Model.charge
    simp only [pair,← k,Bridge.typ,price,name,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some]
    by_cases mt : P ∈ M
    · simp only [if_pos mt,show (2:ℕ) ≠ 1 by decide,↓reduceIte,val_sub,Model.K,
        val_plus,val_2,r.pval_eq,val_scale,val,Ring.Passage.mFee]
      omega
    · simp only [if_neg mt,↓reduceIte,val_sub,fy,val,Ring.Passage.rFee]
      have := H.gap_charge P
      omega
  | inr t =>
    rw [id] at k m
    have info := D.multi _ (Bridge.mem_right.mp m)
    change (C.attachments t).card = z.kind g.val at k
    have a : z.kind g.val ≠ 1 := by omega
    have b : z.kind g.val ≠ 2 := by omega
    simp only [Model.charge,if_neg a,if_neg b,val_sub,val_scale,Model.K,val_plus,val_2,
      r.pval_eq,r.yval _ g.isLt,E.multi_cost id w,price,Ring.multiFee]
    rw [← k]
    rw [Nat.cast_sub info.2.le,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_comm]
    
theorem charges_eq (full : E.Full) :
    (Expr.sum ((List.range z.kinds.length).map (Model.charge z))).eval x =
      (((∑ P ∈ M, P.mFee w p) + (∑ P ∈ R, P.rFee w) +
        (∑ t ∈ B, C.multiFee w p t) : ℕ) : ℤ) := by
  let f (g : ℕ) := if h : g < z.kinds.length then price M w p (E.idx ⟨g,h⟩) else 0
  have v (i) (hi : i ∈ List.range z.kinds.length) :
      (Model.charge z i).eval x = (f i : ℤ) := by
    have h := List.mem_range.mp hi
    rw [show f i = price M w p (E.idx ⟨i,h⟩) from dif_pos h]
    exact E.charge_eq H r D ⟨i,h⟩
  rw [Model.eval_sum _ v,all_sum,← E.prices D full]
  simp only [f,dif_pos (Fin.isLt _),Fin.eta]

theorem bill_rule (size : 2 ≤ z.order.length) (flag : Bool)
    (bad : flag = true → E.Full ∧ ¬Bill w p M R B) :
    Model.Checks x (Model.system z flag .bill) := by
  rw [Model.system]
  split
  · rename_i yes
    obtain ⟨full,fail⟩ := bad yes
    have sum := (E.whole C w H.hw size).2
    unfold Bill at fail
    refine ⟨Model.check_one ?_,Model.check_none _⟩
    simp only [Model.excess,val_sub,val_1,val_plus,Model.K,val_2,r.pval_eq,val_scale,
      E.read_circ r H.hw size,E.charges_eq H r D full,r.units_eq,Model.all]
    omega
  · exact Model.checks_empty _
end Encoding
end
end Hobbs.RimWord
end FileHBill

-- Hobbs.R2.WPlan
section FileWPlan
/-! Planning the cyclic traversal of two or three disjoint arcs. -/
namespace Hobbs.RimWord.Model
namespace Phase

def ends (arcs : List Pair) := arcs.flatMap (fun q => [q.1,q.2])
def labels (z : Word) (arcs : List Pair) := (ends arcs).map (idx z)
def twiceEach (l : List ℕ) := ∀ x ∈ l, l.count x = 2

variable {z : Word} {arcs : List Pair} {k : ℕ}
structure Good (z : Word) (arcs : List Pair) : Prop where
  length : arcs.length = 2 ∨ arcs.length = 3
  bound : ∀ i ∈ ends arcs, i < z.order.length
  nodup : (ends arcs).Nodup
  counts : twiceEach (labels z arcs)
  cross : ∀ q ∈ arcs, idx z q.1 ≠ idx z q.2
  free : ∀ q ∈ arcs, ∀ i ∈ ends arcs, i ∈ span z q.1 q.2 → i = q.1

theorem good_of_ok (ok : phaseOK z arcs = true) : Good z arcs := by
  simp only [phaseOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨length,bound⟩,nd⟩,counts⟩,each⟩ := ok
  refine ⟨length,bound,nd,counts,fun q m => (each _ m).1,?_⟩
  intro q m i mi mem
  exact ((each _ m).2 i mi).resolve_left (by simp [mem])

structure Step where
  edge : Pair
  flip : Bool

def Step.left (s : Step) := if s.flip then s.edge.2 else s.edge.1
def Step.right (s : Step) := if s.flip then s.edge.1 else s.edge.2

structure Plan (z : Word) (arcs : List Pair) (k : ℕ) where
  large : 2 ≤ k
  leg : Fin k → Step
  reorder : (List.ofFn (fun i => (leg i).edge)).Perm arcs
  follow : ∀ i, idx z (leg i).right = idx z (leg (nxt i)).left
  distinct : Function.Injective (fun i => idx z (leg i).left)

theorem plan2 (x y : Step) (perm : [x.edge,y.edge].Perm arcs)
    (xy : idx z x.right = idx z y.left) (yx : idx z y.right = idx z x.left)
    (ne : idx z x.left ≠ idx z y.left) : ∃ k, Nonempty (Plan z arcs k) := by
  let f (i : Fin 2) := if i = 0 then x else y
  refine ⟨2,⟨⟨le_rfl,f,?_,?_,?_⟩⟩⟩
  · exact perm
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact xy
    · exact yx
  · intro i j eq
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl

theorem plan3 (x y t : Step) (perm : [x.edge,y.edge,t.edge].Perm arcs)
    (xy : idx z x.right = idx z y.left) (yt : idx z y.right = idx z t.left)
    (tx : idx z t.right = idx z x.left)
    (ab : idx z x.left ≠ idx z y.left) (ac : idx z x.left ≠ idx z t.left)
    (bc : idx z y.left ≠ idx z t.left) : ∃ k, Nonempty (Plan z arcs k) := by
  let f (i : Fin 3) := if i = 0 then x else if i = 1 then y else t
  have cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  refine ⟨3,⟨⟨by decide,f,?_,?_,?_⟩⟩⟩
  · exact perm
  · intro i
    rcases cases i with rfl|rfl|rfl
    · exact xy
    · exact yt
    · exact tx
  · intro i j eq
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl
    · rfl
    · exact (ab eq).elim
    · exact (ac eq).elim
    · exact (ab eq.symm).elim
    · rfl
    · exact (bc eq).elim
    · exact (ac eq.symm).elim
    · exact (bc eq.symm).elim
    · rfl

theorem twiceEach.perm {l t : List ℕ} (h : twiceEach l) (e : l.Perm t) : twiceEach t := by
  intro x m
  rw [← e.count_eq]
  exact h _ (e.mem_iff.mpr m)

theorem forced {a b c d e : ℕ} (ab : a ≠ b) (_bc : b ≠ c) (de : d ≠ e)
    (h : twiceEach [a,b,b,c,d,e]) :
    a ≠ c ∧ ((c = d ∧ e = a) ∨ (c = e ∧ d = a)) := by
  have count (r : ℕ) (m : r ∈ [a,b,b,c,d,e]) :=
    show [a,b,b,c,d,e].count r = 2 from h r m
  have db : d ≠ b := by
    have t := count b (by simp)
    intro eq
    simp only [List.count_cons,List.count_nil,beq_iff_eq,eq] at t
    split_ifs at t <;> omega
  have eb : e ≠ b := by
    have t := count b (by simp)
    intro eq
    simp only [List.count_cons,List.count_nil,beq_iff_eq,eq] at t
    split_ifs at t <;> omega
  have td := count d (by simp)
  have te := count e (by simp)
  simp [List.count_cons,db.symm,eb.symm,de,de.symm] at td te
  split_ifs at td te <;> omega

theorem follow3 (x y : Step) (t : Pair) (perm : [x.edge,y.edge,t].Perm arcs)
    (ab : idx z x.left ≠ idx z x.right) (bc : idx z y.left ≠ idx z y.right)
    (de : idx z t.1 ≠ idx z t.2) (xy : idx z x.right = idx z y.left)
    (h : twiceEach [idx z x.left,idx z x.right,idx z y.left,idx z y.right,idx z t.1,idx z t.2]) :
    ∃ k, Nonempty (Plan z arcs k) := by
  rw [xy] at h ab
  obtain ⟨ac,⟨cd,ea⟩|⟨ce,da⟩⟩ := forced ab bc de h
  · exact plan3 x y ⟨t,false⟩ perm xy cd ea ab (cd ▸ ac) (cd ▸ bc)
  · exact plan3 x y ⟨t,true⟩ perm xy ce da ab (ce ▸ ac) (ce ▸ bc)

theorem mate {a b : ℕ} {l : List ℕ} (ab : a ≠ b) (h : twiceEach (a::b::l)) : b ∈ l := by
  have t := h b (by simp)
  by_contra off
  simp [ab,List.count_eq_zero_of_not_mem off] at t

theorem arrange3 {x y t : Pair} (ab : idx z x.1 ≠ idx z x.2)
    (cd : idx z y.1 ≠ idx z y.2) (ef : idx z t.1 ≠ idx z t.2)
    (h : twiceEach [idx z x.1,idx z x.2,idx z y.1,idx z y.2,idx z t.1,idx z t.2]) :
    ∃ k, Nonempty (Plan z [x,y,t] k) := by
  have m := mate ab h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have sw : [x,t,y].Perm [x,y,t] := .cons _ (.swap _ _ _)
  have perm : [idx z x.1,idx z x.2,idx z y.1,idx z y.2,idx z t.1,idx z t.2].Perm
      [idx z x.1,idx z x.2,idx z t.1,idx z t.2,idx z y.1,idx z y.2] :=
    .cons _ (.cons _ (List.perm_append_comm (l₁ := [_,_]) (l₂ := [_,_])))
  rcases m with bc|bd|be|bf
  · exact follow3 ⟨x,false⟩ ⟨y,false⟩ t (.refl _) ab cd ef bc h
  · exact follow3 ⟨x,false⟩ ⟨y,true⟩ t (.refl _) ab cd.symm ef bd
      (h.perm (.cons _ (.cons _ (.swap _ _ _))))
  · exact follow3 ⟨x,false⟩ ⟨t,false⟩ y sw ab ef cd be (h.perm perm)
  · exact follow3 ⟨x,false⟩ ⟨t,true⟩ y sw ab ef.symm cd bf
      ((h.perm perm).perm (.cons _ (.cons _ (.swap _ _ _))))

theorem arrange2 {x y : Pair} (ab : idx z x.1 ≠ idx z x.2) (cd : idx z y.1 ≠ idx z y.2)
    (h : twiceEach [idx z x.1,idx z x.2,idx z y.1,idx z y.2]) :
    ∃ k, Nonempty (Plan z [x,y] k) := by
  have m := mate ab h
  have n : idx z x.1 ∈ [idx z y.1,idx z y.2] := mate ab.symm (h.perm (.swap _ _ _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with bc|bd
  · exact plan2 ⟨x,false⟩ ⟨y,false⟩ (.refl _) bc
      (n.resolve_left (by omega)).symm (by change idx z x.1 ≠ idx z y.1; omega)
  · exact plan2 ⟨x,false⟩ ⟨y,true⟩ (.refl _) bd
      (n.resolve_right (by omega)).symm (by change idx z x.1 ≠ idx z y.2; omega)

theorem Good.arrange (h : Good z arcs) : ∃ k, Nonempty (Plan z arcs k) := by
  have l := h.length
  match arcs with
  | [] => simp at l
  | [_] => simp at l
  | [x,y] => exact arrange2 (h.cross x (by simp)) (h.cross y (by simp)) h.counts
  | [x,y,t] =>
    exact arrange3 (h.cross x (by simp)) (h.cross y (by simp)) (h.cross t (by simp)) h.counts
  | _::_::_::_::_ => simp only [List.length_cons] at l; omega

end Phase
end Hobbs.RimWord.Model
end FileWPlan

-- Hobbs.R2.WPoints
section FileWPoints
/-! Distinct endpoints and ordered disjointness in the word. -/
namespace Hobbs.RimWord.Model.Phase
variable {z : Word} {arcs : List Pair} {k : ℕ}

theorem ends_split (l : List Step) :
    (l.map Step.left ++ l.map Step.right).Perm (ends (l.map Step.edge)) := by
  induction l with
  | nil => exact .nil
  | cons s l ih =>
    have h := List.Perm.cons s.left (List.perm_middle (a := s.right)
      (l₁ := l.map Step.left) (l₂ := l.map Step.right))
    apply h.trans
    have p : [s.left,s.right].Perm [s.edge.1,s.edge.2] := by
      unfold Step.left Step.right
      split
      · exact .swap _ _ _
      · exact .refl _
    exact p.append ih

theorem erase_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | x::l =>
    rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
    exact ⟨by simp,erase_nodup _⟩
termination_by l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

namespace Plan
variable (P : Plan z arcs k)

def edge (i : Fin k) := (P.leg i).edge
def left (i : Fin k) := (P.leg i).left
def right (i : Fin k) := (P.leg i).right
def label (i : Fin k) := idx z (P.left i)

theorem used (i) : P.edge i ∈ arcs :=
  P.reorder.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem split : (List.ofFn P.left ++ List.ofFn P.right).Perm (ends arcs) := by
  have h := ends_split (List.ofFn P.leg)
  rw [List.map_ofFn,List.map_ofFn,List.map_ofFn] at h
  exact h.trans (P.reorder.flatMap_right (fun (q : Pair) => [q.1,q.2]))

theorem left_mem (i) : P.left i ∈ ends arcs :=
  P.split.mem_iff.mp (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem right_mem (i) : P.right i ∈ ends arcs :=
  P.split.mem_iff.mp (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem fst_mem (i) : (P.edge i).1 ∈ ends arcs :=
  List.mem_flatMap.mpr ⟨_,P.used i,by simp⟩

theorem snd_mem (i) : (P.edge i).2 ∈ ends arcs :=
  List.mem_flatMap.mpr ⟨_,P.used i,by simp⟩

theorem tag_right (i) : idx z (P.right (prv i)) = P.label i := by
  have a := P.follow (prv i)
  rw [nxt_prv] at a
  exact a

theorem labels_perm : (List.ofFn P.label).Perm (labels z arcs).eraseDups := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (show Function.Injective P.label
    from P.distinct)) (erase_nodup _)]
  intro l
  rw [List.mem_eraseDups,labels,List.mem_map,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,P.left_mem i,rfl⟩
  · rintro ⟨x,m,rfl⟩
    rcases List.mem_append.mp (P.split.mem_iff.mpr m) with ml|mr
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ml
      exact ⟨i,rfl⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mr
      exact ⟨nxt i,(P.follow i).symm⟩

theorem one_side (i) : (P.left i = (P.edge i).1 ∧ P.right i = (P.edge i).2) ∨
    (P.left i = (P.edge i).2 ∧ P.right i = (P.edge i).1) := by
  unfold left right edge Step.left Step.right
  split <;> simp

variable (h : Good z arcs)

include h in
theorem distinct_ends :
    Function.Injective P.left ∧ Function.Injective P.right ∧ ∀ i j, P.left i ≠ P.right j := by
  obtain ⟨a,b,c⟩ := List.nodup_append'.mp (P.split.nodup_iff.mpr h.nodup)
  exact ⟨List.nodup_ofFn.mp a,List.nodup_ofFn.mp b,fun i j eq =>
    c (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,eq.symm⟩)⟩

include h in
theorem unshared {i j} (ne : i ≠ j) :
    (P.edge i).1 ≠ (P.edge j).1 ∧ (P.edge i).1 ≠ (P.edge j).2 ∧
    (P.edge i).2 ≠ (P.edge j).1 ∧ (P.edge i).2 ≠ (P.edge j).2 := by
  obtain ⟨a,b,c⟩ := P.distinct_ends h
  have d := a.ne ne
  have e := b.ne ne
  have f := c i j
  have g := (c j i).symm
  rcases P.one_side i with ⟨li,ri⟩|⟨li,ri⟩ <;>
    rcases P.one_side j with ⟨lj,rj⟩|⟨lj,rj⟩ <;>
    rw [← li,← ri,← lj,← rj] <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩

def fst (i : Fin k) : Fin z.order.length := ⟨(P.edge i).1,h.bound _ (P.fst_mem i)⟩
def snd (i : Fin k) : Fin z.order.length := ⟨(P.edge i).2,h.bound _ (P.snd_mem i)⟩
def src (i : Fin k) : Fin z.order.length := ⟨P.left i,h.bound _ (P.left_mem i)⟩
def dst (i : Fin k) : Fin z.order.length := ⟨P.right i,h.bound _ (P.right_mem i)⟩

theorem first (i) : P.fst h i ≠ P.snd h i :=
  fun e => h.cross _ (P.used i) (congrArg (idx z) (congrArg Fin.val e))

theorem below {i j} (ne : i ≠ j) :
    gap (P.fst h i) (P.snd h i) < gap (P.fst h i) (P.fst h j) := by
  have sep := P.unshared h ne
  rcases lt_trichotomy (gap (P.fst h i) (P.snd h i)) (gap (P.fst h i) (P.fst h j))
    with lt|eq|gt
  · exact lt
  · exact (sep.2.2.1 (congrArg Fin.val (gap_injective _ eq))).elim
  · exact (sep.1.symm (h.free _ (P.used i) _ (P.fst_mem j)
      ((window_iff (P.first h i) _).mpr ⟨_,mem_arcSet.mpr gt,rfl⟩))).elim

theorem ordered {i j} (ne : i ≠ j) :
    Forks.Order (P.fst h i) (P.snd h i) (P.fst h j) (P.snd h j) := by
  refine ⟨P.first h i,P.below h ne,?_⟩
  have dis : P.fst h i ≠ P.fst h j :=
    fun eq => (P.unshared h ne).1 (congrArg Fin.val eq)
  have ge := le_of_not_gt ((gap_compl dis (P.snd h j)).mp (P.below h ne.symm))
  exact lt_of_le_of_ne ge (fun eq => P.first h j (gap_injective _ eq))

end Plan
end Hobbs.RimWord.Model.Phase
end FileWPoints

-- Hobbs.R2.WValues
section FileWValues
/-! Reindex the two sums in the expression for an alternating cycle. -/
namespace Hobbs.RimWord.Model.Phase
open Hobbs.Expressions
variable {z : Word} {arcs : List Pair} {k : ℕ}
variable {x : ℕ → ℤ} {pval : ℕ} {A U Y : ℕ → ℕ} {E : ℕ → ℕ → ℕ}

theorem pair_of_two {l : List ℕ} {a b : ℕ} (h : l.length = 2) (ne : a ≠ b)
    (ma : a ∈ l) (mb : b ∈ l) : l = [a,b] ∨ l = [b,a] := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | [i,j] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb
    rcases ma with rfl|rfl <;> rcases mb with rfl|rfl <;> simp_all
  | _::_::_::_ => simp only [List.length_cons] at h; omega

def pay (z : Word) (arcs : List Pair) (g : ℕ) :=
  let l := (ends arcs).filter (fun i => idx z i == g)
  e z (name l 0) (name l 1)

theorem eval_perm {l t : List Expr} (r : l.Perm t) :
    (Expr.sum l).eval x = (Expr.sum t).eval x := by
  induction r with
  | nil => rfl
  | cons a _ ih => exact congrArg ((a.eval x) + ·) ih
  | swap a b l => exact add_left_comm (b.eval x) (a.eval x) ((Expr.sum l).eval x)
  | trans _ _ h g => exact h.trans g

theorem eval_ofFn {f : Fin k → Expr} {g : Fin k → ℕ}
    (h : ∀ i, (f i).eval x = (g i : ℤ)) :
    (Expr.sum (List.ofFn f)).eval x = ((∑ i, g i : ℕ) : ℤ) := by
  let all := List.ofFn (id : Fin k → Fin k)
  have left : all.map f = List.ofFn f := by rw [List.map_ofFn]; rfl
  have right : (all.map g).sum = ∑ i, g i := by rw [List.map_ofFn,List.sum_ofFn]; rfl
  rw [← left,← right]
  exact eval_sum all (fun i _ => h i)

namespace Plan
variable (P : Plan z arcs k) (h : Good z arcs)

def bridge (E : ℕ → ℕ → ℕ) (i : Fin k) := E (P.right (prv i)) (P.left i)

def side (A : ℕ → ℕ) (i : Fin k) := ((span z (P.edge i).1 (P.edge i).2).map A).sum

include h in
theorem pay_eq (r : Reads z x pval A U E Y) (sym : ∀ a b, E a b = E b a) (i : Fin k) :
    (pay z arcs (P.label i)).eval x = (P.bridge E i : ℤ) := by
  have ne := ((P.distinct_ends h).2.2 i (prv i)).symm
  have ml := P.left_mem i
  have mr := P.right_mem (prv i)
  have mem : P.label i ∈ labels z arcs := List.mem_map.mpr ⟨_,ml,rfl⟩
  have len := h.counts _ mem
  rw [labels,List.count_eq_length_filter,List.filter_map,List.length_map] at len
  let l := (ends arcs).filter (fun j => idx z j == P.label i)
  have order : l = [P.right (prv i),P.left i] ∨ l = [P.left i,P.right (prv i)] :=
    pair_of_two len ne (List.mem_filter.mpr ⟨mr,beq_iff_eq.mpr (P.tag_right i)⟩)
      (List.mem_filter.mpr ⟨ml,beq_iff_eq.mpr rfl⟩)
  change (e z (name l 0) (name l 1)).eval x = (E _ _ : ℤ)
  rcases order with eq|eq <;> rw [eq]
  · exact r.eval _ _ (h.bound _ mr) (h.bound _ ml) ne
  · rw [sym]
    exact r.eval _ _ (h.bound _ ml) (h.bound _ mr) ne.symm

include h in
theorem phase_eq (r : Reads z x pval A U E Y) (sym : ∀ a b, E a b = E b a) :
    (phase z arcs).eval x = ((∑ i, (P.bridge E i + P.side A i) : ℕ) : ℤ) := by
  change (Expr.sum ((labels z arcs).eraseDups.map (pay z arcs))).eval x +
    (Expr.sum (arcs.map (fun q => arc z q.1 q.2))).eval x = _
  rw [← eval_perm (P.labels_perm.map (pay z arcs)),
    ← eval_perm (P.reorder.map (fun q : Pair => arc z q.1 q.2)),List.map_ofFn,List.map_ofFn,
    Finset.sum_add_distrib,Int.natCast_add]
  exact congrArg₂ (· + ·) (eval_ofFn (P.pay_eq h r sym))
    (eval_ofFn (fun i => r.arc_eq (h.bound _ (P.fst_mem i)) (h.bound _ (P.snd_mem i))))

end Plan
end Hobbs.RimWord.Model.Phase
end FileWValues

-- Hobbs.R2.WTraces
section FileWTraces
/-! Traversing two disjoint rim paths with arbitrary orientations. -/
open SimpleGraph
namespace Hobbs.RimWord.Encoding
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {J : Type*} {n : ℕ} {pool : Finset J} {typ : J → ℕ} {pins : J → Finset (Fin n)}
variable {z : Word}
variable (E : Encoding pool typ pins z) (C : Ring G n)
variable {a b c d : Fin z.order.length}

def source (a b : Fin z.order.length) := if E.rev then E.slot b else E.slot a
def target (a b : Fin z.order.length) := if E.rev then E.slot a else E.slot b

theorem transfer_order (o : Forks.Order a b c d) :
    Forks.Order (E.source a b) (E.target a b) (E.source c d) (E.target c d) := by
  have x := E.ordered_lt o.next
  have y := E.ordered_lt o.last
  have ab := E.slot_inj.ne o.first
  have ac := E.slot_inj.ne o.ne.1
  have ad := E.slot_inj.ne o.ne.2.1
  unfold source target
  cases r : E.rev <;> simp only [dist,r,Bool.false_eq_true,↓reduceIte] at x y ⊢
  · exact ⟨ab,x,y⟩
  · have := gap_add ab
    have := gap_add ac
    have := gap_add ad
    have t : Forks.Order (E.slot a) (E.slot d) (E.slot c) (E.slot b) := ⟨ad,by omega,by omega⟩
    exact t.rotate.rotate.rotate

abbrev extent (a b : Fin z.order.length) := gap (E.source a b) (E.target a b)

def trace (a b : Fin z.order.length) (flip : Bool) : Chain G (E.extent a b) :=
  let T := C.path (E.source a b) (E.target a b)
  if flip = E.rev then T else T.rev

theorem trace_start (a b : Fin z.order.length) (flip : Bool) :
    (E.trace C a b flip).start = C.v (if flip then E.slot b else E.slot a) := by
  have first : (C.path (E.source a b) (E.target a b)).start = C.v (E.source a b) := C.path_first ..
  have last : (C.path (E.source a b) (E.target a b)).finish = C.v (E.target a b) := C.path_last ..
  simp only [extent,trace]
  split
  · rw [first]
    subst flip
    rfl
  · rename_i ne
    rw [Chain.rev_start,last]
    unfold target
    cases flip <;> cases r : E.rev <;> simp_all

theorem trace_finish (a b : Fin z.order.length) (flip : Bool) :
    (E.trace C a b flip).finish = C.v (if flip then E.slot a else E.slot b) := by
  have first : (C.path (E.source a b) (E.target a b)).start = C.v (E.source a b) := C.path_first ..
  have last : (C.path (E.source a b) (E.target a b)).finish = C.v (E.target a b) := C.path_last ..
  simp only [extent,trace]
  split
  · rw [last]
    subst flip
    rfl
  · rename_i ne
    rw [Chain.rev_finish,first]
    unfold source
    cases flip <;> cases r : E.rev <;> simp_all

theorem trace_cost (hw : Weights w) (a b : Fin z.order.length) (flip : Bool) :
    (E.trace C a b flip).cost w = E.weight C w a b := by
  have cost : (C.path (E.source a b) (E.target a b)).cost w = E.weight C w a b := by
    rw [Ring.path_cost]
    unfold source target weight
    split <;> rfl
  simp only [extent,trace]
  split
  · exact cost
  · exact (Chain.cost_rev _ hw).trans cost

theorem trace_rim (a b : Fin z.order.length) (flip : Bool) (i) :
    (E.trace C a b flip).v i ∈ C.vertices := by
  simp only [extent,trace]
  split <;> exact C.vertex _

theorem trace_apart (o : Forks.Order a b c d) (s t : Bool) (i j) :
    (E.trace C a b s).v i ≠ (E.trace C c d t).v j := by
  have h := (E.transfer_order o).apart C
  simp only [extent,trace]
  split <;> split
  · exact h i j
  · exact h i j.rev
  · exact h i.rev j
  · exact h i.rev j.rev

end Hobbs.RimWord.Encoding
end FileWTraces

-- Hobbs.R2.WJoint
section FileWJoint
/-! The expression for a joint phase is the weight of a simple cycle
in the original graph, in either orientation of the projected word. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p k : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {arcs : List Model.Pair}

namespace Model.Phase.Plan
variable (P : Plan z arcs k) (h : Good z arcs) (E : Layout C M R B z)

theorem src_eq (i : Fin k) :
    E.slot (P.src h i) =
      if (P.leg i).flip then E.slot (P.snd h i) else E.slot (P.fst h i) := by
  split <;> rename_i side <;> apply congrArg E.slot <;> apply Fin.ext
  · exact if_pos side
  · exact if_neg side

theorem dst_eq (i : Fin k) :
    E.slot (P.dst h i) =
      if (P.leg i).flip then E.slot (P.fst h i) else E.slot (P.snd h i) := by
  split <;> rename_i side <;> apply congrArg E.slot <;> apply Fin.ext
  · exact if_pos side
  · exact if_neg side

theorem src_tag (i : Fin k) : (E.tag (P.src h i)).val = P.label i :=
  (name_eq (P.src h i).isLt).symm

theorem dst_tag (i : Fin k) : (E.tag (P.dst h (prv i))).val = P.label i :=
  (name_eq (P.dst h (prv i)).isLt).symm.trans (P.tag_right i)

theorem hop (i : Fin k) : P.dst h (prv i) ≠ P.src h i :=
  fun e => (P.distinct_ends h).2.2 i (prv i) (congrArg Fin.val e.symm)

theorem connect (i : Fin k) : E.tag (P.dst h (prv i)) = E.tag (P.src h i) :=
  Fin.ext ((P.dst_tag h E i).trans (P.src_tag h E i).symm)

theorem separate (D : C.Display w p M R B) (i j : Fin k) (ne : i ≠ j) :
    ¬ C.off.Reachable (C.v (E.slot (P.dst h (prv i)))) (C.v (E.slot (P.dst h (prv j)))) := by
  apply E.separate D
  intro eq
  have same := congrArg Fin.val eq
  rw [P.dst_tag,P.dst_tag] at same
  exact ne (P.distinct same)

variable [Fintype V] [DecidableRel G.Adj]
include h in
theorem cycle (D : C.Display w p M R B) (sub : ∀ v, G.degree v ≤ 3) (hw : Weights w) :
    ∃ m, ∃ Y : Ring G m, Y.mass w =
      ∑ i, (P.bridge (E.e w) i + P.side (E.a C w) i) := by
  choose W path wt using fun i => E.route_exists D hw (P.dst h (prv i)) (P.src h i)
    (P.hop h i) (P.connect h E i)
  let a := fun i => E.slot (P.dst h (prv i))
  let b := fun i => E.slot (P.src h i)
  let len := fun i => E.extent (P.fst h i) (P.snd h i)
  let A := fun i => E.trace C (P.fst h i) (P.snd h i) (P.leg i).flip
  have start (i) : (A i).start = C.v (b i) := by
    unfold A b
    rw [E.trace_start,P.src_eq]
  have stop (i) : (A i).finish = C.v (a (nxt i)) := by
    unfold A a
    rw [prv_nxt,E.trace_finish,P.dst_eq]
  have apart (i j) (ne : i ≠ j) : ∀ s t, (A i).v s ≠ (A j).v t :=
    E.trace_apart C (P.ordered h ne) _ _
  obtain ⟨Y,mass⟩ := Ring.alternating_ring (C:=C) sub w P.large a b W path
    (fun i => E.slot_inj.ne (P.hop h i)) (P.separate h E D) len A start stop
    (fun i => E.trace_rim C _ _ _) apart
  refine ⟨_,Y,mass.trans (Finset.sum_congr rfl ?_)⟩
  intro i _
  exact congrArg₂ (· + ·) (wt i)
    ((E.trace_cost C hw _ _ _).trans (E.arc_sum C w (P.first h i)).symm)

end Model.Phase.Plan

namespace Encoding
variable (E : Layout C M R B z)
variable [Fintype V] [DecidableRel G.Adj]
variable {x : ℕ → ℤ}

theorem phase_ring (H : C.RimRules w p) (D : C.Display w p M R B)
    (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (ok : Model.phaseOK z arcs = true) :
    ∃ m, ∃ Y : Ring G m, (Model.phase z arcs).eval x = (Y.mass w : ℤ) := by
  have h := Model.Phase.good_of_ok ok
  obtain ⟨k,⟨P⟩⟩ := h.arrange
  obtain ⟨m,Y,mass⟩ := P.cycle h E D H.sub H.hw
  exact ⟨m,Y,by rw [P.phase_eq h r (E.e_symm H.hw),mass]⟩

theorem phase_bounds (H : C.RimRules w p) (D : C.Display w p M R B)
    (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (ok : Model.phaseOK z arcs = true) :
    (p : ℤ)+1 ≤ (Model.phase z arcs).eval x ∧
    (Model.phase z arcs).eval x ≤ (Model.circ z).eval x ∧
    (3*(Model.phase z arcs).eval x < 4*(p : ℤ) ∨ 2*(p : ℤ) < (Model.phase z arcs).eval x) := by
  have h := Model.Phase.good_of_ok ok
  obtain ⟨k,⟨P⟩⟩ := h.arrange
  obtain ⟨_,Y,mass⟩ := E.phase_ring H D r ok
  have size : 2 ≤ z.order.length := by
    let i : Fin k := ⟨0,by have := P.large; omega⟩
    have := P.first h i
    omega
  have circ : (Model.circ z).eval x = (C.mass w : ℤ) :=
    r.circ_eq.trans (congrArg Nat.cast (E.whole C w H.hw size).1)
  rw [mass,circ]
  have := H.hg Y
  have := H.long Y
  have := H.first Y
  omega

end Encoding
end
#print axioms Encoding.phase_ring
end Hobbs.RimWord
end FileWJoint

-- Hobbs.R2.RForms
section FileRForms
/-! Every tour through three or four labelled points has the cost of
one of the cyclic orders used by the system. Only the finite incidence
orders are enumerated here. Costs are arbitrary symmetric naturals. -/
namespace Hobbs.RimWord.Tour
variable {k : ℕ}

def und (a b : Fin k) : Fin k × Fin k := (min a b,max a b)

def tri (a b c : Fin 3) := [und a b,und b c,und c a]
def quad (a b c d : Fin 4) := [und a b,und b c,und c d,und d a]

theorem three : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    (tri a b c).Perm (tri 0 1 2) := by decide +kernel

theorem four : ∀ a b c d : Fin 4, a ≠ b → b ≠ c → c ≠ d → a ≠ c → a ≠ d → b ≠ d →
    (quad a b c d).Perm (quad 0 1 2 3) ∨
    (quad a b c d).Perm (quad 0 1 3 2) ∨
    (quad a b c d).Perm (quad 0 2 1 3) := by decide +kernel

def pay (f : Fin k → Fin k → ℕ) (e : Fin k × Fin k) := f e.1 e.2

theorem pay_und (f : Fin k → Fin k → ℕ) (sym : ∀ i j, f i j = f j i) (a b : Fin k) :
    pay f (und a b) = f a b := by
  rcases le_total a b with h | h
  · simp [pay,und,min_eq_left h,max_eq_right h]
  · simp [pay,und,min_eq_right h,max_eq_left h,sym b a]

theorem cost_three (f : Fin 3 → Fin 3 → ℕ) (sym : ∀ i j, f i j = f j i)
    (π : Fin 3 → Fin 3) (inj : Function.Injective π) :
    (∑ i, f (π i) (π (nxt i))) = f 0 1 + f 1 2 + f 2 0 := by
  have h := three (π 0) (π 1) (π 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide))
  have e := (h.map (pay f)).sum_eq
  simp only [tri,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    pay_und f sym] at e
  rw [Fin.sum_univ_three]
  change f (π 0) (π 1) + f (π 1) (π 2) + f (π 2) (π 0) = _
  simpa only [Nat.add_assoc] using e

theorem cost_four (f : Fin 4 → Fin 4 → ℕ) (sym : ∀ i j, f i j = f j i)
    (π : Fin 4 → Fin 4) (inj : Function.Injective π) :
    (∑ i, f (π i) (π (nxt i))) = f 0 1 + f 1 2 + f 2 3 + f 3 0 ∨
    (∑ i, f (π i) (π (nxt i))) = f 0 1 + f 1 3 + f 3 2 + f 2 0 ∨
    (∑ i, f (π i) (π (nxt i))) = f 0 2 + f 2 1 + f 1 3 + f 3 0 := by
  have h := four (π 0) (π 1) (π 2) (π 3) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have key {a b c d} (p : (quad (π 0) (π 1) (π 2) (π 3)).Perm (quad a b c d)) :
      (∑ i, f (π i) (π (nxt i))) = f a b + f b c + f c d + f d a := by
    have e := (p.map (pay f)).sum_eq
    simp only [quad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      pay_und f sym] at e
    rw [Fin.sum_univ_four]
    change f (π 0) (π 1) + f (π 1) (π 2) + f (π 2) (π 3) + f (π 3) (π 0) = _
    simpa only [Nat.add_assoc] using e
  exact h.imp key (Or.imp key key)

end Hobbs.RimWord.Tour
end FileRForms

-- Hobbs.R2.RMulti
section FileRMulti
/-! Triangle inequalities for all in-range queries and a numbering
of all the ports of a given bridge by the rows of its label. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Model
variable {g : Fin z.kinds.length} {k : ℕ}

def atSlot (g : Fin z.kinds.length) (h : (slots z g.val).length = k) (i : Fin k) :
    Fin z.order.length :=
  ⟨name (slots z g.val) i.val,(mem_slots.mp (name_mem (h.symm ▸ i.isLt))).1⟩

theorem atSlot_inj (h : (slots z g.val).length = k) : Function.Injective (atSlot g h) := by
  intro i j eq
  exact Fin.ext (name_injective (slots_nodup z g.val) (h.symm ▸ i.isLt)
    (h.symm ▸ j.isLt) (congrArg Fin.val eq))

end Model

namespace Encoding
variable (E : Layout C M R B z)
variable {g : Fin z.kinds.length} {k : ℕ} {t : C.off.ConnectedComponent}

theorem atSlot_tag (h : (Model.slots z g.val).length = k) (i : Fin k) :
    E.tag (Model.atSlot g h i) = g := by
  apply Fin.ext
  rw [E.tag_val]
  exact (Model.mem_slots.mp (name_mem (h.symm ▸ i.isLt))).2

theorem slot_order (id : E.idx g = .inr t) (h : (Model.slots z g.val).length = k)
    (hc : (C.attachments t).card = k) :
    C.PortOrder t (fun i => E.slot (Model.atSlot g h i)) := by
  have inj : Function.Injective (fun i => E.slot (Model.atSlot g h i)) :=
    E.slot_inj.comp (Model.atSlot_inj h)
  refine ⟨inj,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact E.multi_pin id (E.atSlot_tag h i)
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,hc]

theorem triangle_rule
    (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (flag : Bool) (i j k : ℕ) :
    Satisfied x (Model.system z flag (.triangle i j k)).1 ∧
      Covers x (Model.system z flag (.triangle i j k)).2 := by
  change Model.Checks x (Model.system z flag (.triangle i j k))
  rw [Model.system]
  split
  · rename_i guard
    simp only [Model.linked,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at guard
    obtain ⟨⟨⟨⟨⟨⟨hi,hj⟩,ij⟩,a⟩,⟨⟨⟨_,hk⟩,ik⟩,b⟩⟩,jk⟩,high⟩ := guard
    let I : Fin z.order.length := ⟨i,hi⟩
    let J : Fin z.order.length := ⟨j,hj⟩
    let L : Fin z.order.length := ⟨k,hk⟩
    have left : E.tag J = E.tag I := Fin.ext (by rw [E.tag_val,E.tag_val]; exact a.symm)
    have right : E.tag L = E.tag I := Fin.ext (by rw [E.tag_val,E.tag_val]; exact b.symm)
    obtain ⟨t,id,_,_⟩ := E.multi_kind (g := E.tag I) (by rw [E.tag_val]; exact high)
    obtain ⟨u,hu⟩ := t.nonempty_supp
    have pin {q : Fin z.order.length} (m : E.tag q = E.tag I) :
        E.slot q ∈ C.ports u := by
      rw [← Ring.attachments_eq hu]
      exact E.multi_pin id m
    have h := Ring.offDist_triangle w (pin (q := I) rfl) (pin right) (pin left)
    refine ⟨Model.check_one ?_,Model.check_none x⟩
    change (Model.e z i j).eval x + -(Model.e z i k).eval x + -(Model.e z k j).eval x ≤ 0
    rw [r.eval i j hi hj ij,r.eval i k hi hk ik,r.eval k j hk hj jk.symm]
    change (E.e w I.val J.val : ℤ) + -(E.e w I.val L.val : ℤ) + -(E.e w L.val J.val : ℤ) ≤ 0
    rw [E.multi_value id rfl left,E.multi_value id rfl right,E.multi_value id right left]
    omega
  · exact Model.checks_empty x

end Encoding
end
end Hobbs.RimWord
end FileRMulti

-- Hobbs.R2.RTree
section FileRTree
/-! The four-point inequality on the spanning tree of a bridge, in
either orientation of the rim, expressed by the two allowed rows. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Encoding
variable (E : Layout C M R B z)
variable {g : Fin z.kinds.length} {t : C.off.ConnectedComponent}
variable {k : ℕ} {i j : Fin z.order.length}

theorem read_span (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (ne : i ≠ j) :
    (Model.arc z i.val j.val).eval x = (E.weight C w i j : ℤ) := by
  rw [r.arc_eq i.isLt j.isLt]
  exact congrArg Nat.cast (E.arc_sum C w ne)

theorem read_pair (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (id : E.idx g = .inr t) (a : E.tag i = g) (b : E.tag j = g) (ne : i ≠ j) :
    (Model.e z i.val j.val).eval x = (C.offDist w (E.slot i) (E.slot j) : ℤ) := by
  rw [r.eval _ _ i.isLt j.isLt (Fin.val_ne_of_ne ne),E.multi_value id a b]

include E in
theorem label_count (D : C.Display w p M R B) (eq : z.kind g.val = k) (high : 3 ≤ k) :
    (Model.slots z g.val).length = k := by
  rw [Model.slots_count (E.valid D) g.isLt,eq,degree]
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem oriented_four (H : C.RimRules w p) (id : E.idx g = .inr t)
    (u : Fin 4 → Fin z.order.length) (inj : Function.Injective u)
    (tag : ∀ i, E.tag (u i) = g) :
    C.offDist w (E.slot (u 0)) (E.slot (u 2)) + C.offDist w (E.slot (u 1)) (E.slot (u 3)) ≤
      max (E.weight C w (u 0) (u 1) + E.weight C w (u 2) (u 3))
        (E.weight C w (u 1) (u 2) + E.weight C w (u 3) (u 0)) := by
  obtain ⟨a,ha⟩ := t.nonempty_supp
  have pins (i) : E.slot (u i) ∈ C.ports a := by
    rw [← Ring.attachments_eq ha]
    exact E.multi_pin id (tag i)
  have ne : Function.Injective (fun i => E.slot (u i)) := E.slot_inj.comp inj
  cases rev : E.rev <;> simp only [weight,rev,Bool.false_eq_true,↓reduceIte]
  · exact H.long.off_four_point H.sub H.hw H.hg (pins 0) (pins 1) (pins 2) (pins 3)
      (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide))
  · have h := H.long.off_four_point H.sub H.hw H.hg (pins 0) (pins 3) (pins 2) (pins 1)
      (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide)) (ne.ne (by decide))
    rw [Ring.offDist_symm H.hw (pins 3) (pins 1)] at h
    omega

theorem tree_rule (H : C.RimRules w p) (D : C.Display w p M R B)
    (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (flag : Bool) (g : ℕ) :
    Satisfied x (Model.system z flag (.tree g)).1 ∧
      Covers x (Model.system z flag (.tree g)).2 := by
  change Model.Checks x (Model.system z flag (.tree g))
  rw [Model.system]
  split
  · rename_i guard
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at guard
    let a : Fin z.kinds.length := ⟨g,guard.1⟩
    have eq : z.kind a.val = 4 := guard.2
    have h := E.label_count D eq (by decide)
    obtain ⟨t,id,_,_⟩ := E.multi_kind (g := a) (by omega)
    let u := Model.atSlot a h
    have ne : Function.Injective u := Model.atSlot_inj h
    have tag : ∀ i, E.tag (u i) = a := E.atSlot_tag h
    have bound := E.oriented_four H id u ne tag
    refine ⟨by simp [Satisfied],?_⟩
    have pa := E.read_pair r id (tag 0) (tag 2) (ne.ne (by decide))
    have pb := E.read_pair r id (tag 1) (tag 3) (ne.ne (by decide))
    rcases le_max_iff.mp bound with h1 | h2
    · refine ⟨_,List.mem_cons_self,Model.check_one ?_⟩
      change (Model.e z (u 0).val (u 2).val).eval x + (Model.e z (u 1).val (u 3).val).eval x +
        -(Model.arc z (u 0).val (u 1).val).eval x + -(Model.arc z (u 2).val (u 3).val).eval x ≤ 0
      rw [pa,pb,E.read_span r (ne.ne (show (0 : Fin 4) ≠ 1 by decide)),
        E.read_span r (ne.ne (show (2 : Fin 4) ≠ 3 by decide))]
      omega
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,Model.check_one ?_⟩
      change (Model.e z (u 0).val (u 2).val).eval x + (Model.e z (u 1).val (u 3).val).eval x +
        -(Model.arc z (u 1).val (u 2).val).eval x + -(Model.arc z (u 3).val (u 0).val).eval x ≤ 0
      rw [pa,pb,E.read_span r (ne.ne (show (1 : Fin 4) ≠ 2 by decide)),
        E.read_span r (ne.ne (show (3 : Fin 4) ≠ 0 by decide))]
      omega
  · exact Model.checks_empty x

end Encoding
end
end Hobbs.RimWord
end FileRTree

-- Hobbs.R2.RTour
section FileRTour
/-! Select a minimizing order and transport it to the canonical list of
positions of the bridge. The permissible alternatives use all orders up
to rotation and reversal. -/
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Tour
variable {k : ℕ} {σ : Fin k → Fin n} {t : C.off.ConnectedComponent}

theorem optimal (order : C.PortOrder t σ) (w : V → V → ℕ) :
    ∃ π : Fin k → Fin k, Function.Injective π ∧
      (∑ i, C.offDist w (σ (π i)) (σ (π (nxt i)))) = C.minTour w t := by
  obtain ⟨f,m,e⟩ := order.optimal w
  have each (i) : ∃ j, σ j = f i := by
    have h := m.mem i
    rw [← order.2] at h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    exact ⟨j,eq⟩
  choose π eq using each
  refine ⟨π,fun i j h => m.1 ((eq i).symm.trans ((congrArg σ h).trans (eq j))),?_⟩
  simp_rw [eq]
  exact e

theorem symmetric (order : C.PortOrder t σ) (hw : Weights w) (a b : Fin k) :
    C.offDist w (σ a) (σ b) = C.offDist w (σ b) (σ a) := by
  obtain ⟨u,hu⟩ := t.nonempty_supp
  have h (i) : σ i ∈ C.ports u := by
    rw [← Ring.attachments_eq hu]
    exact order.mem i
  exact Ring.offDist_symm hw (h a) (h b)

theorem covers_three (F : Fin 3 → Fin 3 → Expr) (Y : Expr)
    (d : Fin 3 → Fin 3 → ℕ) (y : ℕ)
    (hh : ∀ i j, i ≠ j → (F i j).eval x = (d i j : ℤ)) (hy : Y.eval x = (y : ℤ))
    (hc : y = d 0 1 + d 1 2 + d 2 0) :
    Covers x [[F 0 1 + F 1 2 + F 2 0 - Y]] := by
  refine ⟨_,List.mem_cons_self,Model.check_one ?_⟩
  change (F 0 1).eval x + (F 1 2).eval x + (F 2 0).eval x + -Y.eval x ≤ 0
  rw [hh 0 1 (by decide),hh 1 2 (by decide),hh 2 0 (by decide),hy,hc]
  omega

theorem covers_four (F : Fin 4 → Fin 4 → Expr) (Y : Expr)
    (d : Fin 4 → Fin 4 → ℕ) (y : ℕ)
    (hh : ∀ i j, i ≠ j → (F i j).eval x = (d i j : ℤ)) (hy : Y.eval x = (y : ℤ))
    (hc : y = d 0 1 + d 1 2 + d 2 3 + d 3 0 ∨
      y = d 0 1 + d 1 3 + d 3 2 + d 2 0 ∨ y = d 0 2 + d 2 1 + d 1 3 + d 3 0) :
    Covers x [[F 0 1 + F 1 2 + F 2 3 + F 3 0 - Y],
      [F 0 1 + F 1 3 + F 3 2 + F 2 0 - Y],[F 0 2 + F 2 1 + F 1 3 + F 3 0 - Y]] := by
  have check (a b c e : Fin 4) (ab : a ≠ b) (bc : b ≠ c) (ce : c ≠ e) (ea : e ≠ a)
      (eq : y = d a b + d b c + d c e + d e a) :
      Satisfied x [F a b + F b c + F c e + F e a - Y] := by
    refine Model.check_one ?_
    change (F a b).eval x + (F b c).eval x + (F c e).eval x + (F e a).eval x + -Y.eval x ≤ 0
    rw [hh a b ab,hh b c bc,hh c e ce,hh e a ea,hy,eq]
    omega
  rcases hc with a|b|c
  · exact ⟨_,List.mem_cons_self,check 0 1 2 3 (by decide) (by decide) (by decide) (by decide) a⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,
      check 0 1 3 2 (by decide) (by decide) (by decide) (by decide) b⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      check 0 2 1 3 (by decide) (by decide) (by decide) (by decide) c⟩

end Tour

namespace Encoding
variable (E : Layout C M R B z) {g : Fin z.kinds.length} {t : C.off.ConnectedComponent}

theorem perimeter_cover (D : C.Display w p M R B) (hw : Weights w)
    (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (id : E.idx g = .inr t) (card : (C.attachments t).card = z.kind g.val)
    (size : z.kind g.val = 3 ∨ z.kind g.val = 4) :
    Covers x (Model.perimeter z g.val) := by
  have y : (Model.y z g.val).eval x = (C.minTour w t : ℤ) := by
    rw [r.yval _ g.isLt,E.multi_cost id]
  rcases size with eq|eq
  · have h := E.label_count D eq (by decide)
    let u := Model.atSlot g h
    let f := fun i j => Model.e z (u i).val (u j).val
    let d := fun i j => C.offDist w (E.slot (u i)) (E.slot (u j))
    have order := E.slot_order id h (card.trans eq)
    obtain ⟨π,inj,hit⟩ := Tour.optimal order w
    have cost := Tour.cost_three d (Tour.symmetric order hw) π inj
    have reads (i j : Fin 3) (ne : i ≠ j) : (f i j).eval x = (d i j : ℤ) :=
      E.read_pair r id (E.atSlot_tag h i) (E.atSlot_tag h j) ((Model.atSlot_inj h).ne ne)
    simp only [Model.perimeter,eq,↓reduceIte]
    exact Tour.covers_three f _ d _ reads y (hit.symm.trans cost)
  · have h := E.label_count D eq (by decide)
    let u := Model.atSlot g h
    let f := fun i j => Model.e z (u i).val (u j).val
    let d := fun i j => C.offDist w (E.slot (u i)) (E.slot (u j))
    have order := E.slot_order id h (card.trans eq)
    obtain ⟨π,inj,hit⟩ := Tour.optimal order w
    have cost := Tour.cost_four d (Tour.symmetric order hw) π inj
    change (∑ i, d (π i) (π (nxt i))) = C.minTour w t at hit
    rw [hit] at cost
    have reads (i j : Fin 4) (ne : i ≠ j) : (f i j).eval x = (d i j : ℤ) :=
      E.read_pair r id (E.atSlot_tag h i) (E.atSlot_tag h j) ((Model.atSlot_inj h).ne ne)
    simp only [Model.perimeter,if_neg (show z.kind g.val ≠ 3 by omega)]
    exact Tour.covers_four f _ d _ reads y cost

theorem tour_rule (D : C.Display w p M R B) (hw : Weights w)
    (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))
    (flag : Bool) (g : ℕ) :
    Satisfied x (Model.system z flag (.tour g)).1 ∧
      Covers x (Model.system z flag (.tour g)).2 := by
  change Model.Checks x (Model.system z flag (.tour g))
  rw [Model.system]
  split
  · rename_i guard
    simp only [Bool.and_eq_true,decide_eq_true_eq] at guard
    let a : Fin z.kinds.length := ⟨g,guard.1⟩
    obtain ⟨t,id,mem,card⟩ := E.multi_kind (g := a) guard.2
    obtain ⟨size,bound⟩ := D.multi t mem
    rw [card] at size bound
    refine ⟨Model.check_one ?_,E.perimeter_cover D hw r id card size⟩
    change (Model.y z a.val).eval x +
      -(((z.kind a.val - 1 : ℕ) : ℤ) * (Model.p.eval x + (2 : ℤ))) + (1 : ℤ) ≤ 0
    rw [r.yval _ a.isLt,E.multi_cost id,r.pval_eq]
    rcases size with eq|eq <;> rw [eq] at bound ⊢ <;> omega
  · exact Model.checks_empty x

end Encoding
end
end Hobbs.RimWord
end FileRTour

-- Hobbs.R2.HCells
section FileHCells
open SimpleGraph
namespace Hobbs.RimWord
open scoped Classical
open Hobbs.Expressions
noncomputable section
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} {M R : Finset (Ring.Passage C)}
variable {B : Finset C.off.ConnectedComponent} {z : Word} {x : ℕ → ℤ}

namespace Encoding
variable (E : Layout C M R B z)
variable [Fintype V] [DecidableRel G.Adj]
variable (H : C.RimRules w p)
variable (r : Model.Reads z x p (E.a C w) (E.units C w) (E.e w) (E.y w))

include H r
theorem joint_rule (D : C.Display w p M R B) (size : 2 ≤ z.order.length)
    (flag : Bool) (arcs : List Model.Pair) :
    Model.Checks x (Model.system z flag (.joint arcs)) := by
  rw [Model.system]
  split
  · rename_i ok
    obtain ⟨_,Y,m⟩ := E.phase_ring H D r ok
    exact E.allowed_cycle H r size _ Y m
  · exact Model.checks_empty _

theorem realized (D : C.Display w p M R B) (size : 2 ≤ z.order.length)
    (lo : 4 ≤ p) (long : 2*p < C.mass w)
    (flag : Bool) (bad : flag = true → E.Full ∧ ¬Bill w p M R B) :
    Model.Accepts z flag x := by
  intro q
  cases q with
  | rim => exact E.rim_rule H r size lo long flag
  | slot i => exact E.slot_rule H r size flag i
  | leg i j => exact E.leg_rule H r D flag i j
  | alt i j => exact E.alt_rule H r D size flag i j
  | triangle i j k => exact E.triangle_rule r flag i j k
  | tour g => exact E.tour_rule D H.hw r flag g
  | tree g => exact E.tree_rule H D r flag g
  | outside i j g => exact E.outside_rule H r D flag i j g
  | joint arcs => exact E.joint_rule H r D size flag arcs
  | bill => exact E.bill_rule H r D size flag bad

end Encoding

theorem refuted_bound [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
    (lo : 4 ≤ p) (long : 2*p < C.mass w) {rows : List (Word × Bool)}
    (verified : Model.Refuted rows) : CellBound C w p rows := by
  intro M R B D z flag mem size E bad
  obtain ⟨x,bd,r⟩ := Model.encode z p (E.a C w) (E.units C w) (E.e w) (E.y w) (E.e_symm H.hw)
  exact verified (z,flag) mem ⟨x,bd,E.realized H r D size lo long flag bad⟩

#print axioms refuted_bound
end
end Hobbs.RimWord
end FileHCells

-- Hobbs.R2.WInsert
section FileWInsert
/-! Extending a chosen display by all occurrences of one more bridge. -/
namespace Hobbs.RimWord
variable {u v w : Word} {A x y : List ℕ} {a k n i : ℕ}

theorem insert_new (h : y ∈ inserts k n x) : k :: y ∈ inserts k (n+1) x := by
  cases x with
  | nil => exact List.mem_map.mpr ⟨y,h,rfl⟩
  | cons => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,h,rfl⟩))

theorem insert_old (h : y ∈ inserts k n x) : i :: y ∈ inserts k n (i::x) := by
  cases n with
  | zero =>
    have : y = x := List.mem_singleton.mp h
    exact List.mem_singleton.mpr (congrArg (i::·) this)
  | succ => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,h,rfl⟩))

theorem insertion_complete (A : List ℕ) (a : ℕ)
    (eq : x.filter (fun i => i ≠ a) = y.map (name A)) (count : x.count a = n)
    (bound : ∀ i ∈ y, i < A.length) :
    ∃ z ∈ inserts A.length n y, (∀ i ∈ z, i < A.length + 1) ∧
      z.map (name (A++[a])) = x := by
  induction x generalizing n y with
  | nil =>
    have : y = [] := by simpa using eq.symm
    subst y
    simp only [List.count_nil] at count
    subst n
    exact ⟨[],List.mem_singleton.mpr rfl,by simp,rfl⟩
  | cons i x ih =>
    by_cases same : i = a
    · subst i
      simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
        ↓reduceIte] at eq
      rw [List.count_cons_self] at count
      subst n
      obtain ⟨z,hz,bz,ord⟩ := ih eq rfl bound
      refine ⟨_,insert_new hz,?_,by rw [List.map_cons,name_last,ord]⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · omega
      · exact bz i mem
    rw [List.filter_cons_of_pos (by simpa using same)] at eq
    rw [List.count_cons_of_ne same] at count
    cases y with
    | nil => simp at eq
    | cons j y =>
      simp only [List.map_cons,List.cons.injEq] at eq
      have hj := bound j (by simp)
      obtain ⟨z,hz,bz,ord⟩ := ih eq.2 count (fun t ht => bound t (by simp [ht]))
      refine ⟨j::z,insert_old hz,?_,by rw [List.map_cons,name_extend hj,← eq.1,ord]⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · omega
      · exact bz t mem

theorem Frame.insert (hu : Legal u) (h : Frame u v A)
    (valid : a < u.kinds.length) (new : a ∉ A) :
    ∃ o ∈ inserts v.kinds.length (degree (u.kind a)) v.order,
      Frame u (child v (u.kind a) o) (A++[a]) := by
  let s := u.order.filter fun i => i ∈ A++[a]
  have erase : s.filter (fun i => i ≠ a) = u.order.filter (fun i => i ∈ A) := by
    unfold s
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases eq : i = a
    · simp [eq,new]
    · simp [eq]
  obtain ⟨x,rot,old⟩ := h.order.lift erase
  have count : x.count a = degree (u.kind a) := by
    rw [← rot.count]
    unfold s
    rw [List.count_filter (by simp),hu.count a valid]
  have bound (i) (hi : i ∈ v.order) : i < A.length := h.length.symm ▸ h.labels i hi
  obtain ⟨o,ins,ctrl,ord⟩ := insertion_complete A a old count bound
  refine ⟨o,by rwa [← h.length],⟨?_,?_,?_,?_,?_⟩⟩
  · simpa [List.nodup_append',h.distinct] using new
  · intro i hi
    rcases List.mem_append.mp hi with mem|tail
    · exact h.valid _ mem
    · simpa [List.mem_singleton.mp tail] using valid
  · simp [child,h.kinds]
  · simpa [child,h.length] using ctrl
  · exact ord.symm ▸ rot

end Hobbs.RimWord
end FileWInsert

-- Hobbs.R2.WVerify
section FileWVerify
/-! Soundness of the finite coverage checker. Every accepted input either
is represented in full, or loses to a row independent of the violation. -/
namespace Hobbs.RimWord
variable {u v : Word} {A : List ℕ} {f : Bool} {k t c : ℕ}

def Accounted (u : Word) :=
  ∃ v f, (v,f) ∈ table ∧ Projection u v ∧ (f = true → u.kinds.length = v.kinds.length)

def Closed (v : Word) :=
  ∀ t ∈ options v, ∀ o ∈ inserts v.kinds.length (degree t) v.order, Accounted (child v t o)

def Verified (rows : List (Word × Bool)) := ∀ v, (v,true) ∈ rows → Closed v

theorem atRow_mem (h : atRow k = some (v,f)) : (v,f) ∈ table := by
  unfold atRow at h
  cases e : layers[k/40]? with
  | none => rw [e] at h; contradiction
  | some r =>
    rw [e] at h
    exact List.mem_flatten.mpr ⟨r,List.mem_of_getElem? e,List.mem_of_getElem? h⟩

theorem roll_orbit (rev : Bool) (offset : ℕ) (v : List ℕ) : Orbit v (roll rev offset v) := by
  let w := if rev then v.reverse else v
  have first : Orbit v w := by
    unfold w
    split
    · exact .flip _
    · exact .refl _
  have shift := Orbit.shift (w.take offset) (w.drop offset)
  rw [List.take_append_drop] at shift
  exact first.trans shift

theorem matches_sound {rev : Bool} (h : matchesRow u v f A rev k = true) :
    Frame u v A ∧ (f = true → u.kinds.length = v.kinds.length) := by
  simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨nd,valid⟩,kinds⟩,labels⟩,ord⟩,flag⟩ := h
  exact ⟨⟨nd,valid,kinds,labels,ord ▸ roll_orbit rev k _⟩,
    fun hf => flag.resolve_left (by simp [hf])⟩

theorem probe_sound (h : probe u c = true) : Accounted u := by
  unfold probe at h
  split at h
  · contradiction
  next v f eq =>
    obtain ⟨ok,flag⟩ := matches_sound h
    exact ⟨v,f,atRow_mem eq,⟨_,ok⟩,flag⟩

theorem words_sound {l : List (List ℕ)} (h : checkWords u t l c = true) :
    ∀ o ∈ l, Accounted (child u t o) := by
  induction l generalizing c with
  | nil => simp
  | cons o os ih =>
    rw [checkWords,Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact probe_sound h.1
    · exact ih h.2 _ m

theorem options_sound {ts cs : List ℕ} (h : checkOptions u ts cs = true) :
    ∀ t ∈ ts, ∀ o ∈ inserts u.kinds.length (degree t) u.order, Accounted (child u t o) := by
  induction ts generalizing cs with
  | nil => simp
  | cons t ts ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkOptions,Bool.and_eq_true] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact words_sound h.1
      · exact ih h.2 _ m

theorem batch_sound {rows : List (Word × Bool)} {cs : List (List ℕ)}
    (h : checkBatch rows cs = true) : Verified rows := by
  induction rows generalizing cs with
  | nil => simp [Verified]
  | cons row rows ih =>
    obtain ⟨v,f⟩ := row
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkBatch,Bool.and_eq_true] at h
      intro w hw
      rcases List.mem_cons.mp hw with eq|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact options_sound (by simpa using h.1 : checkOptions w (options w) c = true)
      · exact ih h.2 w m

theorem Verified.join {l r : List (Word × Bool)}
    (hl : Verified l) (hr : Verified r) : Verified (l++r) := by
  intro v mem
  exact (List.mem_append.mp mem).elim (hl v) (hr v)

end Hobbs.RimWord
end FileWVerify

-- Hobbs.R2.WMain
section FileWMain
/-! Coverage by induction on subsets of bridge identifiers. Growing the
family in nonincreasing type order avoids any prior bound on its size.
A violation assumption is applied only at full size. -/
namespace Hobbs.RimWord
variable {u v w : Word} {A : List ℕ} {a : ℕ}

theorem min_option (hu : Legal u) (h : Frame u v A)
    (valid : a < u.kinds.length) (low : ∀ i ∈ A, u.kind a ≤ u.kind i) :
    u.kind a ∈ options v := by
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · obtain ⟨lo,hi⟩ := hu.kinds _ valid
    simp
    omega
  · rw [List.all_eq_true,← h.kinds]
    intro k hk
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hk
    exact decide_eq_true (low i mi)

def Listed (v : Word) := v = empty ∨ (v,true) ∈ table

theorem listed_closed (base : Closed empty) (more : Verified table) (h : Listed v) :
    Closed v := by
  rcases h with rfl|m
  · exact base
  · exact more _ m

/-- Only the certificate rows with flag false can be used at a proper
subfamily to derive a contradiction. -/
theorem retain (ok : Word → Prop)
    (shrink : ∀ {u v}, Projection u v → ok u → ok v)
    (exclude : ∀ v, (v,false) ∈ table → ¬ok v)
    (good : ok u) (h : Frame u v A) (covered : Accounted v) :
    ∃ B w, Frame u w B ∧ B.toFinset = A.toFinset ∧ (w,true) ∈ table := by
  obtain ⟨w,f,row,⟨C,frame⟩,flag⟩ := covered
  cases f with
  | false =>
    exact (exclude w row (shrink ⟨C,frame⟩ (shrink ⟨A,h⟩ good))).elim
  | true =>
    obtain ⟨B,g,eq⟩ := h.align frame (flag rfl)
    exact ⟨B,w,g,eq,row⟩

theorem displayed (base : Closed empty) (more : Verified table)
    (ok : Word → Prop) (shrink : ∀ {u v}, Projection u v → ok u → ok v)
    (exclude : ∀ v, (v,false) ∈ table → ¬ok v)
    (hu : Legal u) (good : ok u) (I : Finset ℕ) (sub : I ⊆ Finset.range u.kinds.length) :
    ∃ A v, Frame u v A ∧ A.toFinset = I ∧ Listed v := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases non : I.Nonempty
    · obtain ⟨a,ma,low⟩ := Finset.exists_min_image I u.kind non
      have valid := Finset.mem_range.mp (sub ma)
      obtain ⟨A,v,f,eq,list⟩ := ih (I.erase a) (Finset.erase_ssubset ma)
        ((Finset.erase_subset a I).trans sub)
      have old (i) (hi : i ∈ A) : i ∈ I.erase a :=
        eq ▸ List.mem_toFinset.mpr hi
      have missing : a ∉ A := fun mem => (Finset.mem_erase.mp (old a mem)).1 rfl
      have ty := min_option hu f valid
        (fun i hi => low i (Finset.mem_erase.mp (old i hi)).2)
      obtain ⟨o,ins,frame⟩ := f.insert hu valid missing
      have accounted := listed_closed base more list _ ty _ ins
      obtain ⟨B,w,g,tag,row⟩ := retain ok shrink exclude good frame accounted
      refine ⟨B,w,g,?_,.inr row⟩
      rw [tag,List.toFinset_append,eq]
      simp [Finset.insert_erase ma]
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      have frame : Frame u empty [] := by
        refine ⟨by simp,by simp,rfl,by simp [empty],?_⟩
        simp only [empty,List.not_mem_nil,decide_false,List.filter_false,List.map_nil]
        exact .refl _
      exact ⟨[],empty,frame,rfl,.inl rfl⟩

theorem covered_full (base : Closed empty) (more : Verified table)
    (ok : Word → Prop) (shrink : ∀ {u v}, Projection u v → ok u → ok v)
    (exclude : ∀ v, (v,false) ∈ table → ¬ok v)
    (hu : Legal u) (nonempty : u.kinds ≠ []) (good : ok u) :
    ∃ v, (v,true) ∈ table ∧ EquivOrder u v := by
  obtain ⟨A,v,h,eq,row⟩ := displayed base more ok shrink exclude hu good
    (Finset.range u.kinds.length) (Finset.Subset.refl _)
  have len : u.kinds.length = v.kinds.length := by
    rw [← h.length,← List.toFinset_card_of_nodup h.distinct,eq,Finset.card_range]
  refine ⟨v,?_,⟨A,h⟩,len⟩
  rcases row with rfl|mem
  · exact (nonempty (List.length_eq_zero_iff.mp len)).elim
  · exact mem

/-- Abstract form of the reduction. The two transfer assumptions refer
to subfamilies and full presentations respectively. -/
theorem eliminate (base : Closed empty) (more : Verified table)
    (ok Bad : Word → Prop)
    (shrink : ∀ {u v}, Projection u v → ok u → ok v)
    (change : ∀ {u v}, EquivOrder u v → Bad u → Bad v)
    (cells : ∀ v flag, (v,flag) ∈ table → ok v → (flag = true → Bad v) → False)
    (hu : Legal u) (nonempty : u.kinds ≠ []) : ¬ (ok u ∧ Bad u) := by
  rintro ⟨good,bad⟩
  have exclude (v) (row : (v,false) ∈ table) : ¬ok v :=
    fun g => cells v false row g (by simp)
  obtain ⟨v,mem,full⟩ := covered_full base more ok shrink exclude hu nonempty good
  exact cells v true mem (shrink full.1 good) (fun _ => change full bad)

end Hobbs.RimWord
end FileWMain

-- Hobbs.R2.WCap
section FileWCap
/-! Type multiplicities and assembly of the finite verification batches. -/
namespace Hobbs.RimWord

theorem EquivOrder.kinds {u v : Word} (h : EquivOrder u v) : u.kinds.Perm v.kinds := by
  obtain ⟨⟨A,g⟩,len⟩ := h
  have perm : (List.range u.kinds.length).Perm A := by
    rw [List.perm_ext_iff_of_nodup List.nodup_range g.distinct]
    intro i
    rw [← List.mem_toFinset (l := A),g.full len,List.mem_range,Finset.mem_range]
  have id : (List.range u.kinds.length).map u.kind = u.kinds := by
    refine List.ext_getElem (by simp) ?_
    intro i hl hr
    rw [List.getElem_map,List.getElem_range]
    exact name_eq hr
  have p := perm.map u.kind
  rw [g.kinds,id] at p
  exact p

def bounds (ts : List ℕ) : Bool :=
  decide (ts.count 4 ≤ 1 ∧ ts.count 3 ≤ 2 ∧ (ts.count 4 = 1 → ts.count 3 = 0) ∧
    ts.count 2 ≤ 2 ∧ ts.count 1 ≤ 5)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem checked_bounds : table.all (fun r => !r.2 || bounds r.1.kinds) = true := by
  decide +kernel

theorem type_limits {u v : Word} (h : EquivOrder u v) (mem : (v,true) ∈ table) :
    u.kinds.count 4 ≤ 1 ∧ u.kinds.count 3 ≤ 2 ∧
    (u.kinds.count 4 = 1 → u.kinds.count 3 = 0) ∧
    u.kinds.count 2 ≤ 2 ∧ u.kinds.count 1 ≤ 5 := by
  have b := List.all_eq_true.mp checked_bounds _ mem
  rw [h.kinds.count_eq 4,h.kinds.count_eq 3,h.kinds.count_eq 2,h.kinds.count_eq 1]
  simpa [bounds,imp_iff_not_or] using b

theorem assemble
    (b00 : Verified table00)
    (b01 : Verified table01)
    (b02 : Verified table02)
    (b03 : Verified table03)
    (b04 : Verified table04)
    (b05 : Verified table05)
    (b06 : Verified table06)
    (b07 : Verified table07)
    (b08 : Verified table08)
    (b09 : Verified table09)
    (b10 : Verified table10)
    (b11 : Verified table11)
    (b12 : Verified table12)
    (b13 : Verified table13)
    (b14 : Verified table14)
    (b15 : Verified table15)
    (b16 : Verified table16)
    (b17 : Verified table17)
    (b18 : Verified table18)
    (b19 : Verified table19)
    (b20 : Verified table20) :
    Verified table := by
  have vnil : Verified [] := by simp [Verified]
  exact Verified.join b00 (
    Verified.join b01 (
    Verified.join b02 (
    Verified.join b03 (
    Verified.join b04 (
    Verified.join b05 (
    Verified.join b06 (
    Verified.join b07 (
    Verified.join b08 (
    Verified.join b09 (
    Verified.join b10 (
    Verified.join b11 (
    Verified.join b12 (
    Verified.join b13 (
    Verified.join b14 (
    Verified.join b15 (
    Verified.join b16 (
    Verified.join b17 (
    Verified.join b18 (
    Verified.join b19 (
    Verified.join b20 (vnil)))))))))))))))))))))

end Hobbs.RimWord
end FileWCap

-- Hobbs.R2.WEnd
section FileWEnd
/-! Section H. Exhaustion of circular words. No cutoff on the number of
bridges is assumed. A false flag needs only the necessary conditions. -/
namespace Hobbs.RimWord

theorem start_verified : Closed empty :=
  batch_sound verifiedBase empty (by simp)

theorem all_verified : Verified table :=
  assemble
    (batch_sound verified00)
    (batch_sound verified01)
    (batch_sound verified02)
    (batch_sound verified03)
    (batch_sound verified04)
    (batch_sound verified05)
    (batch_sound verified06)
    (batch_sound verified07)
    (batch_sound verified08)
    (batch_sound verified09)
    (batch_sound verified10)
    (batch_sound verified11)
    (batch_sound verified12)
    (batch_sound verified13)
    (batch_sound verified14)
    (batch_sound verified15)
    (batch_sound verified16)
    (batch_sound verified17)
    (batch_sound verified18)
    (batch_sound verified19)
    (batch_sound verified20)

theorem represented {u : Word} (ok : Word → Prop)
    (shrink : ∀ {u v}, Projection u v → ok u → ok v)
    (exclude : ∀ v, (v,false) ∈ table → ¬ok v)
    (hu : Legal u) (nonempty : u.kinds ≠ []) (good : ok u) :
    ∃ v, (v,true) ∈ table ∧ EquivOrder u v :=
  covered_full start_verified all_verified ok shrink exclude hu nonempty good

theorem coverage {u : Word} (ok Bad : Word → Prop)
    (shrink : ∀ {u v}, Projection u v → ok u → ok v)
    (change : ∀ {u v}, EquivOrder u v → Bad u → Bad v)
    (cells : ∀ v flag, (v,flag) ∈ table → ok v → (flag = true → Bad v) → False)
    (hu : Legal u) (nonempty : u.kinds ≠ []) : ¬ (ok u ∧ Bad u) :=
  eliminate start_verified all_verified ok Bad shrink change cells hu nonempty

#print axioms represented
#print axioms coverage
end Hobbs.RimWord
end FileWEnd

-- Hobbs.R2.WTarget
section FileWTarget
/-! The geometric conclusion obtained by applying the checked word cover. -/
open SimpleGraph
namespace Hobbs.RimWord
universe v
variable {V : Type v} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p : ℕ} {C : Ring G n} [Fintype V] [DecidableRel G.Adj]

theorem display_bound (H : C.RimRules w p) (cells : CellBound C w p table) :
    C.DisplayBound w p :=
  display_of_layouts H represented cells

#print axioms display_bound
end Hobbs.RimWord
end FileWTarget

-- Hobbs.R2.HFinal
section FileHFinal
/-! The display bound at every large scale and the remaining exact tour condition. -/
open SimpleGraph
namespace Hobbs.Local
open RimWord
universe u

theorem displays_complete : LargeDisplays.{u} := by
  intro X _ G _ w k hk H n C long big
  have four : 4 ∣ (2:ℕ)^k := pow_dvd_pow 2 (show 2 ≤ k by omega)
  have lo : 4 ≤ (2:ℕ)^k := Nat.le_of_dvd (by positivity) four
  have h := H.rim four long
  apply display_bound h
  exact refuted_bound h lo big Model.refuted

def RemainingTours : Prop :=
  ∀ {X : Type u} [Fintype X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (w : X → X → ℕ) (k : ℕ), 5 ≤ k → Piece F w (2^k) →
    ∀ {n} (C : Ring F n), C.Longest w → C.HigherTours (2^k)

theorem large_of_tours (hard : RemainingTours.{u}) : Large.{u} := by
  intro X _ G _ w k hk H
  obtain ⟨_,_,e⟩ := H.exists_edge
  obtain ⟨_,Y,_,_,_⟩ := H.covered e
  obtain ⟨_,C,long⟩ := Ring.exists_longest H.weighted Y
  have four : 4 ∣ (2:ℕ)^k := pow_dvd_pow 2 (show 2 ≤ k by omega)
  have R := H.rim four long
  rw [excess,Nat.card_eq_fintype_card]
  exact R.rank_bound_cost (R.costs (hard G w k hk H C long))
    (displays_complete G w k hk H C long)

theorem of_tours (hard : RemainingTours.{u}) : Statement.{u} :=
  of_large (large_of_tours hard)

#print axioms displays_complete
#print axioms of_tours
#check @of_tours
end Hobbs.Local
end FileHFinal
