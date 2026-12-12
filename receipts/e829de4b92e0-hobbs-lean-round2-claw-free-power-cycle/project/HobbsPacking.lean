import HobbsExpand
import HobbsExact.Estimates

/-! Counting the first three layers, truncated at the first marked vertex.
No orientation or choice of free ports is taken for granted by the final
obstruction theorem. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y a b z : V} {d e : ℕ} {B W : Finset V}
open scoped Classical

noncomputable def ports (G : SimpleGraph V) (w : V → V → ℕ) :=
  Finset.univ.biUnion fun S : Mark G w => S.val.toFinset

theorem port_iff : x ∈ ports G w ↔ ∃ S : Mark G w, x ∈ S.val := by
  simp [ports]

def Different (G : SimpleGraph V) (w : V → V → ℕ) (x z : V) :=
  ∀ S : Mark G w, x ∈ S.val → z ∉ S.val

def Outside {a b : V} (w : V → V → ℕ) (p : G.Walk a b) :=
  ∀ v ∈ p.support, v ∉ ports G w

def Trace (G : SimpleGraph V) (w : V → V → ℕ) (x b : V) (d : ℕ) :=
  ∃ a, G.Adj x a ∧ ∃ p : G.Walk a b, p.length ≤ d ∧ Outside w p

theorem Trace.out (h : Trace G w x b d) : b ∉ ports G w := by
  obtain ⟨_,_,p,_,hp⟩ := h
  exact hp _ p.end_mem_support

theorem Trace.mono (h : Trace G w x b d) (le : d ≤ e) : Trace G w x b e := by
  obtain ⟨a,xa,p,l,hp⟩ := h
  exact ⟨a,xa,p,l.trans le,hp⟩

theorem Trace.extend (h : Trace G w x b d) (adj : G.Adj b z) (out : z ∉ ports G w) :
    Trace G w x z (d+1) := by
  obtain ⟨a,xa,p,l,hp⟩ := h
  refine ⟨a,xa,p.append (.cons adj .nil),by simpa,?_⟩
  intro v mem
  rcases (Walk.mem_support_append_iff ..).mp mem with h | h
  · exact hp v h
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at h
  rcases h with rfl | rfl
  · exact hp _ p.end_mem_support
  · exact out

noncomputable def seen (G : SimpleGraph V) (w : V → V → ℕ) (x : V) :=
  Finset.univ.filter (fun b => Trace G w x b 2)

theorem seen_iff : b ∈ seen G w x ↔ Trace G w x b 2 := by simp [seen]

noncomputable def stop (G : SimpleGraph V) (w : V → V → ℕ) (x : V) :=
  Finset.univ.filter (fun z => z ∈ ports G w ∧ z ≠ x ∧ ∃ a, G.Adj z a ∧
    ((a = x ∧ Different G w x z) ∨ Trace G w x a 1))

theorem stop_iff : z ∈ stop G w x ↔ z ∈ ports G w ∧ z ≠ x ∧ ∃ a, G.Adj z a ∧
    ((a = x ∧ Different G w x z) ∨ Trace G w x a 1) := by simp [stop]

noncomputable def direct (G : SimpleGraph V) (w : V → V → ℕ) (x : V) :=
  Finset.univ.filter (fun z => z ∈ ports G w ∧ G.Adj x z ∧ Different G w x z)

theorem direct_iff : z ∈ direct G w x ↔ z ∈ ports G w ∧ G.Adj x z ∧ Different G w x z := by
  simp [direct]

theorem direct_sub : direct G w x ⊆ stop G w x := by
  intro z h
  obtain ⟨m,e,t⟩ := direct_iff.mp h
  exact stop_iff.mpr ⟨m,e.ne',_,e.symm,.inl ⟨rfl,t⟩⟩

/-- B is the set of designated ports and W contains the ports designated
by one-edge connections. The exclusion only concerns paths of at most six
edges. No counting conclusion is included in the hypotheses. -/
structure Scheme (G : SimpleGraph V) (w : V → V → ℕ) (B W : Finset V) : Prop where
  marked : B ⊆ ports G w
  part : W ⊆ B
  immediate : ∀ x ∈ ports G w \ B, direct G w x ⊆ W
  apart : ∀ x ∈ ports G w \ B, ∀ y ∈ ports G w \ B, x ≠ y →
    ∀ a b, G.Adj x a → G.Adj y b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≤ 4 → Outside w p → False
  spread : ∀ S : Mark G w, 2 * (B ∩ S.val.toFinset).card ≤ Nat.card S.val
  triple : ∀ S : Mark G w, Nat.card S.val = 6 → (B ∩ S.val.toFinset).card = 3 →
    (W ∩ S.val.toFinset).card ≤ 1

theorem Scheme.unique (s : Scheme G w B W)
    (hx : x ∈ ports G w \ B) (hy : y ∈ ports G w \ B)
    (u : Trace G w x z 2) (v : Trace G w y z 2) : x = y := by
  obtain ⟨a,xa,p,l,hp⟩ := u
  obtain ⟨b,yb,q,r,hq⟩ := v
  let t := p.append q.reverse
  have size : t.length ≤ 4 := by simp only [t,Walk.length_append,Walk.length_reverse]; omega
  by_contra ne
  refine s.apart x hx y hy ne a b xa yb t.bypass t.bypass_isPath
    (t.length_bypass_le_length.trans size) ?_
  intro w' hw'
  rcases (Walk.mem_support_append_iff ..).mp (t.support_bypass_subset_support hw') with h|h
  · exact hp _ h
  · exact hq _ (by simpa using h)

theorem Scheme.hit (s : Scheme G w B W) (hx : x ∈ ports G w \ B) :
    stop G w x ⊆ B := by
  intro z hz
  obtain ⟨mz,ne,a,za,t⟩ := stop_iff.mp hz
  rcases t with ⟨rfl,dif⟩|⟨b,xb,p,l,hp⟩
  · exact s.part (s.immediate _ hx (direct_iff.mpr ⟨mz,za.symm,dif⟩))
  by_contra nb
  exact s.apart _ hx _ (Finset.mem_sdiff.mpr ⟨mz,nb⟩) ne.symm _ _ xb za p.bypass
    p.bypass_isPath (by have := p.length_bypass_le_length; omega)
    (fun v h => hp v (p.support_bypass_subset_support h))

theorem Scheme.disj (s : Scheme G w B W) :
    Set.PairwiseDisjoint (↑(ports G w \ B) : Set V) (seen G w) := by
  intro x hx y hy ne
  exact Finset.disjoint_left.mpr (fun _ l r => ne (s.unique hx hy (seen_iff.mp l) (seen_iff.mp r)))

section
variable [DecidableRel G.Adj]

theorem outside_unique (cubic : ∀ v, G.degree v = 3) {S : Mark G w}
    (hz : z ∈ S.val) (e : G.Adj z a) (f : G.Adj z b)
    (oa : a ∉ S.val) (ob : b ∉ S.val) : a = b := by
  obtain ⟨m,D,_,eq⟩ := S.property
  rw [← eq] at hz oa ob
  obtain ⟨i,rfl⟩ := hz
  by_contra ne
  have big : 3 < (G.neighborFinset (D.v i)).card := by
    refine Finset.three_lt_card_iff.mpr ⟨a,b,D.v (prv i),D.v (nxt i),
      (mem_neighborFinset ..).mpr e,(mem_neighborFinset ..).mpr f,
      (mem_neighborFinset ..).mpr (D.back i),(mem_neighborFinset ..).mpr (D.adj i),
      ne,?_,?_,?_,?_,D.sides_distinct i⟩
    · exact fun k => oa ⟨_,k.symm⟩
    · exact fun k => oa ⟨_,k.symm⟩
    · exact fun k => ob ⟨_,k.symm⟩
    · exact fun k => ob ⟨_,k.symm⟩
  rw [card_neighborFinset_eq_degree, cubic] at big
  omega

theorem Scheme.stop_disj (s : Scheme G w B W) (cubic : ∀ v, G.degree v = 3) :
    Set.PairwiseDisjoint (↑(ports G w \ B) : Set V) (stop G w) := by
  intro x hx y hy ne
  refine Finset.disjoint_left.mpr ?_
  intro z hxz hyz
  obtain ⟨mz,_,a,za,xa⟩ := stop_iff.mp hxz
  obtain ⟨_,_,b,zb,yb⟩ := stop_iff.mp hyz
  obtain ⟨S,hz⟩ := port_iff.mp mz
  have out {x a : V} (u : (a = x ∧ Different G w x z) ∨ Trace G w x a 1) : a ∉ S.val := by
    intro ha
    rcases u with ⟨rfl,k⟩|t
    · exact k S ha hz
    · exact t.out (port_iff.mpr ⟨S,ha⟩)
  have same := outside_unique cubic hz za zb (out xa) (out yb)
  subst b
  rcases xa with ⟨rfl,_⟩|p <;> rcases yb with ⟨rfl,_⟩|q
  · exact ne rfl
  · exact q.out (Finset.mem_sdiff.mp hx).1
  · exact p.out (Finset.mem_sdiff.mp hy).1
  · exact ne (s.unique hx hy (p.mono (by decide)) (q.mono (by decide)))

/-- Neighbors which could lie beyond a stop at the second level. -/
noncomputable def lost (G : SimpleGraph V) [DecidableRel G.Adj] (a t : V) :=
  if G.Adj a t then (G.neighborFinset t).erase a else ∅

theorem lost_size (cubic : ∀ v, G.degree v = 3) (a t : V) : (lost G a t).card ≤ 2 := by
  unfold lost
  split
  next h =>
    rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr h.symm),
      card_neighborFinset_eq_degree, cubic]
  next => simp

theorem cover {x a : V} (adj : G.Adj x a) (oa : a ∉ ports G w)
    {p : G.Walk a z} (hp : p.IsPath) (lp : p.length ≤ 2) (np : x ∉ p.support) :
    z ∈ (seen G w x ∪ stop G w x) ∪ (stop G w x).biUnion (lost G a) := by
  have start : Trace G w x a 0 := ⟨a,adj,.nil,le_rfl,by simpa [Outside]⟩
  have last {v t : V} {d : ℕ} (h : Trace G w x v d) (l : d ≤ 1)
      (e : G.Adj v t) (n : t ≠ x) : t ∈ seen G w x ∪ stop G w x := by
    by_cases m : t ∈ ports G w
    · exact Finset.mem_union.mpr (.inr (stop_iff.mpr ⟨m,n,v,e.symm,.inr (h.mono l)⟩))
    · exact Finset.mem_union.mpr (.inl (seen_iff.mpr ((h.mono l).extend e m)))
  rw [Finset.mem_union]
  cases p with
  | nil => exact .inl (Finset.mem_union.mpr (.inl (seen_iff.mpr (start.mono (by decide)))))
  | @cons a t z e p =>
    have nt : t ≠ x := by
      intro eq
      exact np (by rw [← eq,Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
    cases p with
    | nil => exact .inl (last start (by decide) e nt)
    | @cons t v z f q =>
      have nil : q.length = 0 := by simp only [Walk.length_cons] at lp; omega
      cases q with
      | cons => simp at nil
      | nil =>
        by_cases m : t ∈ ports G w
        · have at' : t ∈ stop G w x :=
            stop_iff.mpr ⟨m,nt,a,e.symm,.inr (start.mono (by decide))⟩
          have va : z ≠ a := by
            intro eq
            exact (Walk.cons_isPath_iff .. |>.mp hp).2 (by simp [eq])
          refine .inr (Finset.mem_biUnion.mpr ⟨t,at',?_⟩)
          rw [lost,if_pos e]
          exact Finset.mem_erase.mpr ⟨va,(mem_neighborFinset ..).mpr f⟩
        · exact .inl (last (start.extend e m) le_rfl f (fun eq => np (by simp [eq])))

theorem local_count (cubic : ∀ v, G.degree v = 3) (hw : Weights w) (ha : Avoids G w)
    (hx : x ∈ ports G w) :
    7 ≤ (seen G w x).card + 3 * (stop G w x).card + 4 * (direct G w x).card := by
  obtain ⟨S,hs⟩ := port_iff.mp hx
  obtain ⟨m,D,small,eq⟩ := S.property
  rw [← eq] at hs
  obtain ⟨i,rfl⟩ := hs
  obtain ⟨a,e,out⟩ := third cubic hw ha small i
  by_cases hits : a ∈ ports G w
  · have dif : Different G w (D.v i) a := by
      intro T h
      have te : T = S := by
        by_contra ne
        exact Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha ne) h
          (by rw [← eq]; exact D.vertex i)
      rw [te,← eq]
      exact out
    have d : a ∈ direct G w (D.v i) := direct_iff.mpr ⟨hits,e,dif⟩
    have := Finset.card_pos.mpr (show (direct G w (D.v i)).Nonempty from ⟨a,d⟩)
    have := Finset.card_pos.mpr (show (stop G w (D.v i)).Nonempty from ⟨a,direct_sub d⟩)
    omega
  let B' := (G.neighborFinset a).erase (D.v i)
  have h : Clear G 2 := clear_two hw ha
  have bound : 7 ≤ (fan G a B' 2).card := by
    have cnt := growth cubic h a _ (Finset.erase_subset (D.v i) _)
    rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr e.symm),
      card_neighborFinset_eq_degree, cubic] at cnt
    exact cnt
  let A := seen G w (D.v i)
  let T := stop G w (D.v i)
  let L := T.biUnion (lost G a)
  have inc : fan G a B' 2 ⊆ (A ∪ T) ∪ L := by
    intro z hz
    obtain ⟨p,hp,lp,np⟩ := branch h e hz
    exact cover e hits hp lp np
  have hl : L.card ≤ T.card*2 := by
    have le := Finset.sum_le_sum (s := T) (fun t _ => lost_size cubic a t)
    simp only [Finset.sum_const,smul_eq_mul] at le
    exact (Finset.card_biUnion_le ..).trans le
  have h1 := Finset.card_union_le A T
  have h2 := Finset.card_union_le (A ∪ T) L
  have h3 := Finset.card_le_card inc
  change 7 ≤ A.card + 3*T.card + _
  omega

/-- Bound the total tree loss by charging each stopped branch to its
first marked vertex. A stop can be charged by only one free port. -/
theorem Scheme.global_count (s : Scheme G w B W) (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) :
    8 * (ports G w).card ≤ Fintype.card V + 10*B.card + 4*W.card := by
  let M := ports G w
  let F := M \ B
  have fd : F.card = M.card - B.card := Finset.card_sdiff_of_subset s.marked
  have lb := Finset.card_le_card s.marked
  have hd := s.stop_disj cubic
  have dis : Set.PairwiseDisjoint (↑F : Set V) (direct G w) := by
    intro x hx y hy ne
    exact Disjoint.mono direct_sub direct_sub (hd hx hy ne)
  have u : (∑ x ∈ F, (seen G w x).card) + M.card ≤ Fintype.card V := by
    have sep : Disjoint (F.biUnion (seen G w)) M := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz mem
      obtain ⟨x,_,seen'⟩ := Finset.mem_biUnion.mp hz
      exact (seen_iff.mp seen').out mem
    rw [← Finset.card_biUnion s.disj, ← Finset.card_union_of_disjoint sep]
    exact Finset.card_le_univ _
  have t : (∑ x ∈ F, (stop G w x).card) ≤ B.card := by
    rw [← Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_biUnion.mp hz
    exact s.hit hx hxz
  have a : (∑ x ∈ F, (direct G w x).card) ≤ W.card := by
    rw [← Finset.card_biUnion dis]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_biUnion.mp hz
    exact s.immediate x hx hxz
  have sum := Finset.sum_le_sum (s := F) (fun x hx =>
    local_count cubic hw ha (Finset.mem_sdiff.mp hx).1)
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  change 8*M.card ≤ _
  omega

theorem parts (cubic : ∀ v, G.degree v = 3) (hw : Weights w) (ha : Avoids G w)
    {A : Finset V} (sub : A ⊆ ports G w) :
    (∑ S : Mark G w, (A ∩ S.val.toFinset).card) = A.card := by
  let P := fun S : Mark G w => A ∩ S.val.toFinset
  have d : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Mark G w)) : Set (Mark G w)) P := by
    intro S _ T _ ne
    have sep := Mark.disjoint (fun v => (cubic v).le) hw ha ne
    exact Finset.disjoint_left.mpr (fun _ l r => Set.disjoint_left.mp sep
      (Set.mem_toFinset.mp (Finset.mem_inter.mp l).2) (Set.mem_toFinset.mp (Finset.mem_inter.mp r).2))
  have eq : Finset.univ.biUnion P = A := by
    ext x
    constructor
    · intro h
      obtain ⟨_,_,h'⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp h').1
    · intro h
      obtain ⟨S,hS⟩ := port_iff.mp (sub h)
      exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,Finset.mem_inter.mpr ⟨h, Set.mem_toFinset.mpr hS⟩⟩
  exact (Finset.card_biUnion d).symm.trans (congrArg Finset.card eq)

/-- The remaining input for E is the selection of ports, without any
hypothesis on the numbers of vertices in their trees. -/
theorem Scheme.few (s : Scheme G w B W) (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) : FewMarks G w := by
  have each (S : Mark G w) :
      12 + 10*(B ∩ S.val.toFinset).card + 4*(W ∩ S.val.toFinset).card ≤
      8 * ((ports G w) ∩ S.val.toFinset).card := by
    have small : W ∩ S.val.toFinset ⊆ B ∩ S.val.toFinset :=
      Finset.inter_subset_inter s.part (Finset.Subset.refl _)
    have m : S.val.toFinset ⊆ ports G w :=
      fun v h => port_iff.mpr ⟨S,Set.mem_toFinset.mp h⟩
    rw [Finset.inter_eq_right.mpr m,Set.toFinset_card, ← Nat.card_eq_fintype_card]
    have bound := HobbsExact.Ports.tree_budget (Mark.card hw ha S) (s.spread S)
      (Finset.card_le_card small) (s.triple S)
    split at bound <;> omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun S _ => each S)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at sum
  rw [parts cubic hw ha s.marked, parts cubic hw ha (s.part.trans s.marked),
    parts cubic hw ha (Finset.Subset.refl _)] at sum
  have := s.global_count cubic hw ha
  unfold FewMarks
  omega

end

/-- A genuine obstruction to the power-cycle statement yields either a
failure of port selection, a middle failure, or a failure at a bounded scale. -/
theorem refined [Nonempty V] [DecidableRel G.Adj]
    (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (hc : ¬HasPowerCycle G) :
    let H := Tri.graph G
    let u := Tri.weight (G := G)
    (4 ≤ Fintype.card (Mark H u) ∧ ¬ ∃ B W, Scheme H u B W) ∨
      ¬MiddleEstimate H u ∨
      ∃ k J, 5 ≤ k ∧ 2^k < 2*Fintype.card (Tri G) ∧
        Keeps H J u ∧ High J u (2^k) ∧ ¬LargeEstimate J u k := by
  classical
  dsimp only
  rcases counterexample hd hf hc with bad | bad | ⟨k,J,hk,keep,hi,bad⟩
  · left
    constructor
    · have := (obstruction hd hf hc).1
      omega
    · rintro ⟨B,W,s⟩
      exact bad.not_ge (s.few (Tri.cubic hd hf (noFour hc)) Tri.weights (Tri.avoids hf hc))
  · right; left
    rintro ⟨D,F,span,rate⟩
    exact (bad D F span).not_ge rate
  · right; right
    have fails : ¬ LargeEstimate J Tri.weight k := by
      rintro ⟨F,span,rate⟩
      exact (bad F span).not_ge rate
    refine ⟨k,J,hk,?_,keep,hi,fails⟩
    by_contra! big
    have forest := high_acyclic Tri.weights hi big
    let C := shortPart J Tri.weight (2^(k+1))
    have ac : C.IsAcyclic := forest_mono (shortPart_le ..) forest
    have sp : Spans C C Tri.weight := ⟨Keeps.refl ..,ac,rfl⟩
    exact fails ⟨C,sp,by simp [cost,C]⟩

#print axioms Hobbs.Expansion.Scheme.few
#print axioms Hobbs.Expansion.refined

end Hobbs.Expansion
