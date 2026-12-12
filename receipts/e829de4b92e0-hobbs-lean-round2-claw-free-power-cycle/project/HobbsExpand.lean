import Hobbs.ProofGap
import Hobbs.Middle

/-! Three layers from a marked cycle and a lower bound on the order of
the triangle graph. All paths and all counts concern actual vertices. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {d m : ℕ} {x y z : V}

def Clear (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ {x : V} (c : G.Walk x x), c.IsCycle → 2*d < c.length

theorem Clear.unique (h : Clear G d) {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (lp : p.length ≤ d) (lq : q.length ≤ d) :
    p = q := by
  by_contra ne
  obtain ⟨a, _, _, c, hc, len⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  have := h c hc
  omega

section
variable [Fintype V] [DecidableRel G.Adj]
open scoped Classical

/-- The portion of the ball reached by starting in one of the allowed directions. -/
noncomputable def fan (G : SimpleGraph V) (x : V) (B : Finset V) (d : ℕ) : Finset V :=
  Finset.univ.filter (fun z => ∃ p : G.Walk x z, p.IsPath ∧ p.length ≤ d ∧
    (0 < p.length → p.getVert 1 ∈ B))

omit [DecidableRel G.Adj] in
theorem mem_fan {B : Finset V} :
    z ∈ fan G x B d ↔ ∃ p : G.Walk x z, p.IsPath ∧ p.length ≤ d ∧
      (0 < p.length → p.getVert 1 ∈ B) := by
  simp [fan]

theorem center (G : SimpleGraph V) (x : V) (B : Finset V) (d : ℕ) :
    x ∈ fan G x B d :=
  mem_fan.mpr ⟨.nil, by simp, by simp, by simp⟩

theorem branch (hd : Clear G d) (e : G.Adj x y)
    (hz : z ∈ fan G y ((G.neighborFinset y).erase x) d) :
    ∃ p : G.Walk y z, p.IsPath ∧ p.length ≤ d ∧ x ∉ p.support := by
  obtain ⟨p, hp, lp, h⟩ := mem_fan.mp hz
  refine ⟨p,hp,lp,?_⟩
  intro hx
  let q := p.takeUntil x hx
  have pos : 1 ≤ q.length := by
    by_contra! hh
    have := q.getVert_of_length_le (Nat.eq_zero_of_le_zero (by omega : q.length ≤ 0)).le
    exact e.ne' (by simpa using this)
  have le : q.length ≤ d := (p.length_takeUntil_le_length hx).trans lp
  have eq : q = .cons e.symm .nil :=
    hd.unique (hp.takeUntil hx) (by simp [e.ne']) le (by simpa using pos.trans le)
  have snd : p.getVert 1 = x := by
    rw [← Walk.getVert_takeUntil hx pos, show p.takeUntil x hx = _ from eq]
    simp
  exact (Finset.mem_erase.mp (h (pos.trans (p.length_takeUntil_le_length hx)))).1 snd

theorem growth (cubic : ∀ v, G.degree v = 3) (hd : Clear G d) (x : V)
    (B : Finset V) (hb : B ⊆ G.neighborFinset x) :
    1 + B.card * (2^d-1) ≤ (fan G x B d).card := by
  induction d generalizing x B with
  | zero =>
    simpa using Finset.card_pos.mpr (show (fan G x B 0).Nonempty from ⟨x,center ..⟩)
  | succ d ih =>
    have h' : Clear G d := fun c hc => by have := hd c hc; omega
    let F (y : V) := fan G y ((G.neighborFinset y).erase x) d
    have walk (y : V) (hy : y ∈ B) (z : V) (hz : z ∈ F y) :
        ∃ p : G.Walk x z, p.IsPath ∧ p.length ≤ d+1 ∧ 0 < p.length ∧ p.getVert 1 = y := by
      have e := (mem_neighborFinset ..).mp (hb hy)
      obtain ⟨p,hp,lp,n⟩ := branch h' e hz
      exact ⟨.cons e p, (Walk.cons_isPath_iff ..).mpr ⟨hp,n⟩,
        by simpa, by simp, by simp⟩
    have dis : Set.PairwiseDisjoint (↑B : Set V) F := by
      intro y hy t ht ne
      refine Finset.disjoint_left.mpr ?_
      intro z yz tz
      obtain ⟨p,hp,lp,_,py⟩ := walk y hy z yz
      obtain ⟨q,hq,lq,_,qt⟩ := walk t ht z tz
      exact ne (py.symm.trans ((congrArg (fun a => a.getVert 1) (hd.unique hp hq lp lq)).trans qt))
    have no : x ∉ B.biUnion F := by
      intro hx
      obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨p,hp,_,pos,_⟩ := walk y hy x hxy
      have := (Walk.isPath_iff_nil.mp hp).length_eq_zero
      omega
    have sub : insert x (B.biUnion F) ⊆ fan G x B (d+1) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact center ..
      obtain ⟨y,hy,hzy⟩ := Finset.mem_biUnion.mp h
      obtain ⟨p,hp,lp,_,eq⟩ := walk y hy z hzy
      exact mem_fan.mpr ⟨p,hp,lp,fun _ => eq.symm ▸ hy⟩
    have each : ∀ y ∈ B, 2^(d+1)-1 ≤ (F y).card := by
      intro y hy
      have e := ((mem_neighborFinset ..).mp (hb hy)).symm
      have bound := ih h' y _ (Finset.erase_subset x (G.neighborFinset y))
      rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr e),
        card_neighborFinset_eq_degree, cubic] at bound
      have : 0 < (2:ℕ)^d := by positivity
      unfold F
      rw [pow_succ]
      omega
    have cnt := Finset.sum_le_sum each
    simp only [Finset.sum_const, smul_eq_mul] at cnt
    have got := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem no, Finset.card_biUnion dis] at got
    omega

end

variable {D : Ring G m} {i j : Fin m}

/-- If a simple path starts on D, immediately leaves D and has at most six
edges, then the only vertex of D in its support is its starting point. -/
theorem leave (hw : Weights w) (ha : Avoids G w) (small : D.mass w ≤ 16)
    {p : G.Walk (D.v i) z} (hp : p.IsPath) (lp : p.length ≤ 6)
    (out : p.getVert 1 ∉ D.vertices) (meets : D.v j ∈ p.support) : i = j := by
  classical
  by_contra ne
  have hl := p.length_takeUntil_le_length meets
  have ret := p.getVert_length_takeUntil meets
  let S := (Finset.range (p.length+1)).filter (fun a =>
    0 < a ∧ p.getVert a ∈ D.vertices)
  have mem (a : ℕ) : a ∈ S ↔ a ≤ p.length ∧ 0 < a ∧ p.getVert a ∈ D.vertices := by
    simp [S]
  have nonempty : S.Nonempty := by
    have t : 0 < (p.takeUntil (D.v j) meets).length := by
      by_contra! f
      rw [show (p.takeUntil (D.v j) meets).length = 0 by omega, Walk.getVert_zero] at ret
      exact ne (D.inj ret)
    exact ⟨_,(mem _).mpr ⟨hl,t,j,ret.symm⟩⟩
  obtain ⟨l,hl',mn⟩ := Finset.exists_min_image S id nonempty
  obtain ⟨le,pos,b,hb⟩ := (mem l).mp hl'
  have lo : 2 ≤ l := by
    by_contra! h
    rw [show l = 1 by omega] at hb
    exact out ⟨b,hb⟩
  let Q : Chain G l := {
    v := fun a => p.getVert a.val
    inj := fun a b e => Fin.ext (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) e)
    adj := fun a => p.adj_getVert_succ (by simp only [Fin.val_castSucc]; omega) }
  have ex : D.Excursion i b Q := by
    have first : Q.start = D.v i := by simp [Q, Chain.start]
    have last : Q.finish = D.v b := hb.symm
    refine ⟨?_,lo,first,last,?_⟩
    · intro eq
      have e : (0 : Fin (l+1)) = Fin.last l := Q.inj (first.trans ((congrArg D.v eq).trans last.symm))
      have := congrArg Fin.val e
      simp at this
      omega
    · intro s hs ht hits
      have : l ≤ s.val := mn _ ((mem s.val).mpr ⟨by omega,hs,hits⟩)
      omega
  have := (ex.lower hw ha small).1
  have := Q.cost_le hw
  omega

/-- Two different ports on the same marked ring cannot reach the same vertex
in three outward steps. Loop removal is only applied after the initial edge. -/
theorem collision (hw : Weights w) (ha : Avoids G w) (small : D.mass w ≤ 16)
    {a b : V} (e : G.Adj (D.v i) a) (f : G.Adj (D.v j) b)
    (oa : a ∉ D.vertices) (ob : b ∉ D.vertices)
    {p : G.Walk a z} {q : G.Walk b z}
    (_hp : p.IsPath) (hq : q.IsPath) (lp : p.length ≤ 2) (lq : q.length ≤ 2)
    (np : D.v i ∉ p.support) (nq : D.v j ∉ q.support) : i = j := by
  classical
  by_contra ne
  let r := Walk.cons f q
  have hr : r.IsPath := (Walk.cons_isPath_iff ..).mpr ⟨hq,nq⟩
  have lr : r.length ≤ 3 := by simp only [r, Walk.length_cons]; omega
  have miss : D.v i ∉ r.support := fun mem =>
    ne (leave hw ha small hr (by omega) (by simpa [r] using ob) mem).symm
  let t := p.append r.reverse
  have nt : D.v i ∉ t.bypass.support := by
    intro mem
    rcases (Walk.mem_support_append_iff ..).mp (t.support_bypass_subset_support mem) with h|h
    · exact np h
    · exact miss (by simpa using h)
  have size : t.length ≤ 5 := by simp only [t,Walk.length_append,Walk.length_reverse]; omega
  have hh : (Walk.cons e t.bypass).IsPath := (Walk.cons_isPath_iff ..).mpr ⟨t.bypass_isPath,nt⟩
  exact ne (leave hw ha small hh (by
    have := t.length_bypass_le_length
    rw [Walk.length_cons]
    omega) (by simpa using oa) (Walk.end_mem_support _))

theorem clear_two (hw : Weights w) (ha : Avoids G w) : Clear G 2 := by
  intro v c hc
  have := weighted_girth hw ha (Ring.ofWalk hc)
  have := ((Ring.ofWalk hc).mass_bounds w hw).2
  omega

section
variable [Fintype V] [DecidableRel G.Adj]
open scoped Classical

theorem third (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (small : D.mass w ≤ 16) (i : Fin m) :
    ∃ a : V, G.Adj (D.v i) a ∧ a ∉ D.vertices := by
  by_contra! h
  have sub : G.neighborFinset (D.v i) ⊆ {D.v (nxt i), D.v (prv i)} := by
    intro a mem
    have e := (mem_neighborFinset ..).mp mem
    obtain ⟨j,rfl⟩ := h a e
    rcases Ring.induced_marked hw ha small e with rfl | rfl <;> simp
  have := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree, cubic] at this
  have := Finset.card_insert_le (D.v (nxt i)) ({D.v (prv i)} : Finset V)
  simp only [Finset.card_singleton] at this
  omega

/-- Each port has a disjoint set of seven external vertices, with a simple
path of at most three edges from that port to every vertex in the set. -/
theorem three_layers (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (small : D.mass w ≤ 16) :
    ∃ B : Fin m → Finset V,
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) B ∧
      ∀ i, 7 ≤ (B i).card ∧ ∀ z ∈ B i, z ∉ D.vertices ∧
        ∃ p : G.Walk (D.v i) z, p.IsPath ∧ p.length ≤ 3 := by
  choose a e out using third cubic hw ha small
  let B := fun i => fan G (a i) ((G.neighborFinset (a i)).erase (D.v i)) 2
  have h : Clear G 2 := clear_two hw ha
  refine ⟨B, ?_, ?_⟩
  · intro i _ j _ ne
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨p,hp,lp,np⟩ := branch h (e i) hz
    obtain ⟨q,hq,lq,nq⟩ := branch h (e j) hz'
    exact ne (collision hw ha small (e i) (e j) (out i) (out j) hp hq lp lq np nq)
  · intro i
    constructor
    · have cnt := growth cubic h (a i) _ (Finset.erase_subset (D.v i) _)
      rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr (e i).symm),
        card_neighborFinset_eq_degree, cubic] at cnt
      exact cnt
    intro z hz
    obtain ⟨p,hp,lp,np⟩ := branch h (e i) hz
    have hc := (Walk.cons_isPath_iff (e i) p).mpr ⟨hp,np⟩
    have lc : (Walk.cons (e i) p).length ≤ 3 := by rw [Walk.length_cons]; omega
    refine ⟨?_, _,hc,lc⟩
    rintro ⟨j,eq⟩
    have meets : D.v j ∈ (Walk.cons (e i) p).support := by rw [eq]; exact Walk.end_mem_support _
    have same : i = j := leave hw ha small hc (by omega) (by simpa using out i) meets
    exact np (by rw [show D.v i = z from (congrArg D.v same).trans eq]; exact p.end_mem_support)

theorem neighborhood (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (small : D.mass w ≤ 16) :
    ∃ T : Finset V, 8*m ≤ T.card ∧ ∀ z ∈ T, ∃ i, ∃ p : G.Walk (D.v i) z, p.length ≤ 3 := by
  obtain ⟨B,dis,b⟩ := three_layers cubic hw ha small
  let A := Finset.univ.biUnion B
  have dj : Disjoint D.vertices.toFinset A := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨i,_,zi⟩ := Finset.mem_biUnion.mp h
    exact (b i).2 z zi |>.1 (Set.mem_toFinset.mp hz)
  have vl : D.vertices.toFinset.card = m := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, D.vertex_count]
  have bl : 7*m ≤ A.card := by
    unfold A
    rw [Finset.card_biUnion dis]
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (b i).1)
    simpa [Nat.mul_comm] using this
  refine ⟨D.vertices.toFinset ∪ A, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint dj,vl]; omega
  · intro z h
    rcases Finset.mem_union.mp h with left | right
    · obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp left
      exact ⟨i,.nil,by simp⟩
    · obtain ⟨i,_,hz⟩ := Finset.mem_biUnion.mp right
      obtain ⟨_,p,_,le⟩ := (b i).2 z hz
      exact ⟨i,p,le⟩

theorem no_marks [Nonempty V] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (high : High G w 16) : 46 ≤ Fintype.card V := by
  have hd : Clear G 4 := by
    intro v c hc
    have := high (Ring.ofWalk hc)
    have := ((Ring.ofWalk hc).mass_bounds w hw).2
    omega
  obtain ⟨x⟩ := ‹Nonempty V›
  have cnt := (growth cubic hd x _ (Finset.Subset.refl _)).trans (Finset.card_le_univ _)
  rw [card_neighborFinset_eq_degree, cubic] at cnt
  exact cnt

theorem order [Nonempty V] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) : 40 ≤ Fintype.card V := by
  by_cases hi : High G w 16
  · exact le_trans (by decide : 40 ≤ 46) (no_marks cubic hw hi)
  unfold High at hi
  push Not at hi
  obtain ⟨n,Y,hy⟩ := hi
  obtain ⟨T,ht,_⟩ := neighborhood cubic hw ha hy
  have := short_cases hw ha Y hy
  have := Finset.card_le_univ T
  omega

end

section
variable [Fintype V] [DecidableRel G.Adj]
open scoped Classical

/-- Charge one corner at each original vertex to that vertex. Charge each
additional corner to an edge of the forest of weight-one adjacencies. -/
theorem corner_formula (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (hc : ¬HasPowerCycle G) :
    3 * Fintype.card (Tri G) = Fintype.card V + size (units (Tri.graph G) Tri.weights) := by
  choose root first using Tri.through hd hf
  let U := units (Tri.graph G) Tri.weights
  let C := (T : Tri G) × ↥T.val
  have unit (T : Tri G) (x : V) (tx : x ∈ T) (ne : T ≠ root x) :
      s(T,root x) ∈ U.edgeSet :=
    (Tri.shared_iff hf (noFour hc) ne).mpr ⟨x,tx,first x⟩
  let f : C → V ⊕ U.edgeSet := fun ⟨T,⟨x,tx⟩⟩ =>
    if h : T = root x then .inl x else .inr ⟨s(T,root x),unit T x tx h⟩
  have uniq {T W : Tri G} {x y : V} (ne : T ≠ W)
      (tx : x ∈ T) (wx : x ∈ W) (ty : y ∈ T) (wy : y ∈ W) : x = y :=
    Classical.byContradiction fun h => ne (Tri.eq_of_pair (noFour hc) tx ty wx wy h)
  have inj : Function.Injective f := by
    rintro ⟨T,⟨x,tx⟩⟩ ⟨W,⟨y,wy⟩⟩ eq
    dsimp [f] at eq
    split_ifs at eq with h k k
    · have := Sum.inl.inj eq
      subst y T W
      rfl
    · have e : s(T,root x) = s(W,root y) := congrArg Subtype.val (Sum.inr.inj eq)
      rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
      · subst W
        have e' : x = y := uniq h tx (first x) wy (b.symm ▸ first y)
        subst y
        rfl
      · have e' : x = y := uniq h tx (first x) (a.symm ▸ first y) (b.symm ▸ wy)
        exact (h (a.trans (congrArg root e'.symm))).elim
  have surj : Function.Surjective f := by
    rintro (x | ⟨e,h⟩)
    · exact ⟨⟨root x, x, first x⟩, by simp [f]⟩
    · induction e using Sym2.inductionOn with
      | _ T W =>
        have a : U.Adj T W := h
        obtain ⟨x,tx,wx⟩ := (Tri.shared_iff hf (noFour hc) a.ne).mp a
        by_cases k : T = root x
        · have kw : W ≠ root x := fun h => a.ne (k.trans h.symm)
          refine ⟨⟨W,x,wx⟩,?_⟩
          dsimp [f]
          rw [dif_neg kw]
          apply congrArg Sum.inr
          exact Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨rfl,k.symm⟩))
        · have kw : W = root x :=
            Tri.other_triangle_unique hf (noFour hc) tx wx (first x) a.ne k
          refine ⟨⟨T,x,tx⟩,?_⟩
          dsimp [f]
          rw [dif_neg k]
          apply congrArg Sum.inr
          exact Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨rfl,kw.symm⟩))
  have bound := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  have c : Fintype.card C = 3 * Fintype.card (Tri G) := by
    simp [C,Fintype.card_sigma,Tri.card,Nat.mul_comm]
  rw [c,Fintype.card_sum] at bound
  unfold size
  rw [Nat.card_eq_fintype_card]
  exact bound

variable [Nonempty V]

theorem obstruction (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (hc : ¬HasPowerCycle G) :
    40 ≤ Fintype.card (Tri G) ∧ 2 * Fintype.card (Tri G) < Fintype.card V := by
  let : Nonempty (Tri G) := Tri.nonempty hd hf
  have ha := Tri.avoids hf hc
  have lb := order (Tri.cubic hd hf (noFour hc)) Tri.weights ha
  have ft := forest_size (unit_forest Tri.weights ha)
  have := corner_formula hd hf hc
  omega

theorem few_triangles (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G)
    (small : Fintype.card (Tri G) < 40) : HasPowerCycle G := by
  by_contra hc
  exact (Nat.not_lt.mpr (obstruction hd hf hc).1) small

theorem up_to_eighty (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G)
    (small : Fintype.card V ≤ 80) : HasPowerCycle G := by
  by_contra hc
  obtain ⟨a,b⟩ := obstruction hd hf hc
  omega

end

#print axioms Hobbs.Expansion.up_to_eighty

section
variable [Fintype V] [DecidableRel G.Adj]
open scoped Classical

noncomputable def incidence (G : SimpleGraph V) (x : V) :=
  Finset.univ.filter (fun T : Tri G => x ∈ T.val)

omit [DecidableRel G.Adj] in
theorem inc_iff {T : Tri G} : T ∈ incidence G x ↔ x ∈ T := by
  simp [incidence]; rfl

theorem degree_cases (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (h4 : NoFour G) (x : V) :
    (G.degree x = 3 ∧ (incidence G x).card = 1) ∨
    (G.degree x = 4 ∧ (incidence G x).card = 2) := by
  obtain ⟨T,tx⟩ := Tri.through hd hf x
  obtain ⟨y,xy,ny⟩ := Tri.outside hd tx
  have base {U : Tri G} (ux : x ∈ U) : U.val.erase x ⊆ G.neighborFinset x := by
    intro v hv
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hv
    exact (mem_neighborFinset ..).mpr (Tri.adj ux m n.symm)
  by_cases h : ∃ z, G.Adj x z ∧ G.Adj y z
  · right
    obtain ⟨z,xz,yz⟩ := h
    obtain ⟨U,ux,uy,_⟩ := Tri.mk_three xy xz yz
    have ne : T ≠ U := fun e => ny (e.symm ▸ uy)
    have dj : Disjoint (T.val.erase x) (U.val.erase x) := by
      refine Finset.disjoint_left.mpr ?_
      intro v l r
      obtain ⟨nv,tv⟩ := Finset.mem_erase.mp l
      exact ne (Tri.eq_of_pair h4 tx tv ux (Finset.mem_erase.mp r).2 nv.symm)
    have cover : G.neighborFinset x = T.val.erase x ∪ U.val.erase x := by
      apply Finset.Subset.antisymm _ (Finset.union_subset (base tx) (base ux))
      intro v hv
      have xv := (mem_neighborFinset ..).mp hv
      by_cases tv : v ∈ T
      · exact Finset.mem_union.mpr (.inl (Finset.mem_erase.mpr ⟨xv.ne',tv⟩))
      refine Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr ⟨xv.ne',?_⟩))
      by_cases e : y = v
      · exact e ▸ uy
      exact Tri.mem_of_adj h4 ux uy xy.ne xv (Tri.outside_adj hf h4 tx xy xv ny tv e)
    have inc : incidence G x = {T,U} := by
      ext W
      rw [inc_iff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro wx
        by_cases wt : W = T
        · exact Or.inl wt
        exact .inr (Tri.other_triangle_unique hf h4 tx wx ux (Ne.symm wt) ne)
      · rintro (rfl|rfl) <;> assumption
    rw [← card_neighborFinset_eq_degree,cover,Finset.card_union_of_disjoint dj,
      Finset.card_erase_of_mem tx,Finset.card_erase_of_mem ux,T.card,U.card,inc]
    simp [ne]
  · left
    have bare : Tri.Bare G x y := ⟨xy,fun z u v => h ⟨z,u,v⟩⟩
    have upper : G.neighborFinset x ⊆ insert y (T.val.erase x) := by
      intro v hv
      have xv := (mem_neighborFinset ..).mp hv
      by_cases t : v ∈ T
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨xv.ne',t⟩))
      exact Finset.mem_insert.mpr (.inl (bare.only hf h4 tx xv t).symm)
    have bd := (Finset.card_le_card upper).trans (Finset.card_insert_le ..)
    rw [card_neighborFinset_eq_degree,Finset.card_erase_of_mem tx,T.card] at bd
    have inc : incidence G x = {T} := by
      ext W
      rw [inc_iff,Finset.mem_singleton]
      exact ⟨fun wx => bare.equal hf h4 wx tx,fun e => e.symm ▸ tx⟩
    exact ⟨by have := hd x; omega,by simp [inc]⟩

def fours (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Finset.univ.filter (fun v => G.degree v = 4)

theorem count_degrees (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (h4 : NoFour G) :
    3*Fintype.card (Tri G) = Fintype.card V + (fours G).card := by
  let a (x : V) (T : Tri G) : ℕ := if x ∈ T.val then 1 else 0
  have atV (x : V) : (∑ T, a x T) = 1 + (if G.degree x = 4 then 1 else 0 : ℕ) := by
    have eq : (∑ T, a x T) = (incidence G x).card := by simp [incidence,a]
    rcases degree_cases hd hf h4 x with ⟨e,h⟩ | ⟨e,h⟩ <;> simp [eq,e,h]
  have atT (T : Tri G) : (∑ x, a x T) = 3 := by simp [a, T.card]
  have eq := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := a)
  simp_rw [atV,atT] at eq
  simpa [Finset.sum_add_distrib, fours, Nat.mul_comm] using eq.symm

variable [Nonempty V]

theorem degree_obstruction (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G)
    (hc : ¬HasPowerCycle G) :
    120 ≤ Fintype.card V + (fours G).card ∧ 2*(fours G).card + 3 ≤ Fintype.card V := by
  obtain ⟨u,v⟩ := obstruction hd hf hc
  have := count_degrees hd hf (noFour hc)
  omega

theorem few_corners (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G)
    (small : Fintype.card V + (fours G).card ≤ 119) : HasPowerCycle G := by
  by_contra hc
  have := degree_obstruction hd hf hc
  omega

theorem many_fours (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G)
    (many : Fintype.card V ≤ 2*(fours G).card + 2) : HasPowerCycle G := by
  by_contra hc
  have := degree_obstruction hd hf hc
  omega

/-- This covers all orders, and allows vertices of degree greater than four. -/
theorem many_high_degree (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G)
    (many : Fintype.card V ≤ 2*(Finset.univ.filter (fun v => 4 ≤ G.degree v)).card + 2) :
    HasPowerCycle G := by
  by_contra hc
  have eq : Finset.univ.filter (fun v => 4 ≤ G.degree v) = fours G := by
    ext v
    rcases degree_cases hd hf (noFour hc) v with ⟨e,_⟩|⟨e,_⟩ <;> simp [fours,e]
  rw [eq] at many
  exact hc (many_fours hd hf many)

theorem cubic_small (hd : ∀ v, G.degree v = 3) (hf : ClawFree G)
    (small : Fintype.card V ≤ 119) : HasPowerCycle G := by
  apply few_corners (fun v => (hd v).ge) hf
  simpa [fours,hd] using small

end
#print axioms Hobbs.Expansion.corner_formula
#print axioms Hobbs.Expansion.degree_obstruction
#print axioms Hobbs.Expansion.many_fours
#print axioms Hobbs.Expansion.many_high_degree
#print axioms Hobbs.Expansion.cubic_small

end Hobbs.Expansion
