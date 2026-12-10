import HeZhangSphere.Takeover222CompleteMiddleTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private Branch222.SourceRhombusOnWalk.move Branch222.RelayWalk.start_head Branch222.RelayWalk.last_slot Branch222.RelayWalk.join
  arrival_ascending_data rooted_arm_walk ascending_lists_bounds
  two_thirds_higher strand_not_high_white from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Read every edge of an increasing trace in order, without erasing
any of the moves recorded on the path. -/
theorem RankedTracedPath.walk {allowed : Edge G → Prop} {c : Face G → ZMod 3}
    {i j : ZMod 3} {x y : Face G} (path : RankedTracedPath P r allowed c i j x y) :
    ∃ vs es, RelayWalk P r c i j x y vs es ∧
      vs.map (relayRank P r c j) = List.range' (relayRank P r c j x) (es.length+1) ∧
      (∀ e ∈ es, allowed e) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[_],[],.nil _,by simp,by simp⟩
  | @head u v first _ ih =>
    obtain ⟨vs,es,tail,span,allowedTail⟩ := ih
    obtain ⟨⟨e,side,tag,on⟩,rise⟩ := first
    refine ⟨u::vs,e::es,.cons side tag tail,by simp [span,List.range'_succ,rise],?_⟩
    intro d dm
    rcases List.mem_cons.mp dm with rfl|rest
    · exact on
    · exact allowedTail d rest

/-- The increasing part of an inward strand retains the actual old
and new endpoints of each of its moves. -/
theorem strand_ranked_edges {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p : Face G} (tag : c q = j)
    (a : Strand P r q (corner p)) :
    RankedTracedPath P r (fun e => StrandTraceEdge P r (height P r (corner q)) (corner p) e ∧ TerminalEdgeFrom P r q p e) c i j q p := by
  generalize eq : corner p = dest at a
  induction a with
  | peak => cases eq; exact .refl
  | blackEnd | whiteEnd => cases eq
  | @extend q t b w dest move more ih =>
    obtain ⟨color,_,head,_,_,_⟩ := inward_ranked_traced_arcs P r move proper ij tag
    have tail := ih color eq
    subst dest
    have head' : RankedTracedPath P r (fun e => StrandTraceEdge P r (height P r (corner q)) (corner p) e ∧
        TerminalEdgeFrom P r q p e) c i j q t :=
      head.mono (fun _ _ ⟨⟨e,side,step,hit,_⟩,rank⟩ =>
        ⟨⟨e,side,step,⟨_,_,_,_,move,le_rfl,more,hit⟩,fun new side => by
          obtain ⟨_,atW,there⟩ := hit.2.resolve_left (fun h => new h.1)
          exact terminal_tip_contact P r proper move more atW there side⟩,rank⟩)
    have lift : height P r (corner q) ≤ height P r (corner t) := by have := move.rise; omega
    exact head'.trans (tail.mono (fun _ _ ⟨⟨e,side,step,⟨_,_,_,_,m,low,rest,tr⟩,tip⟩,rank⟩ =>
      ⟨⟨e,side,step,⟨_,_,_,_,m,lift.trans low,rest,tr⟩,tip.prepend P r move⟩,rank⟩))

/-- Either an edge stays in the saddle's bounded neighborhood or
belongs to one actual move on the inward route to the outer peak. -/
def OuterSourceEdge (v : Fin n) (p : Face G) (e : Edge G) : Prop :=
  (∀ q ∈ sides e, height P r (corner q) ≤ 6*(level P r v+1)) ∨
  StrandTraceEdge P r 0 (corner p) e

/-- Above the saddle entry band, a source addition at the outer cap
has the same seed as its complete ordered strand. -/
def OuterSourceEdgeWithTip (v : Fin n) (seed p : Face G) (e : Edge G) : Prop :=
  OuterSourceEdge P r v p e ∧
    (6*(level P r v+1) < height P r (corner p) → TerminalEdgeFrom P r seed p e)

private theorem bounded_source_misses_tip {v : Fin n} {e : Edge G} {seed p : Face G}
    (bound : ∀ q ∈ sides e, height P r (corner q) ≤ 6*(level P r v+1)) :
    OuterSourceEdgeWithTip P r v seed p e :=
  ⟨.inl bound,fun high _ side => (not_le_of_gt high (bound p side)).elim⟩

private theorem traced_source_extend {allowed : Edge G → Prop} {c : Face G → ZMod 3}
    {i j : ZMod 3} {x y z : Face G} {va ab}
    (a : RelayWalk P r c i j x y va ab)
    (span : va.map (relayRank P r c j) = List.range' 1 (ab.length+1))
    (b : RankedTracedPath P r allowed c i j y z) :
    ∃ vs es, RelayWalk P r c i j x z vs es ∧
      vs.map (relayRank P r c j) = List.range' 1 (es.length+1) ∧
      (∀ k < va.length, vs[k]? = va[k]?) ∧ (∀ k < ab.length, es[k]? = ab[k]?) ∧
      (∀ e ∈ es, e ∈ ab ∨ allowed e) := by
  obtain ⟨vb,bc,section',spanB,edges⟩ := b.walk P r
  have hy : relayRank P r c j y = 1+ab.length := by
    have eq := congrArg (fun xs : List ℕ => xs[ab.length]?) span
    simp only [List.getElem?_map,Branch222.RelayWalk.last_slot P r a,List.getElem?_range' (Nat.lt_succ_self _),Nat.one_mul] at eq
    exact Option.some.inj eq
  have head := Branch222.RelayWalk.start_head P r section'
  cases vb with
  | nil => simp at head
  | cons u tail =>
    obtain rfl : u = y := Option.some.inj head
    have tailRanks : tail.map (relayRank P r c j) = List.range' (1+(ab.length+1)) bc.length := by
      simp only [List.map_cons,List.range'_succ,hy,List.cons.injEq] at spanB
      simpa [Nat.add_assoc] using spanB.2
    refine ⟨va++tail,ab++bc,Branch222.RelayWalk.join P r a section',?_,
      (fun k hk => List.getElem?_append_left hk),(fun k hk => List.getElem?_append_left hk),?_⟩
    · rw [List.map_append,span,tailRanks,List.length_append]
      have add := List.range'_append (s := 1) (m := ab.length+1) (n := bc.length) (step := 1)
      simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,add]
    · intro e on
      exact (List.mem_append.mp on).imp id (edges e)

private theorem traced_source_bounded_prefix {c : Face G → ZMod 3}
    {i : ZMod 3} {q : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c (c r) i r q vs es)
    (slots : vs.map (relayRank P r c i) = List.range' 1 (es.length+1))
    {v : Fin n} (bound : height P r (corner q) ≤ 6*level P r v) :
    ∀ e ∈ es, ∀ g ∈ sides e, height P r (corner g) ≤ 6*(level P r v+1) := by
  intro e en
  intro g gs
  have on := walk.edges_on P r c _ i en gs
  have top : relayRank P r c i q = 1+es.length := by
    have eq := congrArg (fun xs : List ℕ => xs[es.length]?) slots
    simp only [List.getElem?_map,Branch222.RelayWalk.last_slot P r walk,
      List.getElem?_range' (Nat.lt_succ_self _),Nat.one_mul] at eq
    exact Option.some.inj eq
  have low : relayRank P r c i g ≤ relayRank P r c i q := by
    have mem : relayRank P r c i g ∈ vs.map (relayRank P r c i) := List.mem_map_of_mem on
    rw [slots,List.mem_range'] at mem
    omega
  have gm := height_mod P r (corner g)
  simp [phase] at gm
  unfold relayRank at low
  split at low <;> split at low <;> omega

private theorem third_suffix_recorded {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v : Fin n} {p g : Face G} (pi : c p = i)
    (none : saddles P r = ∅) (L : Link (G := G) v) {k a : Fin 3} (ka : k ≠ a)
    (h : Third P r (L.face k) v) (xi : L.nbr a ∈ g.val) (xout : v ∉ g.val)
    (ap : Strand P r g (corner p)) :
    RankedTracedArc P r (OuterSourceEdgeWithTip P r v g p) c (c r) i (L.face k) g ∧
      RankedTracedPath P r (OuterSourceEdgeWithTip P r v g p) c (c r) i g p := by
    have qc := third_base_color P r h c proper
    have gc := (ap.endpoint P r c proper).1.symm.trans pi
    obtain ⟨e,es,en⟩ := third_short_relay_port P r L ka ka.symm h xi xout
    have rise : height P r (corner g) = height P r (corner (L.face k)) + 6 := by
      have rad := height_of_radius P r xi
      have hi := (third_side_high P r h ((L.touches k a).mpr ka)).2
      have white : P.part (L.nbr a) = true := by simp [P.cross _ _ (L.adjacent a),h.black]
      have notHigh := strand_not_high_white P r ap (gc ▸ ir) none xi white
      simp [phase,white] at rad
      omega
    have join : RankedTracedArc P r (OuterSourceEdgeWithTip P r v g p) c (c r) i (L.face k) g := by
      have bounded (f : Face G) (on : f ∈ sides e) : height P r (corner f) ≤ 6*(level P r v+1) := by
        rw [es,Finset.mem_insert,Finset.mem_singleton] at on
        have hv := (third_base_levels P r L k h).1
        have baseResidue := height_mod P r (corner (L.face k))
        simp [phase] at baseResidue
        rcases on with rfl|rfl <;> omega
      refine ⟨⟨e,by simpa [Finset.pair_comm] using es,.inl ⟨qc,gc,en⟩,bounded_source_misses_tip P r bounded⟩,?_⟩
      simp [relayRank,qc,gc,ir.symm]
      omega
    exact ⟨join,(strand_ranked_edges P r proper ir.symm gc ap).mono
      (fun _ _ ⟨⟨d,ds,tag,⟨q,t,b,w,mv,_,rest,record⟩,tip⟩,rank⟩ =>
        ⟨⟨d,ds,tag,.inr ⟨q,t,b,w,mv,Nat.zero_le _,rest,record⟩,fun _ => tip⟩,rank⟩)⟩

private theorem two_thirds_suffix_recorded {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {b v : Fin n} {p q t g : Face G} (pi : c p = i)
    (h : TwoThirds P r q b v t) (bg : b ∈ g.val) (vg : v ∈ g.val)
    (ap : Strand P r g (corner p)) :
    RankedTracedArc P r (OuterSourceEdgeWithTip P r v g p) c (c r) i q g ∧
      RankedTracedPath P r (OuterSourceEdgeWithTip P r v g p) c (c r) i g p := by
    have qc := fan_root_color P r c proper h.fan
    have gc := (ap.endpoint P r c proper).1.symm.trans pi
    obtain ⟨rise,e,es,en⟩ := two_thirds_higher P r h bg vg
    have join : RankedTracedArc P r (OuterSourceEdgeWithTip P r v g p) c (c r) i q g := by
      obtain ⟨_,_,_,qh,vh⟩ := two_thirds_trace P r h
      have bounded (f : Face G) (on : f ∈ sides e) : height P r (corner f) ≤ 6*(level P r v+1) := by
        rw [es,Finset.mem_insert,Finset.mem_singleton] at on
        rcases on with rfl|rfl <;> unfold level <;> omega
      refine ⟨⟨e,es,.inl ⟨qc,gc,en⟩,bounded_source_misses_tip P r bounded⟩,?_⟩
      simp [relayRank,qc,gc,ir.symm]
      omega
    exact ⟨join,(strand_ranked_edges P r proper ir.symm gc ap).mono
      (fun _ _ ⟨⟨d,ds,tag,⟨q,t,b,w,mv,_,rest,record⟩,tip⟩,rank⟩ =>
        ⟨⟨d,ds,tag,.inr ⟨q,t,b,w,mv,Nat.zero_le _,rest,record⟩,fun _ => tip⟩,rank⟩)⟩

/-- The new source edge through the saddle joins its actual low
corner to the same outer seed used by the integer continuation. -/
def SourceSeedEdge (v : Fin n) (seed : Face G) (es : List (Edge G)) : Prop :=
  ∃ q e, e ∈ es ∧ sides e = {q,seed} ∧ ¬selected P r e ∧ height P r (corner q) = 6*level P r v

private theorem complete_source_with_entry {c : Face G → ZMod 3} {i : ZMod 3} {base v : Fin n}
    {q p seed : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (ir : i ≠ c r)
    (walk : RelayWalk P r c (c r) i r q vs es)
    (ord : vs.map (relayRank P r c i) = List.range' 1 (es.length+1))
    (stop : StopsAt P r base (center v))
    (trace : ∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u)
    (moves : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es))
    (prefixHeight : height P r (corner q) = 6*level P r v) (cq : c q = c r)
    (entry : RankedTracedArc P r (OuterSourceEdgeWithTip P r v seed p) c (c r) i q seed)
    (tail : RankedTracedPath P r (OuterSourceEdgeWithTip P r v seed p) c (c r) i seed p) :
    ∃ as ds, RelayWalk P r c (c r) i r p as ds ∧ as.Nodup ∧
      as.map (relayRank P r c i) = List.range' 1 (ds.length+1) ∧
      (∀ e ∈ ds, selected P r e → ∀ d ∈ ds, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, as[2*j]? = some g ∧ Arm P r base j g u) ∧
      (∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j as ds)) ∧
      (∀ e ∈ ds, OuterSourceEdgeWithTip P r v seed p e) ∧ SourceSeedEdge P r v seed ds := by
  obtain ⟨⟨e,ends,tag,eRecord⟩,rankStep⟩ := entry
  have tag' : c q = c r ∧ c seed = i ∧ ¬selected P r e := by
    rcases tag with h|h
    · exact h
    · exact (ir (h.1.symm.trans cq)).elim
  have pair : RelayWalk P r c (c r) i q seed [q,seed] [e] := .cons ends (.inl tag') (.nil _)
  have joined := Branch222.RelayWalk.join P r walk pair
  have qRank := walk.end_rank P r ord
  have seedRank : relayRank P r c i seed = 1+(es.length+1) := by omega
  have order : (vs++[seed]).map (relayRank P r c i) = List.range' 1 ((es++[e]).length+1) := by
    simp only [List.map_append,ord,List.map_cons,List.map_nil,seedRank,List.length_append,
      List.length_cons,List.length_nil]
    have side : [1+(es.length+1)] = List.range' (1+(es.length+1)) 1 := by simp
    rw [side]
    simpa only [Nat.one_mul,Nat.zero_add,Nat.add_assoc] using
      (List.range'_append (s := 1) (m := es.length+1) (n := 1) (step := 1))
  obtain ⟨as,ds,whole,span,kept,edgesKept,records⟩ := traced_source_extend P r joined order tail
  have increasing : as.Pairwise (fun u v => relayRank P r c i u < relayRank P r c i v) := by
    rw [←List.pairwise_map,span]
    exact List.pairwise_lt_range'
  have nodup : as.Nodup := List.Nodup.of_map (relayRank P r c i) (by rw [span]; exact List.nodup_range')
  have portMem : e ∈ ds := by
    have idx : es.length < (es++[e]).length := by simp
    refine List.mem_iff_getElem?.mpr ⟨es.length,(edgesKept _ idx).trans ?_⟩
    simp [List.getElem?_append]
  refine ⟨as,ds,whole,nodup,span,(fun e he sel => (ascending_lists_bounds P r whole increasing e he sel).2),
    stop,?_,?_,?_,q,e,portMem,ends,tag'.2.2,prefixHeight⟩
  · intro j hj
    obtain ⟨g,u,here,on⟩ := trace j hj
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
    exact ⟨g,u,(kept _ (by simp; omega)).trans ((List.getElem?_append_left lt).trans here),on⟩
  · intro j hj
    obtain ⟨tr⟩ := moves j hj
    obtain ⟨s,_⟩ := List.getElem?_eq_some_iff.mp tr.startSlot
    obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp tr.finishSlot
    obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp tr.newSlot
    obtain ⟨o,_⟩ := List.getElem?_eq_some_iff.mp tr.oldSlot
    exact ⟨Branch222.SourceRhombusOnWalk.move P r tr
      ((kept _ (by simp; omega)).trans (List.getElem?_append_left s))
      ((kept _ (by simp; omega)).trans (List.getElem?_append_left t))
      ((edgesKept _ (by simp; omega)).trans (List.getElem?_append_left n))
      ((edgesKept _ (by simp; omega)).trans (List.getElem?_append_left o))⟩
  · intro f mem
    rcases records f mem with pre|later
    · rcases List.mem_append.mp pre with basic|last
      · exact bounded_source_misses_tip P r (traced_source_bounded_prefix P r walk ord prefixHeight.le f basic)
      · have eq := List.mem_singleton.mp last
        exact eq.symm ▸ eRecord
    · exact later

theorem mixed_source_walk_seeded_with_entry {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p seed : Face G}
    (pi : c p = i) (none : saddles P r = ∅) (m : MixedPortSeed P r v p w seed) :
    ∃ base : Fin n, ∃ vs es, RelayWalk P r c (c r) i r p vs es ∧ vs.Nodup ∧
      vs.map (relayRank P r c i) = List.range' 1 (es.length+1) ∧
      (∀ e ∈ es, selected P r e → ∀ d ∈ es, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u) ∧
      (∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es)) ∧
      (∀ e ∈ es, OuterSourceEdgeWithTip P r v seed p e) ∧ SourceSeedEdge P r v seed es := by
  cases m with
  | @third v w p g L k a d ka kd ad h xi xout ap shared =>
    obtain ⟨base,_,_,_,_,j,q,b,arm,arr,_⟩ := third_terminal P r h
    have eq := (third_base_levels P r L k h).1
    have rise := arr.unitRise
    have oldH := arm_height P r arm
    have exactFloor : level P r v = j+1 := by omega
    obtain ⟨vs,es,walk,ord,count,trace,moves⟩ := rooted_arm_walk P r proper ir arm
    obtain ⟨g,e,d,qc,gi,tc,eside,dside,eAt,dAt,eNew,dOld,gH⟩ :=
      arrival_ascending_data P r (arm.fan P r) arr proper ir
    have next : RelayWalk P r c (c r) i q (L.face k) [q,g,L.face k] [e,d] :=
      .cons eside (.inl ⟨qc,gi,eNew⟩) (.cons dside (.inr ⟨gi,tc,dOld⟩) (.nil _))
    have joined := Branch222.RelayWalk.join P r walk next
    have len := congrArg List.length ord
    simp only [List.length_map,List.length_range'] at len
    have top : height P r (corner (L.face k)) = 6*(j+1) := by omega
    have order : (vs++[g,L.face k]).map (relayRank P r c i) = List.range' 1 ((es++[e,d]).length+1) := by
      simp only [List.map_append,ord,List.map_cons,List.map_nil,List.length_append,List.length_cons,List.length_nil]
      have gl : relayRank P r c i g = 1+1*(es.length+1) := by simp [relayRank,gi,gH,top,count]; omega
      have ql : relayRank P r c i (L.face k) = 1+1*(es.length+1)+1 := by
        simp [relayRank,tc,ir.symm,top,count]; omega
      have tail : [1+1*(es.length+1),1+1*(es.length+1)+1] = List.range' (1+1*(es.length+1)) 2 := by
        simp [List.range'_succ]
      rw [gl,ql,tail,List.range'_append]
    obtain ⟨entry,suffix⟩ := third_suffix_recorded P r proper ir pi none L ka h xi xout ap
    refine ⟨base,complete_source_with_entry P r ir joined order ⟨_,_,_,arm,.third arr h⟩ ?_ ?_ (by omega)
      tc entry suffix⟩
    · intro k' before
      obtain ⟨a,x,slot,ax⟩ := trace k' (by omega)
      exact ⟨a,x,(List.getElem?_append_left (by omega)).trans slot,ax⟩
    · intro k' before
      by_cases eq : k' = j
      · subst k'
        have atStart := Branch222.RelayWalk.last_slot P r walk
        rw [count] at atStart
        refine ⟨⟨q,L.face k,b,_,arm.fan P r,arr,e,d,eAt,dAt,
          (List.getElem?_append_left (by omega)).trans atStart,?_,?_,?_⟩⟩
        · rw [List.getElem?_append_right (by omega),show 2*j+2-vs.length = 1 by omega]
          rfl
        · rw [List.getElem?_append_right (by omega),show 2*j-es.length = 0 by omega]
          rfl
        · rw [List.getElem?_append_right (by omega),show 2*j+1-es.length = 1 by omega]
          rfl
      · obtain ⟨move⟩ := moves k' (by omega)
        exact ⟨Branch222.SourceRhombusOnWalk.move P r move (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))
          (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))⟩
  | @twoThirds b v w q t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨base,j,stem,_,vh⟩ := two_thirds_trace P r h
    have exactFloor : level P r v = j := by unfold level; omega
    obtain ⟨vs,es,walk,ord,_,trace,moves⟩ := rooted_arm_walk P r proper ir stem
    obtain ⟨entry,suffix⟩ := two_thirds_suffix_recorded P r proper ir pi h bg vg ap
    exact ⟨base,complete_source_with_entry P r ir walk ord ⟨_,_,_,stem,.twoThirds h⟩
      (fun l before => trace l (by omega)) (fun l before => moves l (by omega))
      (by have := arm_height P r stem; omega) (fan_root_color P r c proper h.fan) entry suffix⟩


theorem mixed_source_walk_seeded {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p seed : Face G}
    (pi : c p = i) (none : saddles P r = ∅) (m : MixedPortSeed P r v p w seed) :
    ∃ base : Fin n, ∃ vs es, RelayWalk P r c (c r) i r p vs es ∧ vs.Nodup ∧
      vs.map (relayRank P r c i) = List.range' 1 (es.length+1) ∧
      (∀ e ∈ es, selected P r e → ∀ d ∈ es, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u) ∧
      (∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es)) ∧
      (∀ e ∈ es, OuterSourceEdgeWithTip P r v seed p e) := by
  obtain ⟨base,vs,es,walk,nodup,order,once,stop,arms,moves,trace,_⟩ :=
    mixed_source_walk_seeded_with_entry P r proper ir pi none m
  exact ⟨base,vs,es,walk,nodup,order,once,stop,arms,moves,trace⟩

theorem mixed_source_walk_with_inward_records {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p : Face G}
    (pi : c p = i) (none : saddles P r = ∅) (m : MixedPort P r v p w) :
    ∃ base : Fin n, ∃ vs es, RelayWalk P r c (c r) i r p vs es ∧ vs.Nodup ∧
      vs.map (relayRank P r c i) = List.range' 1 (es.length+1) ∧
      (∀ e ∈ es, selected P r e → ∀ d ∈ es, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u) ∧
      (∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es)) ∧
      (∀ e ∈ es, OuterSourceEdge P r v p e) := by
  obtain ⟨seed,out⟩ := m.outer_seed P r
  obtain ⟨base,vs,es,walk,nodup,order,once,stop,arms,moves,trace⟩ :=
    mixed_source_walk_seeded P r proper ir pi none out
  exact ⟨base,vs,es,walk,nodup,order,once,stop,arms,moves,fun e he => (trace e he).1⟩

#print axioms mixed_source_walk_seeded_with_entry
#print axioms mixed_source_walk_seeded
#print axioms mixed_source_walk_with_inward_records

end HeZhang.FacialMap.Sphere.Branch222
