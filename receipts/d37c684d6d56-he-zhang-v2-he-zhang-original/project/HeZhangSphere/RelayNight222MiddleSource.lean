import HeZhangSphere.RelayNight222MiddleOrigin
import HeZhangSphere.Takeover222CompleteSourceEntryTrace

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private Branch222.SourceRhombusOnWalk.move Branch222.RelayWalk.last_slot Branch222.RelayWalk.join
  arrival_ascending_data rooted_arm_walk ascending_lists_bounds strand_not_high_white two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private traced_source_extend bounded_source_misses_tip
  from HeZhangSphere.Takeover222CompleteSourceTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Once the source leaves its saddle, each real edge retains the
actual original move and its prefix from the source's own seed. -/
def RelayNight222SourceOrigin (v : Fin n) (seed peak : Face G) (e : Edge G) : Prop :=
  RelayNight222StrandEdgeFrom P r seed (corner peak) e ∨
    (∀ q ∈ sides e, height P r (corner q) ≤ 6*(level P r v+1)) ∧
      (selected P r e → oldEdgeLayer P r e ≤ level P r v)

/-- An outer source edge stays in the ranked prefix, crosses the
actual local saddle port, or belongs to an inward strand. -/
def RelayNight222SourceDetailed (v : Fin n) (p : Face G) (e : Edge G) : Prop :=
  (∀ q ∈ sides e, height P r (corner q) ≤ 6*level P r v) ∨
  (¬selected P r e ∧ (P.part v = true ∨ ∃ x ∈ G.neighbors v, atVertex x e) ∧
    ∀ q ∈ sides e, height P r (corner q) ≤ 6*(level P r v+1)) ∨
  StrandTraceEdge P r (6*(level P r v+1)) (corner p) e

theorem RelayNight222SourceDetailed.bounds {v : Fin n} {p : Face G} {e : Edge G}
    (record : RelayNight222SourceDetailed P r v p e) : OuterSourceEdge P r v p e := by
  rcases record with low|localPort|strand
  · exact .inl (fun q on => (low q on).trans (by omega))
  · exact .inl localPort.2.2
  · obtain ⟨q,t,b,w,mv,_,rest,record⟩ := strand
    exact .inr ⟨q,t,b,w,mv,Nat.zero_le _,rest,record⟩

/-- The actual departure edge and its low corner are retained at the
source terminal slot. A white terminal also records the fan vertex
that this edge uses. -/
def RelayNight222SourcePortOnWalk (base v : Fin n) (seed : Face G)
    (vs : List (Face G)) (es : List (Edge G)) : Prop :=
  ∃ q e, e ∈ es ∧ sides e = {q,seed} ∧ ¬selected P r e ∧ height P r (corner q) = 6*level P r v ∧
    vs[2*level P r v]? = some q ∧
    (P.part v = true → ∃ b t, Arm P r base (level P r v) q b ∧ TwoThirds P r q b v t ∧ atVertex b e)

theorem RelayNight222SourcePortOnWalk.seedEdge {base v : Fin n} {seed : Face G} {vs es}
    (h : RelayNight222SourcePortOnWalk P r base v seed vs es) : SourceSeedEdge P r v seed es := by
  obtain ⟨q,e,mem,side,new,height',_,_⟩ := h
  exact ⟨q,e,mem,side,new,height'⟩

private theorem relay_night_source_prefix {c : Face G → ZMod 3}
    {i : ZMod 3} {q : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c (c r) i r q vs es)
    (slots : vs.map (relayRank P r c i) = List.range' 1 (es.length+1))
    {v : Fin n} (bound : height P r (corner q) ≤ 6*level P r v) :
    ∀ e ∈ es, ∀ g ∈ sides e, height P r (corner g) ≤ 6*level P r v := by
  intro e en g gs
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

private theorem relay_night_third_suffix {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v : Fin n} {p g : Face G} (pi : c p = i)
    (none : saddles P r = ∅) (L : Link (G := G) v) {k a : Fin 3} (ka : k ≠ a)
    (h : Third P r (L.face k) v) (xi : L.nbr a ∈ g.val) (xout : v ∉ g.val)
    (ap : Strand P r g (corner p)) :
    RankedTracedArc P r (fun e => RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v g p e ∧ RelayNight222SourceOrigin P r v g p e) c (c r) i (L.face k) g ∧
    RankedTracedPath P r (fun e => RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v g p e ∧ RelayNight222SourceOrigin P r v g p e) c (c r) i g p := by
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
    have ne : g ≠ L.face k := fun eq => xout (eq ▸ L.incident k)
    obtain ⟨d,atD,ds⟩ := incident_dual_edge xi ((neighbor_on_corner L k a).mpr ka) ne
    have atX : atVertex (L.nbr a) e := (sides_injective (ds.trans es.symm)) ▸ atD
    have firstBand : height P r (corner g) = 6*(level P r v+1) := by
      have bv := (third_base_levels P r L k h).1
      have mod := height_mod P r (corner (L.face k))
      simp [phase] at mod
      omega
    have join : RankedTracedArc P r (fun e => RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v g p e ∧ RelayNight222SourceOrigin P r v g p e) c (c r) i (L.face k) g := by
      have bounded (f : Face G) (on : f ∈ sides e) : height P r (corner f) ≤ 6*(level P r v+1) := by
        rw [es,Finset.mem_insert,Finset.mem_singleton] at on
        have hv := (third_base_levels P r L k h).1
        have baseResidue := height_mod P r (corner (L.face k))
        simp [phase] at baseResidue
        rcases on with rfl|rfl <;> omega
      refine ⟨⟨e,by simpa [Finset.pair_comm] using es,.inl ⟨qc,gc,en⟩,⟨.inr (.inl ⟨en,.inr ⟨L.nbr a,L.adjacent a,atX⟩,bounded⟩),
        bounded_source_misses_tip P r bounded,.inr ⟨bounded,fun old => (en old).elim⟩⟩⟩,?_⟩
      simp [relayRank,qc,gc,ir.symm]
      omega
    refine ⟨join,(strand_ranked_edges_with_origin P r proper ir.symm gc ap).mono ?_⟩
    rintro _ _ ⟨⟨d,ds,tag,⟨q,t,b,w,mv,lo,rest,record⟩,tip,origin⟩,rank⟩
    exact ⟨⟨d,ds,tag,⟨.inr (.inr ⟨q,t,b,w,mv,firstBand ▸ lo,rest,record⟩),
      ⟨.inr ⟨q,t,b,w,mv,Nat.zero_le _,rest,record⟩,fun _ => tip⟩,.inl origin⟩⟩,rank⟩

private theorem relay_night_two_thirds_suffix {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {b v : Fin n} {p q t g : Face G} (pi : c p = i)
    (h : TwoThirds P r q b v t) (bg : b ∈ g.val) (vg : v ∈ g.val)
    (ap : Strand P r g (corner p)) :
    RankedTracedArc P r (fun e => RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v g p e ∧ RelayNight222SourceOrigin P r v g p e) c (c r) i q g ∧
    RankedTracedPath P r (fun e => RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v g p e ∧ RelayNight222SourceOrigin P r v g p e) c (c r) i g p := by
    have qc := fan_root_color P r c proper h.fan
    have gc := (ap.endpoint P r c proper).1.symm.trans pi
    obtain ⟨rise,e,es,en⟩ := two_thirds_higher P r h bg vg
    obtain ⟨_,_,_,qh,vh⟩ := two_thirds_trace P r h
    have firstBand : height P r (corner g) = 6*(level P r v+1) := by unfold level; omega
    have join : RankedTracedArc P r (fun e => RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v g p e ∧ RelayNight222SourceOrigin P r v g p e) c (c r) i q g := by
      obtain ⟨_,_,_,qh,vh⟩ := two_thirds_trace P r h
      have bounded (f : Face G) (on : f ∈ sides e) : height P r (corner f) ≤ 6*(level P r v+1) := by
        rw [es,Finset.mem_insert,Finset.mem_singleton] at on
        rcases on with rfl|rfl <;> unfold level <;> omega
      refine ⟨⟨e,es,.inl ⟨qc,gc,en⟩,⟨.inr (.inl ⟨en,.inl (by simp [P.cross _ _ h.across,h.fan.1]),bounded⟩),
        bounded_source_misses_tip P r bounded,.inr ⟨bounded,fun old => (en old).elim⟩⟩⟩,?_⟩
      simp [relayRank,qc,gc,ir.symm]
      omega
    refine ⟨join,(strand_ranked_edges_with_origin P r proper ir.symm gc ap).mono ?_⟩
    rintro _ _ ⟨⟨d,ds,tag,⟨q,t,b,w,mv,lo,rest,record⟩,tip,origin⟩,rank⟩
    exact ⟨⟨d,ds,tag,⟨.inr (.inr ⟨q,t,b,w,mv,firstBand ▸ lo,rest,record⟩),
      ⟨.inr ⟨q,t,b,w,mv,Nat.zero_le _,rest,record⟩,fun _ => tip⟩,.inl origin⟩⟩,rank⟩

private theorem complete_recorded_terminal_source {c : Face G → ZMod 3} {i : ZMod 3} {base v : Fin n}
    {q p seed : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (ir : i ≠ c r) (qc : c q = c r)
    (walk : RelayWalk P r c (c r) i r q vs es)
    (ord : vs.map (relayRank P r c i) = List.range' 1 (es.length+1))
    (stop : StopsAt P r base (center v))
    (trace : ∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u)
    (moves : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es))
    (terminal : ∀ g, Third P r g v → vs[2*level P r v]? = some g)
    (prefixHeight : height P r (corner q) = 6*level P r v)
    (fanEntry : P.part v = true →
      ∃ b t, Arm P r base (level P r v) q b ∧ TwoThirds P r q b v t ∧ b ∈ seed.val)
    (exit :
      RankedTracedArc P r (fun e => RelayNight222SourceDetailed P r v p e ∧
        OuterSourceEdgeWithTip P r v seed p e ∧ RelayNight222SourceOrigin P r v seed p e) c (c r) i q seed ∧
      RankedTracedPath P r (fun e => RelayNight222SourceDetailed P r v p e ∧
        OuterSourceEdgeWithTip P r v seed p e ∧ RelayNight222SourceOrigin P r v seed p e) c (c r) i seed p) :
    ∃ as ds, RelayWalk P r c (c r) i r p as ds ∧ as.Nodup ∧
      as.map (relayRank P r c i) = List.range' 1 (ds.length+1) ∧
      (∀ e ∈ ds, selected P r e → ∀ d ∈ ds, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, as[2*j]? = some g ∧ Arm P r base j g u) ∧
      (∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j as ds)) ∧
      (∀ g, Third P r g v → as[2*level P r v]? = some g) ∧
      (∀ e ∈ ds, RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v seed p e ∧ RelayNight222SourceOrigin P r v seed p e) ∧
      RelayNight222SourcePortOnWalk P r base v seed as ds := by
  obtain ⟨as,ds,whole,span,kept,edgesKept,record,e,mem,side,new⟩ :=
    traced_source_extend_first P r ir.symm walk ord qc exit.1 exit.2
  have strict : as.Pairwise (fun u v => relayRank P r c i u < relayRank P r c i v) := by
    rw [←List.pairwise_map,span]
    exact List.pairwise_lt_range'
  have nd : as.Nodup := List.Nodup.of_map (relayRank P r c i) (by rw [span]; exact List.nodup_range')
  have rank := walk.end_rank P r ord
  have len : es.length = 2*level P r v := by
    simp [relayRank,qc,ir.symm,prefixHeight] at rank
    omega
  have atQ : vs[es.length]? = some q := Branch222.RelayWalk.last_slot P r walk
  have idx := (List.getElem?_eq_some_iff.mp atQ).1
  have slot : as[2*level P r v]? = some q := by
    rw [←len]
    exact (kept _ idx).trans atQ
  refine ⟨as,ds,whole,nd,span,fun e he sel => (ascending_lists_bounds P r whole strict e he sel).2,
    stop,?_,?_,?_,?_,q,e,mem,side,new,prefixHeight,slot,?_⟩
  · intro j hj
    obtain ⟨g,u,there,on⟩ := trace j hj
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp there
    exact ⟨g,u,(kept _ lt).trans there,on⟩
  · intro j hj
    obtain ⟨tr⟩ := moves j hj
    obtain ⟨s,_⟩ := List.getElem?_eq_some_iff.mp tr.startSlot
    obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp tr.finishSlot
    obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp tr.newSlot
    obtain ⟨o,_⟩ := List.getElem?_eq_some_iff.mp tr.oldSlot
    exact ⟨Branch222.SourceRhombusOnWalk.move P r tr (kept _ s) (kept _ t) (edgesKept _ n) (edgesKept _ o)⟩

  · intro g third
    have atG := terminal g third
    obtain ⟨i,_⟩ := List.getElem?_eq_some_iff.mp atG
    exact (kept _ i).trans atG
  · intro e es
    rcases record e es with pre|on
    · have bound := relay_night_source_prefix P r walk ord prefixHeight.le e pre
      have bound' (g : Face G) (on : g ∈ sides e) : height P r (corner g) ≤ 6*(level P r v+1) :=
        (bound g on).trans (by omega)
      refine ⟨.inl bound,bounded_source_misses_tip P r bound',.inr ⟨bound',?_⟩⟩
      intro old
      have atL : left G e ∈ sides e := by simp [sides]
      have eq := selected_at_height P r old atL
      change height P r (corner (left G e)) = 6*oldEdgeLayer P r e at eq
      have h := bound _ atL
      omega
    · exact on

  · intro white
    obtain ⟨b,t,arm,two,bSeed⟩ := fanEntry white
    have distinct : q ≠ seed := by
      intro eq
      have a := (exit.1).2
      rw [←eq] at a
      omega
    obtain ⟨d,atD,sidesD⟩ := incident_dual_edge two.fan.2.1 bSeed distinct
    exact ⟨b,t,arm,two,(sides_injective (sidesD.trans side.symm)) ▸ atD⟩

/-- Keep the actual third-saddle terminal in the source walk, including
when its preceding fan is on the root itself. -/
theorem mixed_source_walk_with_origin_records {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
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
      (∀ g, Third P r g v → vs[2*level P r v]? = some g) ∧
      (∀ e ∈ es, RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v seed p e ∧ RelayNight222SourceOrigin P r v seed p e) ∧
      RelayNight222SourcePortOnWalk P r base v seed vs es := by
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
    refine ⟨base,complete_recorded_terminal_source P r ir tc joined order ⟨_,_,_,arm,.third arr h⟩ ?_ ?_ ?_ (by omega)
      (fun white => by simp [h.black] at white) (relay_night_third_suffix P r proper ir pi none L ka h xi xout ap)⟩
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
    · intro t ht
      have equal := around_distinct G c proper ht.incident h.incident
        ((third_base_color P r ht c proper).trans (third_base_color P r h c proper).symm)
      subst t
      rw [exactFloor,List.getElem?_append_right (by omega),show 2*(j+1)-vs.length = 1 by omega]
      rfl
  | @twoThirds b v w q t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨base,j,stem,_,vh⟩ := two_thirds_trace P r h
    have exactFloor : level P r v = j := by unfold level; omega
    obtain ⟨vs,es,walk,ord,_,trace,moves⟩ := rooted_arm_walk P r proper ir stem
    exact ⟨base,complete_recorded_terminal_source P r ir (fan_root_color P r c proper h.fan) walk ord ⟨_,_,_,stem,.twoThirds h⟩
      (fun l before => trace l (by omega)) (fun l before => moves l (by omega))
      (fun q third => by
        have white : P.part v = true := by simp [P.cross _ _ h.across,h.fan.1]
        simp [third.black] at white)
      (by have := arm_height P r stem; omega) (fun _ => ⟨b,t,exactFloor.symm ▸ stem,h,bg⟩)
      (relay_night_two_thirds_suffix P r proper ir pi h bg vg ap)⟩


theorem mixed_source_walk_with_terminal_records {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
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
      (∀ g, Third P r g v → vs[2*level P r v]? = some g) ∧
      (∀ e ∈ es, RelayNight222SourceDetailed P r v p e ∧ OuterSourceEdgeWithTip P r v seed p e) ∧
      RelayNight222SourcePortOnWalk P r base v seed vs es := by
  obtain ⟨base,vs,es,walk,nd,order,once,stop,trace,moves,terminal,records,entry⟩ :=
    mixed_source_walk_with_origin_records P r proper ir pi none m
  exact ⟨base,vs,es,walk,nd,order,once,stop,trace,moves,terminal,
    fun e on => ⟨(records e on).1,(records e on).2.1⟩,entry⟩

#print axioms mixed_source_walk_with_origin_records
#print axioms mixed_source_walk_with_terminal_records

end HeZhang.FacialMap.Sphere.Branch222
