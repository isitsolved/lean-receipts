import HeZhangSphere.RelayNight222MiddleCharge
import HeZhangSphere.Takeover222CompleteOuterRise
import HeZhangSphere.Takeover222CompleteUpperBounded

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private strand_addition_destination added_bridge_destination strand_added_at_predecessor
  old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise
open private high_join selected_layer_at_black edge_has_nonroot_face shared_bridge_reaches_peak from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private ordered_member_above relay_walk_one_crossing bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private edge_levels from HeZhangSphere.Split222RelayBelow
open private relay_directed_cross relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity
open private source_rhombus_ear no_lower_white_peak from HeZhangSphere.Split222RelayBelowInterior
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private no_deep_integer_bounded_bond from HeZhangSphere.Takeover222CompleteUpperBounded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem early_outer_rim_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t a q : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    {k H : ℕ} (near : H < 6*k) (early : level P r u < k) (late : k ≤ level P r v)
    (pt : ¬Via (fun z => H < height P r z) (corner p) (corner t))
    (pw : ¬Via (fun z => H < height P r z) (corner p) (center w))
    (heightQ : height P r (corner q) = 6*(k+1))
    {old b white : Fin n} (move : Inward P r a q old white)
    (wedge : HighWedge P r q b) (there : Strand P r q (corner p)) :
    cut.F b = cut.F white+1 := by
  let c := classColor (G := G) A B
  let D (z : Site G) := H < height P r z
  have proper := classColor_proper part ac bc cc
  obtain ⟨slots,_⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have toP : Via D (corner q) (corner p) := strand_above P r there (by omega)
  have regular : arity P r q = 1 := by
    have qr : q ≠ r := by rintro rfl; rw [root_height] at heightQ; omega
    have notPeak (g : Face G) (eq : q = g) (zero : arity P r g = 0) : False :=
      Nat.lt_asymm (zero_arity_centers P r qr (eq.symm ▸ zero) b wedge.onFace) wedge.high
    exact slots q qr (fun h => notPeak p h first.integer) (fun h => notPeak t h second.integer)
  have vHigh : D (center v) := by
    dsimp [D]
    unfold level at late
    omega
  have vToT : Via D (center v) (corner t) := by
    obtain ⟨_,_,out,_⟩ := second.arms
    have side := vHigh.trans out.2.1
    exact ⟨vHigh,(Relation.ReflTransGen.single ⟨out.1,vHigh,side⟩).trans
      (out.2.2.mono (fun _ _ link => ⟨link.1,vHigh.trans link.2.1,vHigh.trans link.2.2⟩))⟩
  have fromLatePort {e : Edge G} (new : ¬selected P r e) (side : q ∈ sides e)
      (port : SaddleSidePort P r v w e) : Via D (corner q) (corner t) := by
    have hq : D (corner q) := by dsimp [D]; omega
    cases port with
    | @third a b x _ _ atX adjacent _ _ white atV _ _ _ =>
      have xq := endpoints_on_face atX side
      have xHigh : D (center x) := by
        have residue := height_mod P r (center x)
        simp only [phase,white,if_true] at residue
        unfold level at late atV
        dsimp [D]
        omega
      exact ⟨hq,vToT.2.head ⟨Spoke.across (G.symmetric _ _ adjacent),xHigh,vHigh⟩
        |>.head ⟨Spoke.out xq,hq,xHigh⟩⟩
    | twoThirds _ _ atV _ _ _ _ _ _ _ =>
      exact ⟨hq,vToT.2.head ⟨Spoke.out (endpoints_on_face atV side),hq,vHigh⟩⟩
    | selectedAtBase _ _ old _ => exact (new old).elim
  have addedAt {e : Edge G} (new : ¬selected P r e) (side : q ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex white e := by
    have viaT (route : Via D (corner q) (corner t)) : False :=
      pt (high_join (via_symm toP) route)
    have viaW (route : Via D (corner q) (center w)) : False :=
      pw (high_join (via_symm toP) route)
    rcases on with inA|inB|inC
    · rcases (source.outerA e inA).bounds P r with bound|arm
      · have le := bound q side
        omega
      · exact strand_added_at_predecessor P r proper move wedge there new side arm
    · rcases (record e inB).2 with ⟨_,bound|arm|shared⟩ | ⟨_,latePort|lateOuter|lateShared⟩ | bridge
      · have le := bound.middle_side_bound P r q side
        omega
      · exact strand_added_at_predecessor P r proper move wedge there new side arm
      · exact (viaW (strand_addition_destination P r new shared side heightQ.ge near)).elim
      · exact (viaT (fromLatePort new side latePort)).elim
      · exact (viaT (strand_addition_destination P r new lateOuter side heightQ.ge near)).elim
      · exact (viaW (strand_addition_destination P r new lateShared side heightQ.ge near)).elim
      · exact (viaW (added_bridge_destination P r first.fractional bridge.1 side heightQ.ge near)).elim
    · have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
        simpa using cut.orderC
      have mem := cut.walkC.edges_on P r (classColor A B) 2 0 inC side
      exact (viaT (ordered_member_above P r (by decide) (cut.walkC.reverse P r) ord
        (show H < 6*(k+1) by omega) (List.mem_reverse.mpr mem) heightQ.ge)).elim
  apply occupied_rim_polar_difference P wedge.onFace move.target wedge.black move.white _ (cut.unit q)
  intro d dOn ab bb aw bw
  let e := undirected d
  have side : q ∈ sides e := by
    have fq := (faceOf_eq G).mpr dOn
    rw [show q = faceOf G d from fq.symm,dart_sides]
    simp
  have off {x : Fin n} (l : d.val.1 ≠ x) (h : d.val.2 ≠ x) : ¬atVertex x e := by
    change ¬(src G (undirected d) = x ∨ dst G (undirected d) = x)
    unfold src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [l,h]
  have bOff := off ab bb
  have wOff := off aw bw
  have new : ¬selected P r e := fun old => bOff (old_regular_wedge_edge P r heightQ regular wedge old side)
  have stayA : e ∉ cut.ab := fun on => wOff (addedAt new side (.inl on))
  have stayB : e ∉ cut.bt := fun on => wOff (addedAt new side (.inr (.inl on)))
  have stayC : e ∉ cut.ca := fun on => wOff (addedAt new side (.inr (.inr on)))
  have value := cut.loads e
  unfold initial at value
  rw [height_load,if_neg new] at value
  simpa [toggle,stayA,stayB,stayC] using value

private theorem relay_night_slot_lower {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r q dest slot) {j : ℕ} {e : Edge G} (hit : slot j = some e) :
    height P r (corner q)/6 ≤ j := by
  induction plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | @extend q p b w dest slot a move old atB aq rest ih =>
    have step := move.rise
    by_cases eq : j = height P r (corner q)/6
    · omega
    · have restHit : slot j = some e := by simpa [eq] using hit
      have lower := ih restHit
      omega

private theorem relay_night_first_slot {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r q dest slot) {j : ℕ} {e : Edge G} (hit : slot j = some e) :
    ∃ (p : Face G) (b w : Fin n) (old : Edge G),
      Inward P r q p b w ∧ Strand P r p dest ∧
      selected P r old ∧ atVertex b old ∧ slot (height P r (corner q)/6) = some old := by
  cases plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | extend move old atB face rest => exact ⟨_,_,_,_,move,rest.route P r,old,atB,by simp⟩

private theorem strand_adjacent_slot_moves
    {q p : Face G} {slot : ℕ → Option (Edge G)} (plan : StrandSlots P r q (corner p) slot)
    {k : ℕ} {e f : Edge G} (first : slot k = some e) (next : slot (k+1) = some f) :
    ∃ (a b c : Face G) (x y z w : Fin n), Inward P r a b x y ∧ Inward P r b c z w ∧
      atVertex x e ∧ atVertex z f ∧ height P r (corner b) = 6*(k+1) ∧
      Strand P r b (corner p) := by
  generalize eq : corner p = dest at plan
  induction plan with
  | peak | blackEnd | whiteEnd => simp at first
  | @extend q b x y dest slot d move old atX qSide rest ih =>
    subst dest
    have rise := move.rise
    let j := height P r (corner q)/6
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    have hq : height P r (corner q) = 6*j := by dsimp [j]; omega
    by_cases hit : k = j
    · have dEq : d = e := Option.some.inj (by simpa [j,hit] using first)
      have nextOn : slot (k+1) = some f := by
        simpa [show k+1 ≠ height P r (corner q)/6 by change k+1 ≠ j; omega] using next
      obtain ⟨c,z,w,old',nextMove,_,_,atZ,start⟩ := relay_night_first_slot P r rest nextOn
      have bh : height P r (corner b) = 6*(k+1) := by omega
      have idx : height P r (corner b)/6 = k+1 := by omega
      have eq : old' = f := Option.some.inj ((idx ▸ start).symm.trans nextOn)
      exact ⟨q,b,c,x,y,z,w,move,nextMove,dEq ▸ atX,eq ▸ atZ,bh,rest.route P r⟩
    · have firstOn : slot k = some e := by simpa [j,hit] using first
      have bound := relay_night_slot_lower P r rest firstOn
      have nextOn : slot (k+1) = some f := by
        simpa [show k+1 ≠ height P r (corner q)/6 by omega] using next
      exact ih firstOn nextOn rfl

/-- In an ordinary layer of the early outer component, the first
matched cut withdraws from AB and the early outer BC strand only.
No old crossing can occur in the successor layer. -/
theorem GuardedRelayResidual.ordinary_early_outer_cut_profile
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (planP : ∃ q, StrandSlots P r q (corner p) outerP)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer ≤ level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) (corner p)) :
    ∃ d ∈ cut.ab, ∃ f ∈ cut.bt,
      (∀ e : Edge G, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
        selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer) ↔ e = d ∨ e = f) ∧
      cut.bond.shore p = !cut.bond.shore r ∧
      StrandTraceEdge P r 0 (corner p) f ∧
      ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      (cut.bond.firstLayer-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ cut.bond.firstLayer) ∧
      (cut.bond.firstLayer-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ cut.bond.firstLayer) := by
  classical
  let k := cut.bond.firstLayer
  let D (x : Site G) := H < height P r x
  let s := cut.bond.shore
  have levelOrder : level P r u < level P r v := by omega
  have ordered : height P r (center u) ≤ height P r (center v) := by
    unfold level at levelOrder
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered past
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have vHigh : H < height P r (center v) := by unfold level at late; omega
  have vToT : Via D (center v) (corner t) := by
    obtain ⟨_,_,port,_⟩ := second.arms
    have out := vHigh.trans port.2.1
    exact ⟨vHigh,(Relation.ReflTransGen.single ⟨port.1,vHigh,out⟩).trans
      (port.2.2.mono (fun _ _ step => ⟨step.1,vHigh.trans step.2.1,vHigh.trans step.2.2⟩))⟩
  have cover {j : ℕ} (jl : k ≤ j) {e : Edge G}
      (band : oldEdgeLayer P r e = j) (cross : s (left G e) ≠ s (right G e))
      (old : selected P r e) :
      e ∈ cut.ab ∨ e ∈ cut.bt ∧ outerP j = some e ∧ StrandTraceEdge P r 0 (corner p) e := by
    obtain ⟨g,side,opp⟩ := edge_has_nonroot_face r cross
    have toP := component g opp
    have hi : H < 6*j := by have := relay_first_layer_pos P r cut.bond; omega
    have high : H < 6*oldEdgeLayer P r e := by omega
    have againstT (route : Via D (corner g) (corner t)) : False := pt (high_join (via_symm toP) route)
    have againstW (route : Via D (corner g) (center w)) : False := pw (high_join (via_symm toP) route)
    rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with ab|bt|ca
    · exact .inl ab
    · right
      refine ⟨bt,?_⟩
      rcases (record e bt).1 old with pEdge|tEdge|uEdge|vEdge|atU|atV|bridge
      · exact ⟨band ▸ pEdge.1.2 old,pEdge.1.1⟩
      · exact (againstT (tEdge.1.1.selected_reaches_destination P r old high side)).elim
      · exact (againstW (uEdge.1.1.selected_reaches_destination P r old high side)).elim
      · exact (againstW (vEdge.1.1.selected_reaches_destination P r old high side)).elim
      · have eq := selected_layer_at_black P r old atU.1 atU.2
        omega
      · have gh : D (corner g) := by
          have eq := selected_at_height P r old side
          change height P r (corner g) = 6*oldEdgeLayer P r e at eq
          change H < height P r (corner g)
          omega
        exact (againstT ⟨gh,vToT.2.head ⟨Spoke.out (endpoints_on_face atV.1 side),gh,vHigh⟩⟩).elim
      · exact (againstW (shared_bridge_reaches_peak P r first.fractional old bridge.1 high side)).elim
    · exact (againstT ((cut.walkC.reverse P r).selected_in_endpoint_component P r (by decide)
        orderC (List.mem_reverse.mpr ca) old high side)).elim
  have findSlot {j : ℕ} (jl : k ≤ j) {e : Edge G}
      (band : oldEdgeLayer P r e = j) (cross : s (left G e) ≠ s (right G e))
      (old : selected P r e) :
      ∃ f ∈ cut.bt, s (left G f) ≠ s (right G f) ∧ selected P r f ∧
        oldEdgeLayer P r f = j ∧ outerP j = some f ∧ StrandTraceEdge P r 0 (corner p) f := by
    obtain ⟨a,ta,ha,oa,la,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cross old band true
    obtain ⟨b,tb,hb,ob,lb,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cross old band false
    have xa := relay_directed_cross P (s := s) (e := a) (by simp [s,ta,ha])
    have xb := relay_directed_cross P (s := s) (e := b) (by simp [s,tb,hb])
    rcases cover jl la xa oa with aSource|⟨mem,tag,trace⟩
    · rcases cover jl lb xb ob with bSource|⟨mem,tag,trace⟩
      · have eq := source.onceA _ aSource oa _ bSource ob (la.trans lb.symm)
        simp [eq,tb] at ta
      · exact ⟨b,mem,xb,ob,lb,tag,trace⟩
    · exact ⟨a,mem,xa,oa,la,tag,trace⟩
  obtain ⟨e,et,eh,eOld,eBand,_⟩ := cut.bond.firstCrossings true
  have eCross := relay_directed_cross P (s := s) (e := e) (by simp [s,et,eh])
  obtain ⟨f,fOn,fCross,fOld,fBand,fSlot,fTrace⟩ := findSlot le_rfl eBand eCross eOld
  obtain ⟨q,plan⟩ := planP
  have noNext {g : Edge G} (cross : s (left G g) ≠ s (right G g))
      (old : selected P r g) (band : oldEdgeLayer P r g = k+1) : False := by
    obtain ⟨h,_,crossH,_,_,hSlot,_⟩ := findSlot (Nat.le_succ k) band cross old
    obtain ⟨a,b,c,x,y,z,y',move,next,atX,atZ,bh,there⟩ :=
      strand_adjacent_slot_moves P r plan fSlot hSlot
    have atBand {e : Edge G} {x : Fin n} (cross : s (left G e) ≠ s (right G e))
        (on : atVertex x e) : cut.F x = cut.bond.band :=
      on.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
    let color := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    have cp : color p = 1 := main_class_B_iff part |>.mpr pb
    have ca := (move.same_color P r color proper).trans ((there.endpoint P r color proper).1.symm.trans cp)
    have loads (e : Edge G) : load P cut.F e = load P (initial P r) e + toggle P r cut.ab.reverse e +
        toggle P r cut.bt e + toggle P r cut.ca.reverse e := by
      simpa [toggle] using cut.loads e
    have flat := inward_center_flat_of_ordered_peer P r proper (by decide) move ca
      (cut.walkA.reverse P r) cut.walkB (cut.walkC.reverse P r) orderC loads
    have rise := early_outer_rim_rise P r part ac bc cc qa qb qc ra sq none pb tc first second
      cut source record near early late pt pw bh move next.start there
    linarith [atBand fCross atX,atBand crossH atZ]
  have bounded (g : Edge G) (cross : s (left G g) ≠ s (right G g)) :
      (k-1 ≤ level P r (src G g) ∧ level P r (src G g) ≤ k) ∧
      (k-1 ≤ level P r (dst G g) ∧ level P r (dst G g) ≤ k) := by
    obtain ⟨l,h⟩ := cut.bond.first_boundary_lower_bound P r cross
    have srcHi : level P r (src G g) ≤ k := by
      by_cases inside : level P r (src G g) ≤ k
      · exact inside
      exfalso
      have hi : k+1 ≤ level P r (src G g) := by omega
      have lo : level P r (src G e) < k+1 := by unfold oldEdgeLayer at eBand; omega
      obtain ⟨a,across,aOld,aBand⟩ := bond_crosses_intermediate_old_layer P r
        cut.bond.nonempty cut.bond.proper cut.bond.insideConnected cut.bond.outsideConnected eCross cross lo hi
      exact noNext across aOld aBand
    have dstHi : level P r (dst G g) ≤ k := by
      by_cases inside : level P r (dst G g) ≤ k
      · exact inside
      exfalso
      have hi : k < level P r (dst G g) := by omega
      have gap := edge_levels P r g
      exact noNext cross (by unfold selected; omega) (by unfold oldEdgeLayer; omega)
    exact ⟨⟨l,srcHi⟩,h,dstHi⟩
  obtain ⟨d,dt,dh,dOld,dBand,_⟩ := relay_bond_layer_opposite_removals P r
    cut.loads cut.bond.flat k fCross fOld fBand (!s (tail P f))
  have dCross := relay_directed_cross P (s := s) (e := d) (by
    change cut.bond.shore (tail P d) ≠ cut.bond.shore (head P d)
    rw [dt,dh]; cases s (tail P f) <;> decide)
  have df : d ≠ f := by
    intro eq
    subst d
    change s (tail P f) = !s (tail P f) at dt
    cases h : s (tail P f) <;> simp [h] at dt
  have dOn := (cover le_rfl dBand dCross dOld).resolve_right
    (fun h => df (Option.some.inj (h.2.1.symm.trans fSlot)))
  have only (g : Edge G) (cross : s (left G g) ≠ s (right G g))
      (old : selected P r g) (band : oldEdgeLayer P r g = k) : g = d ∨ g = f := by
    rcases cover le_rfl band cross old with a|b
    · exact .inl (source.onceA _ a old _ dOn dOld (band.trans dBand.symm))
    · exact .inr (Option.some.inj (b.2.1.symm.trans fSlot))
  have peak : s p = !s r := by
    have ne := relay_walk_one_crossing P r cut.walkA
      (cut.walkA.edge_nodup P r _ 0 1 cut.simpleA) s dOn dCross (fun g on cross => by
        have old := (relay_crossing P cut.loads cut.bond.flat g cross).mpr (.inl on)
        have lo := cut.bond.first g cross old
        have hi := bounded g cross
        have eq : oldEdgeLayer P r g = k := by unfold oldEdgeLayer at *; omega
        exact source.onceA _ on old _ dOn dOld (eq.trans dBand.symm))
    exact (by decide : ∀ a b : Bool, b ≠ a → b = !a) _ _ ne.symm
  refine ⟨d,dOn,f,fOn,fun g => ⟨fun h => only g h.1 h.2.1 h.2.2,?_⟩,peak,fTrace,bounded⟩
  rintro (rfl|rfl)
  · exact ⟨dCross,dOld,dBand⟩
  · exact ⟨fCross,fOld,fBand⟩

#print axioms GuardedRelayResidual.ordinary_early_outer_cut_profile

/-- A bounded ordinary omission in the early outer component cannot
lie two or more complete layers below the integer peak. -/
theorem GuardedRelayResidual.no_deep_ordinary_early_outer_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (planP : ∃ q, StrandSlots P r q (corner p) outerP)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer ≤ level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) (corner p))
    (deep : 6*(cut.bond.firstLayer+2) ≤ height P r (corner p)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  let D (x : Site G) := H < height P r x
  let E (x : Site G) := K < height P r x
  have pos : 0 < k := by omega
  have clash : s r ≠ !s r := by cases s r <;> decide
  obtain ⟨d,dOn,f,fOn,pair,pSide,trace,bounded⟩ := cut.ordinary_early_outer_cut_profile P r part ac bc cc
    qa qb qc ra sq none different pb tc first second source record planP early late past near component
  obtain ⟨dCross,dOld,dBand⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨fCross,fOld,fBand⟩ := (pair f).mpr (.inr rfl)
  have stop := relay_night_mixed_ended_ray P r first
  have earsK : (fullEars P r k).card ≤ 1 := by
    have count := relay_night_middle_full_ears_le_one P r sq stop (show level P r u ≤ k-1 by omega)
    rwa [show k-1+1 = k by omega] at count
  have earsNext := relay_night_middle_full_ears_le_one P r sq stop (show level P r u ≤ k by omega)
  obtain ⟨move⟩ := source.movesC (k-1) (by omega)
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  obtain ⟨mOn,mOld,mBand⟩ := source_rhombus_old_layer P r (by decide)
    (cut.walkC.reverse P r) orderC move
  obtain ⟨_,g,_,atG,dside,_⟩ := (cut.walkC.reverse P r).edge_slot P r move.oldSlot
  have finishG := Option.some.inj (atG.symm.trans move.finishSlot)
  have finishOn : move.finish ∈ sides move.oldEdge := by simp [dside,finishG]
  have finish := selected_at_height P r mOld finishOn
  change height P r (corner move.finish) = 6*oldEdgeLayer P r move.oldEdge at finish
  rw [mBand] at finish
  have moveEar := source_rhombus_ear P r move finish
  rw [show k-1+1 = k by omega] at moveEar
  have below (g : Face G) (hg : height P r (corner g) < 6*k) : s g = s r :=
    cut.bond.root_shore_below_first_layer P r hg
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have levels : level P r u < level P r v := by omega
    unfold level at levels
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered past
  obtain ⟨q,qSide,qOpp⟩ := edge_has_nonroot_face r fCross
  have pureAt (x : Fin n) (pure : Strict s (!s r) x) : k ≤ level P r x := by
    by_contra! low
    have ge := (cut.bond.first_layer_matched_root_side P r).2.1 x pure
    have eq : level P r x = k-1 := by dsimp [k] at *; omega
    have white := (cut.bond.first_layer_strict_vertex_fan P r eq pure).1
    have rad := height_mod P r (center x)
    simp [phase,white] at rad
    have ear : x ∈ fullEars P r k := by
      refine (mem_fullEars P r).mpr ⟨white,by unfold level at eq; omega,?_⟩
      intro g xg
      have hi : 6*k ≤ height P r (corner g) :=
        Nat.le_of_not_gt (fun h => clash ((below g h).symm.trans (pure g xg)))
      have hg := height_of_radius P r xg
      simp [phase,white] at hg
      unfold level at eq
      omega
    have same := Finset.card_le_one.mp earsK x ear move.white moveEar
    have finishMem := List.mem_iff_getElem?.mpr ⟨_,move.finishSlot⟩
    have lower : 6*k ≤ height P r (corner move.finish) := by omega
    have toT := ordered_member_above P r (by decide) (cut.walkC.reverse P r) orderC
      (show H < 6*k by omega) finishMem lower
    have root := pure _ (same.symm ▸ endpoints_on_face move.atOld finishOn)
    exact pt (high_join (via_symm (component _ root)) toT)
  have flat : ∃ x, x ∈ flatBlackTriangles P r k ∧ ∃ g : Face G, x ∈ g.val ∧ s g = !s r := by
    obtain ⟨a,b,x,y,inward,_,_,applied⟩ := trace
    obtain ⟨_,atX,aSide⟩ := applied.2.resolve_right (fun h => h.1 fOld)
    have ha := selected_at_height P r fOld aSide
    change height P r (corner a) = 6*oldEdgeLayer P r f at ha
    rw [fBand] at ha
    exact ⟨x,(mem_flatBlackTriangles P r).mpr ⟨inward.start.black,fun g xg =>
      (wedge_corners P r inward.start xg).trans ha⟩,q,endpoints_on_face atX qSide,qOpp⟩
  have pastK : height P r (center u) ≤ K := by dsimp [K] at *; omega
  obtain ⟨cover,_,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered pastK
  have upper (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k :=
    ⟨(bounded e cross).1.2,(bounded e cross).2.2⟩
  let mask (x : Fin n) := if level P r x ≤ k then 0 else 1
  have maskCut : BoundaryAt s mask 0 := by
    intro e cross
    exact ⟨if_pos (upper e cross).1,if_pos (upper e cross).2⟩
  have highStrict (v : Fin n) (vh : k < level P r v) {g : Face G} (vg : v ∈ g.val) : Strict s (s g) v :=
    strict_off_level maskCut (show mask v ≠ 0 by simp [mask,not_le_of_gt vh]) vg
  have highConst {g : Face G} (route : Via E (corner g) (corner p)) : s g = s p := by
    refine spoke_shore_constant (D := E) (fun x xh q xq => highStrict x ?_ xq) route
    have rad := height_mod P r (center x)
    change K < height P r (center x) at xh
    dsimp [K] at xh
    unfold level
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  have coherent (x : Fin n) (lev : level P r x = k)
      (g : Face G) (xg : x ∈ g.val) (gh : height P r (corner g) = 6*k)
      (opp : s g = !s r) (h : Face G) (xh : x ∈ h.val) (high : 6*k < height P r (corner h)) :
      s h = !s r := by
    have mod := height_mod P r (corner h)
    simp [phase] at mod
    have hh : E (corner h) := by change K < height P r (corner h); dsimp [K]; omega
    have xHigh : D (center x) := by
      have rem := height_mod P r (center x)
      change H < height P r (center x)
      unfold level at lev
      cases col : P.part x <;> simp [phase,col] at rem <;> omega
    have gh' : D (corner g) := by change H < height P r (corner g); omega
    have hh' : D (corner h) := by change H < height P r (corner h); omega
    have ghPath : Via D (corner g) (corner h) :=
      ⟨gh',(Relation.ReflTransGen.single ⟨Spoke.out xg,gh',xHigh⟩).tail
        ⟨Spoke.back xh,xHigh,hh'⟩⟩
    have toP := high_join (via_symm ghPath) (component g opp)
    have lower {z : Site G} (high : E z) : D z := by dsimp [D,E,K] at *; omega
    have weaken {x y : Site G} (route : Via E x y) : Via D x y :=
      ⟨lower route.1,route.2.mono (fun _ _ step => ⟨step.1,lower step.2.1,lower step.2.2⟩)⟩
    have route : Via E (corner h) (corner p) := by
      rcases cover _ hh with toP' | toT | toW
      · exact toP'
      · exact (pt (high_join (via_symm toP) (weaken toT))).elim
      · exact (pw (high_join (via_symm toP) (weaken toW))).elim
    exact (highConst route).trans pSide
  have width' : boundaryLength (G := G) (fun x => decide
      (k < level P r x ∧ Strict s (!s r) x)) ≤ 3 := by
    by_cases before : k < level P r v
    · have noWhite := no_lower_white_peak P r part ac bc cc qa qb qc ra sq none second before
      let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
      let R := highShore P r S k
      have sRoot : S r = s r := by simp [S,root_height]
      have chargeBound : 0 ≤ charge P S (!S r) :=
        relay_night_middle_rollback_charge P r (cut.bond.balanced _) pureAt below coherent noWhite pair flat
      obtain ⟨old,kept⟩ := lower_bond_upper_rollback P r upper
      have width := original_cut_boundary_le_ear_history P r old (h := k+1) (by omega) le_rfl
      have widthBound : boundaryLength (G := G) R ≤ 3 := by
        change (boundaryLength (G := G) R : ℤ) ≤ -3 * charge P S (!S r) +
          3 * ((fullEars P r (k+1)).card : ℤ) at width
        omega

      convert widthBound using 2
      funext x
      unfold R highShore highPart
      by_cases hx : k < level P r x
      · simpa [hx,S,root_height] using (kept x hx).symm
      · simp [hx]
    · have final : max (level P r u) (level P r v) ≤ k := by omega
      have noEar := no_full_ear_after_both_mixed_saddles P r sq different first second final
      have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
      have riseWhite (x : Fin n) (white : P.part x = true) (lev : level P r x = k)
          (touch : ∃ g : Face G, x ∈ g.val ∧ s g = !s r) :
          ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) ∧ s g = !s r := by
        obtain ⟨g,xg,gSide⟩ := touch
        by_cases hi : 6*k < height P r (corner g)
        · exact ⟨g,xg,hi,gSide⟩
        have hge := lower_relay_corner_height_ge_layer P r lev xg
        have gh : height P r (corner g) = 6*k := by omega
        have xHigh : D (center x) := by
          have rem := height_mod P r (center x)
          simp [phase,white] at rem
          dsimp [D]
          unfold level at lev
          omega
        have gRoute := component g gSide
        have xRoute : Via D (center x) (corner p) :=
          ⟨xHigh,gRoute.2.head ⟨Spoke.back xg,xHigh,gRoute.1⟩⟩
        have someHigh : ∃ h : Face G, x ∈ h.val ∧ 6*k < height P r (corner h) := by
          by_contra! noHigh
          have eq := unique x (flat_white_is_peak P r white lev noHigh)
          exact pw (via_symm (eq ▸ xRoute))
        obtain ⟨h,xh,hh⟩ := someHigh
        exact ⟨h,xh,hh,coherent x lev g xg gh gSide h xh hh⟩
      have count : (Finset.univ.filter (fun e : Edge G =>
          s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)).card ≤ 2 := by
        have sub : (Finset.univ.filter (fun e : Edge G =>
          s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)) ⊆ {d,f} := by
          intro e on
          simpa only [Finset.mem_insert,Finset.mem_singleton] using (pair e).mp (Finset.mem_filter.mp on).2
        exact (Finset.card_le_card sub).trans (by simpa using Finset.card_insert_le d ({f} : Finset (Edge G)))
      exact upper_relay_bounded_width P r upper pureAt riseWhite noEar cut.bond.matching (cut.bond.paired _) count
  exact no_deep_integer_bounded_bond P r cut.bond upper deep pSide width' noThree

#print axioms GuardedRelayResidual.no_deep_ordinary_early_outer_cut

/-- The only ordinary early outer omission still possible immediately precedes its own peak. -/
theorem GuardedRelayResidual.ordinary_early_outer_cut_is_adjacent
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (planP : ∃ q, StrandSlots P r q (corner p) outerP)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer ≤ level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) (corner p))
    : height P r (corner p) = 6*(cut.bond.firstLayer+1) := by
  let k := cut.bond.firstLayer
  obtain ⟨d,_,f,_,pair,_,trace,_⟩ := cut.ordinary_early_outer_cut_profile P r part ac bc cc
    qa qb qc ra sq none different pb tc first second source record planP early late past near component
  obtain ⟨_,fOld,fBand⟩ := (pair f).mpr (.inr rfl)
  obtain ⟨a,b,x,y,move,_,there,applied⟩ := trace
  obtain ⟨_,_,aSide⟩ := applied.2.resolve_right (fun h => h.1 fOld)
  have h := selected_at_height P r fOld aSide
  change height P r (corner a) = 6*oldEdgeLayer P r f at h
  have high : 6*(k+1)-1 < height P r (corner b) := by have := move.rise; omega
  have pHigh := (via_symm (strand_above P r there high)).1
  have mod := height_mod P r (corner p)
  simp [phase] at mod
  by_contra! diff
  have deep : 6*(k+2) ≤ height P r (corner p) := by omega
  exact cut.no_deep_ordinary_early_outer_cut P r part ac bc cc qa qb qc ra sq none noThree different
    pb tc first second source record planP early late past near component deep

#print axioms GuardedRelayResidual.ordinary_early_outer_cut_is_adjacent

end HeZhang.FacialMap.Sphere.Branch222
