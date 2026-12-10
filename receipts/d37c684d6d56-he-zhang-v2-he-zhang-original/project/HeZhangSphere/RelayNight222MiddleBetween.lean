import HeZhangSphere.RelayNight222MiddleBridge
import HeZhangSphere.RelayNight222UpperTrace
import HeZhangSphere.Takeover222CompleteHighProvenance

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private relay_night_rank_range_pairwise relay_night_ordered_source_reaches_above from HeZhangSphere.RelayNight222UpperTrace
open private relay_night_upper_join from HeZhangSphere.RelayNight222UpperComponent
open private relay_directed_cross from HeZhangSphere.Split222RelayBetween
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private edge_levels from HeZhangSphere.Split222RelayBelow
open private relay_night_terminal_slot terminal_white_at_source_finish from HeZhangSphere.RelayNight222MiddleSpan
open private Branch222.RelayWalk.head_slot Branch222.RelayWalk.end_slot cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two consecutive old edges surround an added edge in the interior
of an actual simple alternating walk. -/
theorem RelayWalk.withdrawals_flank_interior_addition
    {c : Face G → ZMod 3} {i j : ZMod 3} (ij : i ≠ j) {p t : Face G}
    {vs : List (Face G)} {es : List (Edge G)} (walk : RelayWalk P r c i j p t vs es)
    (simple : vs.Nodup) {e : Edge G} (on : e ∈ es) (added : ¬selected P r e)
    (interior : ∀ g ∈ sides e, g ≠ p ∧ g ≠ t) :
    ∃ a b : Edge G, a ≠ b ∧ a ∈ es ∧ b ∈ es ∧ selected P r a ∧ selected P r b ∧
      (∃ g ∈ sides e, g ∈ sides a) ∧ (∃ g ∈ sides e, g ∈ sides b) := by
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp on
  obtain ⟨g,h,gSlot,hSlot,ends,tag⟩ := walk.edge_slot P r here
  have gc : c g = i := (tag.resolve_right (fun h => added h.2.2)).1
  have hc : c h = j := (tag.resolve_right (fun h => added h.2.2)).2.1
  have bound : k < es.length := (List.getElem?_eq_some_iff.mp here).1
  have pos : 0 < k := by
    by_contra! eq
    obtain rfl : k = 0 := by omega
    exact (interior g (by simp [ends])).1
      (Option.some.inj (gSlot.symm.trans (Branch222.RelayWalk.head_slot P r walk)))
  have nxt : k+1 < es.length := by
    by_contra eq
    have same : k+1 = es.length := Nat.le_antisymm (Nat.succ_le_of_lt bound) (Nat.le_of_not_gt eq)
    rw [same] at hSlot
    exact (interior h (by simp [ends])).2
      (Option.some.inj (hSlot.symm.trans (Branch222.RelayWalk.end_slot P r walk)))
  let a := es[k-1]
  let b := es[k+1]
  have atA : es[k-1]? = some a := List.getElem?_eq_getElem (by omega)
  have atB : es[k+1]? = some b := List.getElem?_eq_getElem nxt
  obtain ⟨x,y,_,ySlot,asides,atag⟩ := walk.edge_slot P r atA
  obtain ⟨z,w,zSlot,_,bsides,btag⟩ := walk.edge_slot P r atB
  rw [show k-1+1 = k by omega] at ySlot
  have yg := Option.some.inj (ySlot.symm.trans gSlot)
  have zh := Option.some.inj (zSlot.symm.trans hSlot)
  subst y z
  have aOld := (atag.resolve_left (fun h => ij (gc.symm.trans h.2.1))).2.2
  have bOld := (btag.resolve_left (fun h => ij (h.1.symm.trans hc))).2.2
  have ne : a ≠ b := by
    intro eq
    have same : k-1 = k+1 :=
      (walk.edge_nodup P r c i j simple).getElem_inj_iff.mp eq
    omega
  exact ⟨a,b,ne,List.mem_iff_getElem?.mpr ⟨_,atA⟩,List.mem_iff_getElem?.mpr ⟨_,atB⟩,
    aOld,bOld,⟨g,by simp [ends],by simp [asides]⟩,⟨h,by simp [ends],by simp [bsides]⟩⟩

private theorem bridge_old_layer {w : Fin n} (peak : CenterPeak P r w) {e : Edge G}
    (old : selected P r e) (record : SharedBridgeTrace w e) :
    oldEdgeLayer P r e = level P r w := by
  obtain ⟨g,side,wg⟩ := record
  have gh := selected_at_height P r old side
  change height P r (corner g) = 6*oldEdgeLayer P r e at gh
  have rad := height_of_radius P r wg
  have higher := peak.1 g wg
  unfold level
  cases co : P.part w <;> simp [phase,co] at rad <;> omega

/-- The two ordinary source gates remain separated on the late floor
when the late shared arm continues above that floor. -/
def RelayNight222OrdinaryLateLayer (v w : Fin n) (k : ℕ) : Prop :=
  k < level P r v ∨ (k = level P r v ∧ level P r v < level P r w)

/-- Strictly between the saddle floors, a middle withdrawal away from
the early outer component can only use the early shared strand's
unique slot at that layer. -/
theorem RelayNight222MiddleTrace.earlier_shared_slot
    {u v w : Fin n} {p t : Face G} (second : MixedExit P r v t w)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)} {e : Edge G}
    (record : RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (unique : ∀ x, CenterPeak P r x → x = w)
    {k H : ℕ} (early : level P r u < k) (late : RelayNight222OrdinaryLateLayer P r v w k)
    (clearance : H < 6*k)
    (old : selected P r e) (band : oldEdgeLayer P r e = k)
    {g : Face G} (side : g ∈ sides e)
    (off : ¬Via (fun s => H < height P r s) (corner g) (corner p))
    (offCenter : k = level P r v → ¬atVertex v e) :
    innerU k = some e ∧ StrandTraceEdge P r 0 (center w) e := by
  have lateSide (h : RelayNight222SideLayers P r v w t e) : False := by
    have bound := h.1 g side
    have gh := selected_at_height P r old side
    change height P r (corner g) = 6*oldEdgeLayer P r e at gh
    rcases late with lt | ⟨eq,higher⟩
    · omega
    · rcases h.2.1 higher unique with centered | ⟨q,qe,high⟩
      · exact offCenter eq centered.2
      · have gt := selected_at_height P r old qe
        change height P r (corner q) = 6*oldEdgeLayer P r e at gt
        omega
  rcases record.1 old with outer|later|inner|later|uCenter|vCenter|bridge
  · exact (off (outer.1.1.selected_reaches_destination P r old (by omega) side)).elim
  · exact (lateSide later.2).elim
  · exact ⟨band ▸ inner.1.2 old,inner.1.1⟩
  · exact (lateSide later.2).elim
  · have b := selected_layer_at_black P r old uCenter.1 uCenter.2
    omega
  · have b := selected_layer_at_black P r old vCenter.1 vCenter.2
    rcases late with lt | ⟨eq,higher⟩
    · omega
    · exact (offCenter eq vCenter.1).elim
  · have b := bridge_old_layer P r second.fractional old bridge.1
    rcases late with lt | ⟨eq,higher⟩
    · have h := fractional_arm_height P r second.fractionalArm
      omega
    · omega

private theorem ordered_member_above {c : Face G → ZMod 3} {i j : ZMod 3}
    (ij : i ≠ j) {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {rank : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' rank (es.length+1))
    {H k : ℕ} (below : H < 6*k) {g : Face G} (mem : g ∈ vs) (high : 6*k ≤ height P r (corner g)) :
    Via (fun z => H < height P r z) (corner g) (corner y) := by
  induction walk generalizing rank with
  | nil =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨below.trans_le high,.refl⟩
  | cons ends tag rest ih =>
    rcases List.mem_cons.mp mem with rfl|more
    · exact (RelayWalk.cons ends tag rest).ordered_high_suffix P r ij order below high
    · rw [List.length_cons,List.map_cons,List.range'_succ] at order
      exact ih (List.cons.inj order).2 more

private theorem ordinary_late_source_no_middle_addition
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (earlyPort : MixedPort P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (unique : ∀ x, CenterPeak P r x → x = w)
    {k : ℕ} (early : level P r u ≤ k)
    (lateBound : k+1 ≤ level P r v)
    (move : SourceRhombusOnWalk P r k cut.vc.reverse cut.ca.reverse)
    (start : height P r (corner move.start) = 6*k) :
    undirected (dartOf G move.arrival.across) ∉ cut.bt := by
  let e := undirected (dartOf G move.arrival.across)
  have ends : (src G e = move.black ∧ dst G e = move.white) ∨
      (src G e = move.white ∧ dst G e = move.black) := by
    have pair : e.val.val = edge move.black move.white := edge_pair _
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  obtain ⟨bLevel,wLevel,_,_⟩ := Branch411.arrival_levels P r move.fan move.arrival
  have unused : ¬selected P r e := by
    rcases ends with ⟨l,h⟩|⟨l,h⟩ <;> simp [selected,l,h,bLevel,wLevel]
  have faceData (g : Face G) (on : g ∈ sides e) :
      move.white ∈ g.val ∧ height P r (corner g) = 6*(k+1) := by
    obtain ⟨l,h⟩ := side_contains on
    have bg : move.black ∈ g.val := ends.elim (fun v => v.1 ▸ l) (fun v => v.2 ▸ h)
    have wg : move.white ∈ g.val := ends.elim (fun v => v.2 ▸ h) (fun v => v.1 ▸ l)
    exact ⟨wg,by
      have rise := move.fan.2.2 g bg (fun eq => move.arrival.leftOld (eq ▸ wg))
      omega⟩
  intro mem
  have wBound := lateBound.trans (fractional_arm_height P r second.fractionalArm)
  rcases (record e mem).equal_addition_at_late_floor_hits_peak_or_early_white P r second.port unique
    (by omega) lateBound unused (fun g on => (faceData g on).2) with atPeak|⟨_,atEarly,earlyWhite⟩
  · rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rcases atPeak with h|h
    all_goals simp only [a,b] at h <;> rw [←h] at wBound <;> omega
  · have notBlack : u ≠ move.black := by
      intro eq
      have black := move.fan.1
      rw [←eq,earlyWhite] at black
      contradiction
    have whiteEq : u = move.white := by
      rcases ends with ⟨atB,atW⟩|⟨atW,atB⟩ <;> rcases atEarly with h|h
      · exact (notBlack (h.symm.trans atB)).elim
      · exact h.symm.trans atW
      · exact h.symm.trans atW
      · exact (notBlack (h.symm.trans atB)).elim
    have atU : atVertex u move.oldEdge :=
      (congrArg (fun x : Fin n => atVertex x move.oldEdge) whiteEq).mpr move.atOld
    have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    obtain ⟨_,oldMove,_⟩ :=
      source_rhombus_old_layer P r (by decide) (cut.walkC.reverse P r) orderC move
    cases earlyPort with
    | third _ _ _ _ h _ _ _ _ => simp [h.black] at earlyWhite
    | twoThirds two _ _ _ _ _ _ _ =>
      exact two_thirds_center_unselected P r two atU oldMove

private theorem relay_walk_one_crossing
    {c : Face G → ZMod 3} {i j : ZMod 3} {p t : Face G}
    {vs : List (Face G)} {es : List (Edge G)} (walk : RelayWalk P r c i j p t vs es)
    (nd : es.Nodup) (s : Face G → Bool) {d : Edge G} (on : d ∈ es)
    (cross : s (left G d) ≠ s (right G d))
    (only : ∀ e ∈ es, s (left G e) ≠ s (right G e) → e = d) : s p ≠ s t := by
  classical
  induction walk with
  | nil => simp at on
  | @cons x y z vs es e sides tag rest ih =>
    rcases List.mem_cons.mp on with eq | later
    · subst e
      have noTail := (List.nodup_cons.mp nd).1
      have tailSame (f : Edge G) (mem : f ∈ es) : s (left G f) = s (right G f) := by
        by_contra hit
        exact noTail ((only f (List.mem_cons_of_mem _ mem) hit) ▸ mem)
      have constant {c i j x y vs es} (w : RelayWalk P r c i j x y vs es)
          (h : ∀ f ∈ es, s (left G f) = s (right G f)) : s x = s y := by
        induction w with
        | nil => rfl
        | cons ends _ walk ih =>
          have first := mt (cross_iff_slots (s := s) ends).mpr (not_not.mpr (h _ (by simp)))
          exact (not_not.mp first).trans (ih (fun f mem => h f (List.mem_cons_of_mem _ mem)))
      have step := (cross_iff_slots (s := s) sides).mp cross
      exact fun same => step (same.trans (constant rest tailSame).symm)
    · have eSame : s x = s y := by
        by_contra hit
        have same := only e (by simp) ((cross_iff_slots (s := s) sides).mpr hit)
        exact (List.nodup_cons.mp nd).1 (same.symm ▸ later)
      exact fun same => (ih (List.nodup_cons.mp nd).2 later
        (fun f fm => only f (List.mem_cons_of_mem _ fm))) (eSame.symm.trans same)

/-- When the late exit is short, the previous actual source withdrawal
and the next source gate place the common white peak strictly above
the bond value. -/
theorem GuardedRelayResidual.ordinary_mother_short_peak_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer+1 = level P r v) (short : ShortArm P r v w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) z) :
    cut.bond.band < cut.F w := by
  classical
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have proper := classColor_proper part ac bc cc
  have pos : 0 < k := by omega
  have lateBound : k+1 ≤ level P r v := late.le
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have h : level P r u < level P r v := by omega
    unfold level at h
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered past
  obtain ⟨z,zType,belongs⟩ := mother
  have apart {q : Face G} (opp : cut.bond.shore q = !cut.bond.shore r) :
      ¬Via (fun x => H < height P r x) (corner q) (corner p) := by
    intro path
    have joined := relay_night_upper_join P r (via_symm path) (belongs q opp)
    rcases zType with rfl | rfl
    · exact pt joined
    · exact pw joined
  have noEarly {e : Edge G} (band : k ≤ oldEdgeLayer P r e)
      (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) (old : selected P r e) :
      e ∉ cut.ab := by
    intro on
    obtain ⟨q,side,opp⟩ := edge_has_nonroot_face r cross
    exact apart opp (cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA on old
      (show H < 6*oldEdgeLayer P r e by omega) side)
  have common
      {e : Edge G} (band : oldEdgeLayer P r e = k)
      (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
      (old : selected P r e) (on : e ∈ cut.bt) : innerU k = some e := by
    obtain ⟨q,side,opp⟩ := edge_has_nonroot_face r cross
    exact (record e on).earlier_shared_slot P r second unique early (.inl (by omega))
      (show H < 6*k by omega) old band side (apart opp) (fun h => by omega) |>.1
  obtain ⟨a,atA,ahA,aOld,aBand,aOn⟩ := cut.bond.firstCrossings true
  obtain ⟨b,atB,ahB,bOld,bBand,bOn⟩ := cut.bond.firstCrossings false
  have aCross := relay_directed_cross P (s := cut.bond.shore) (e := a) (by simp [atA,ahA])
  have bCross := relay_directed_cross P (s := cut.bond.shore) (e := b) (by simp [atB,ahB])
  have a' := aOn.resolve_left (noEarly (by change oldEdgeLayer P r a = k at aBand; omega) aCross aOld)
  have b' := bOn.resolve_left (noEarly (by change oldEdgeLayer P r b = k at bBand; omega) bCross bOld)
  have fromLate : ∃ d ∈ cut.ca, cut.bond.shore (left G d) ≠ cut.bond.shore (right G d) ∧
      selected P r d ∧ oldEdgeLayer P r d = k := by
    rcases a' with aMid|aLate
    · rcases b' with bMid|bLate
      · have one := common aBand aCross aOld aMid
        have two := common bBand bCross bOld bMid
        have eq := Option.some.inj (one.symm.trans two)
        simp [eq,atB] at atA
      · exact ⟨b,bLate,bCross,bOld,bBand⟩
    · exact ⟨a,aLate,aCross,aOld,aBand⟩
  obtain ⟨d,dOn,dCross,dOld,dBand⟩ := fromLate
  obtain ⟨lower⟩ := source.movesC (k-1) (by omega)
  obtain ⟨upper⟩ := source.movesC k (by omega)
  have back := cut.walkC.reverse P r
  have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  obtain ⟨lowerOn,lowerOld,lowerBand⟩ := source_rhombus_old_layer P r (by decide) back ord lower
  obtain ⟨upperOn,upperOld,upperBand⟩ := source_rhombus_old_layer P r (by decide) back ord upper
  have lowerEq := source.onceC _ (List.mem_reverse.mp lowerOn) lowerOld d dOn dOld
    (show oldEdgeLayer P r lower.oldEdge = oldEdgeLayer P r d by omega)
  have hStart : height P r (corner upper.start) = 6*k := by
    obtain ⟨q,b,qSlot,arm⟩ := source.traceC k (by omega)
    have eq := Option.some.inj (upper.startSlot.symm.trans qSlot)
    exact eq ▸ arm_height P r arm
  have startMem := List.mem_iff_getElem?.mpr ⟨_,upper.startSlot⟩
  have lowH : H < 6*k := by omega
  have off : upper.start ∉ cut.va.reverse := by
    intro mem
    have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA lowH
      (List.mem_reverse.mp mem) hStart.ge
    have toT := ordered_member_above P r (by decide) back ord lowH startMem hStart.ge
    exact pt (relay_night_upper_join P r (via_symm toP) toT)
  have noB := ordinary_late_source_no_middle_addition P r first.port second cut record unique early.le lateBound upper hStart
  have reverseLoads (f : Edge G) : load P cut.F f = load P (initial P r) f +
      toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f + toggle P r cut.ab.reverse f := by
    simpa [toggle,List.mem_reverse] using (cut.loads f).trans (by ring :
      _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f + toggle P r cut.ab f)
  have gateStep {l : ℕ} (pos : 0 < l)
      (prev : SourceRhombusOnWalk P r (l-1) cut.vc.reverse cut.ca.reverse)
      (next : SourceRhombusOnWalk P r l cut.vc.reverse cut.ca.reverse)
      (off : next.start ∉ cut.va.reverse) (noB : undirected (dartOf G next.arrival.across) ∉ cut.bt) :
      cut.F next.white = cut.F prev.white+1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse at prev
    have value := source_gate_step_across_middle P r cut.binary reverseLoads proper r0
      (by decide) (by decide) back (by simpa using cut.simpleC) (cut.walkB.reverse P r) (cut.walkA.reverse P r)
      ord prev next off
    simpa [List.mem_reverse,noB] using value
  have rise := gateStep pos lower upper off noB
  have atBand {b : Fin n} {f : Edge G} (on : atVertex b f)
      (cross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f)) :
      cut.F b = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat f cross).1) (fun eq => eq ▸ (cut.bond.flat f cross).2)
  have lowValue := atBand (lowerEq ▸ lower.atOld) dCross
  have vValue := cut.short_saddle_peak_value P r part ac bc cc ra second short
  obtain ⟨q,third,_⟩ := short
  have terminal := source.terminalC q third
  have finish := upper.finishSlot
  rw [show 2*k+2 = 2*level P r v by omega] at finish
  have eq := Option.some.inj (finish.symm.trans terminal)
  have finishMem := List.mem_iff_getElem?.mpr ⟨_,upper.finishSlot⟩
  have qHeight : height P r (corner q) = 6*(k+1) := by
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨i,atI⟩ := L.corners q third.incident
    have hv := (third_base_levels P r L i (atI.symm ▸ third)).1
    rw [atI] at hv
    have rem := height_mod P r (corner q)
    simp [phase] at rem
    omega
  have finishHigh : 6*k ≤ height P r (corner upper.finish) := by rw [eq,qHeight]; omega
  have finishOff : upper.finish ∉ cut.va.reverse := by
    intro on
    have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA lowH
      (List.mem_reverse.mp on) finishHigh
    have toT := ordered_member_above P r (by decide) back ord lowH finishMem finishHigh
    exact pt (relay_night_upper_join P r (via_symm toP) toT)
  have qColor : c upper.finish = 0 := by rw [eq]; exact (third_base_color P r third c proper).trans r0
  have vOn : v ∈ upper.finish.val := eq ▸ third.incident
  have minValue := terminal_white_at_source_finish P r cut.binary reverseLoads (by decide) (by decide)
    back (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC) ord upper
    qColor finishOff (cut.unit _) vOn
  linarith

/-- Neither the short late saddle nor its white-peak bridge can
supply an old crossing in the successor layer of a mother omission. -/
theorem GuardedRelayResidual.ordinary_mother_short_next_not_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer+1 = level P r v) (short : ShortArm P r v w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) z)
    {e : Edge G} (mid : e ∈ cut.bt) (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) :
    ¬(atVertex v e ∨ RelayNight222WhiteBridge P r w e) := by
  have rise := cut.ordinary_mother_short_peak_rise P r part ac bc cc qa qb qc ra sq none different
    pb tc first second source record early late short past near mother
  have vValue := cut.short_saddle_peak_value P r part ac bc cc ra second short
  have atBand {x : Fin n} (on : atVertex x e) : cut.F x = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  rintro (atV|bridge)
  · linarith [atBand atV]
  have wLevel := (short_arm_floor P r short).1
  obtain ⟨q,third,touch⟩ := short
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have white : P.part w = true := by simp [P.cross _ _ adj,third.black]
  obtain ⟨x,atX,value⟩ := cut.white_bridge_black_value P r part ac bc cc second.fractional white
    mid old (band.trans (late.trans wLevel)) bridge
  linarith [atBand atX]

/-- The successor layer is below or on a long late branch, or is
the floor of a short branch with its original exterior strand recorded. -/
def RelayNight222LateCoverage (v w : Fin n) (t : Face G)
    (slot : ℕ → Option (Edge G)) (j : ℕ) : Prop :=
  RelayNight222OrdinaryLateLayer P r v w j ∨
  (j = level P r v ∧ ShortArm P r v w ∧ RelayNight222OuterStart P r v w t slot)

theorem RelayNight222LateCoverage.le_floor {v w : Fin n} {t : Face G}
    {slot : ℕ → Option (Edge G)} {j : ℕ}
    (coverage : RelayNight222LateCoverage P r v w t slot j) : j ≤ level P r v :=
  coverage.elim (fun ordinary => ordinary.elim Nat.le_of_lt (fun h => h.1.le)) (fun h => h.1.le)

private theorem strand_old_layer_lt_its_peak {w : Fin n} {e : Edge G}
    (strand : StrandTraceEdge P r 0 (center w) e) (old : selected P r e) :
    oldEdgeLayer P r e < level P r w := by
  obtain ⟨g,h,x,y,move,_,rest,hit⟩ := strand
  obtain ⟨_,_,gSide⟩ := hit.2.resolve_right (fun h => h.1 old)
  have hg := selected_at_height P r old gSide
  change height P r (corner g) = 6*oldEdgeLayer P r e at hg
  have hh : 6*(oldEdgeLayer P r e+1)-1 < height P r (corner h) := by have := move.rise; omega
  have top := (via_symm (strand_above P r rest hh)).1
  change 6*(oldEdgeLayer P r e+1)-1 < height P r (center w) at top
  unfold level
  omega

/-- In the component containing the late saddle, an omitted bond whose
first old crossing is between the saddles and successor lies no higher
than the late floor, with a long shared arm at that floor, uses
only a single old layer. The late source withdrawal values separate the
two layers. Equal-height middle additions cannot occur at the next
source gate in these bands. -/
theorem GuardedRelayResidual.ordinary_mother_cut_profile
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : RelayNight222LateCoverage P r v w t outerT (cut.bond.firstLayer+1))
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) z) :
    ∃ d ∈ cut.ca, ∃ f ∈ cut.bt,
      (∀ e : Edge G, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
        selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer) ↔ e = d ∨ e = f) ∧
      cut.bond.shore t = !cut.bond.shore r ∧
      ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      (cut.bond.firstLayer-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ cut.bond.firstLayer) ∧
      (cut.bond.firstLayer-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ cut.bond.firstLayer) := by
  classical
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have proper := classColor_proper part ac bc cc
  have pos : 0 < k := by omega
  have lateBound : k+1 ≤ level P r v := late.le_floor P r
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have h : level P r u < level P r v := by omega
    unfold level at h
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered past
  obtain ⟨z,zType,belongs⟩ := mother
  have apart {q : Face G} (opp : cut.bond.shore q = !cut.bond.shore r) :
      ¬Via (fun x => H < height P r x) (corner q) (corner p) := by
    intro path
    have joined := relay_night_upper_join P r (via_symm path) (belongs q opp)
    rcases zType with rfl | rfl
    · exact pt joined
    · exact pw joined
  have noEarly {e : Edge G} (band : k ≤ oldEdgeLayer P r e)
      (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) (old : selected P r e) :
      e ∉ cut.ab := by
    intro on
    obtain ⟨q,side,opp⟩ := edge_has_nonroot_face r cross
    exact apart opp (cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA on old
      (show H < 6*oldEdgeLayer P r e by omega) side)
  have common {j : ℕ} (jl : k ≤ j) (jr : RelayNight222OrdinaryLateLayer P r v w j)
      {e : Edge G} (band : oldEdgeLayer P r e = j)
      (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
      (old : selected P r e) (on : e ∈ cut.bt) (safe : j = level P r v → ¬atVertex v e) : innerU j = some e := by
    obtain ⟨q,side,opp⟩ := edge_has_nonroot_face r cross
    exact (record e on).earlier_shared_slot P r second unique (by omega) jr
      (show H < 6*j by omega) old band side (apart opp) safe |>.1
  have needLate {j : ℕ} (jl : k ≤ j) (jr : RelayNight222OrdinaryLateLayer P r v w j)
      (safe : ∀ f : Edge G, cut.bond.shore (left G f) ≠ cut.bond.shore (right G f) →
        selected P r f → oldEdgeLayer P r f = j → j = level P r v → ¬atVertex v f)
      {e : Edge G}
      (band : oldEdgeLayer P r e = j)
      (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) (old : selected P r e) :
      ∃ d ∈ cut.ca, cut.bond.shore (left G d) ≠ cut.bond.shore (right G d) ∧
        selected P r d ∧ oldEdgeLayer P r d = j := by
    obtain ⟨a,atA,ahA,aOld,aBand,aOn⟩ :=
      relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cross old band true
    obtain ⟨b,atB,ahB,bOld,bBand,bOn⟩ :=
      relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cross old band false
    have aCross := relay_directed_cross P (s := cut.bond.shore) (e := a) (by simp [atA,ahA])
    have bCross := relay_directed_cross P (s := cut.bond.shore) (e := b) (by simp [atB,ahB])
    have a' := aOn.resolve_left (noEarly (by change oldEdgeLayer P r a = j at aBand; omega) aCross aOld)
    have b' := bOn.resolve_left (noEarly (by change oldEdgeLayer P r b = j at bBand; omega) bCross bOld)
    rcases a' with aMid|aLate
    · rcases b' with bMid|bLate
      · have one := common jl jr aBand aCross aOld aMid (safe a aCross aOld aBand)
        have two := common jl jr bBand bCross bOld bMid (safe b bCross bOld bBand)
        have eq := Option.some.inj (one.symm.trans two)
        simp [eq,atB] at atA
      · exact ⟨b,bLate,bCross,bOld,bBand⟩
    · exact ⟨a,aLate,aCross,aOld,aBand⟩
  obtain ⟨e,et,eh,eOld,eBand,_⟩ := cut.bond.firstCrossings true
  have eCross := relay_directed_cross P (s := cut.bond.shore) (e := e) (by simp [et,eh])
  have earlier : k < level P r v := by omega
  have safeK (f : Edge G) (eq : k = level P r v) : ¬atVertex v f := by omega
  obtain ⟨d,dOn,dCross,dOld,dBand⟩ := needLate le_rfl (.inl earlier) (fun e _ _ _ => safeK e)
    eBand eCross eOld
  obtain ⟨lower⟩ := source.movesC (k-1) (by omega)
  obtain ⟨upper⟩ := source.movesC k (by omega)
  have back := cut.walkC.reverse P r
  have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  obtain ⟨lowerOn,lowerOld,lowerBand⟩ := source_rhombus_old_layer P r (by decide) back ord lower
  obtain ⟨upperOn,upperOld,upperBand⟩ := source_rhombus_old_layer P r (by decide) back ord upper
  have lowerEq := source.onceC _ (List.mem_reverse.mp lowerOn) lowerOld d dOn dOld
    (show oldEdgeLayer P r lower.oldEdge = oldEdgeLayer P r d by omega)
  have hStart : height P r (corner upper.start) = 6*k := by
    obtain ⟨q,b,qSlot,arm⟩ := source.traceC k (by omega)
    have eq := Option.some.inj (upper.startSlot.symm.trans qSlot)
    exact eq ▸ arm_height P r arm
  have startMem := List.mem_iff_getElem?.mpr ⟨_,upper.startSlot⟩
  have lowH : H < 6*k := by omega
  have off : upper.start ∉ cut.va.reverse := by
    intro mem
    have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA lowH
      (List.mem_reverse.mp mem) hStart.ge
    have toT := ordered_member_above P r (by decide) back ord lowH startMem hStart.ge
    exact pt (relay_night_upper_join P r (via_symm toP) toT)
  have noB := ordinary_late_source_no_middle_addition P r first.port second cut record unique early.le lateBound upper hStart
  have reverseLoads (f : Edge G) : load P cut.F f = load P (initial P r) f +
      toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f + toggle P r cut.ab.reverse f := by
    simpa [toggle,List.mem_reverse] using (cut.loads f).trans (by ring :
      _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f + toggle P r cut.ab f)
  have gateStep {l : ℕ} (pos : 0 < l)
      (prev : SourceRhombusOnWalk P r (l-1) cut.vc.reverse cut.ca.reverse)
      (next : SourceRhombusOnWalk P r l cut.vc.reverse cut.ca.reverse)
      (off : next.start ∉ cut.va.reverse) (noB : undirected (dartOf G next.arrival.across) ∉ cut.bt) :
      cut.F next.white = cut.F prev.white+1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse at prev
    have value := source_gate_step_across_middle P r cut.binary reverseLoads proper r0
      (by decide) (by decide) back (by simpa using cut.simpleC) (cut.walkB.reverse P r) (cut.walkA.reverse P r)
      ord prev next off
    simpa [List.mem_reverse,noB] using value
  have rise := gateStep pos lower upper off noB
  have atBand {b : Fin n} {f : Edge G} (on : atVertex b f)
      (cross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f)) :
      cut.F b = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat f cross).1) (fun eq => eq ▸ (cut.bond.flat f cross).2)
  have lowValue := atBand (lowerEq ▸ lower.atOld) dCross
  have safeNext (f : Edge G) (cross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f))
      (old : selected P r f) (band : oldEdgeLayer P r f = k+1) (atFloor : k+1 = level P r v) :
      ¬atVertex v f := by
    intro vf
    obtain ⟨q,third,qh⟩ := mixed_centered_old_third P r second.port vf old
    rw [band] at qh
    obtain ⟨g,x,gSlot,arm⟩ := source.traceC k earlier
    have finish := relay_night_terminal_slot P r proper third qh pos source.stopC arm upper gSlot
    have finishMem := List.mem_iff_getElem?.mpr ⟨_,upper.finishSlot⟩
    have finishHigh : 6*k ≤ height P r (corner upper.finish) := by rw [finish,qh]; omega
    have finishOff : upper.finish ∉ cut.va.reverse := by
      intro on
      have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA lowH
        (List.mem_reverse.mp on) finishHigh
      have toT := ordered_member_above P r (by decide) back ord lowH finishMem finishHigh
      exact pt (relay_night_upper_join P r (via_symm toP) toT)
    have qColor : c upper.finish = 0 := by rw [finish]; exact (third_base_color P r third c proper).trans r0
    have vOn : v ∈ upper.finish.val := finish ▸ third.incident
    have minValue := terminal_white_at_source_finish P r cut.binary reverseLoads (by decide) (by decide)
      back (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC) ord upper
      qColor finishOff (cut.unit _) vOn
    have high := atBand vf cross
    linarith
  have noNext (f : Edge G) (cross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f))
      (old : selected P r f) (band : oldEdgeLayer P r f = k+1) : False := by
    rcases late with ordinary|⟨atLate,short,startT⟩
    · obtain ⟨a,aOn,aCross,aOld,aBand⟩ := needLate (Nat.le_succ k) ordinary safeNext band cross old
      have eq := source.onceC _ (List.mem_reverse.mp upperOn) upperOld a aOn aOld
        (show oldEdgeLayer P r upper.oldEdge = oldEdgeLayer P r a by omega)
      have high := atBand (eq ▸ upper.atOld) aCross
      linarith
    · have wLayer := atLate.trans (short_arm_floor P r short).1
      have tColor : c t = 2 := main_class_C_iff part |>.mpr tc
      have noRoot : c t ≠ c r := by rw [tColor,r0]; decide
      have viaLate {e : Edge G} (crossE : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
          (oldE : selected P r e) (bandE : oldEdgeLayer P r e = k+1) : e ∈ cut.ca := by
        have on := ((relay_crossing P cut.loads cut.bond.flat e crossE).mp oldE).resolve_left
          (noEarly (by omega) crossE oldE)
        rcases on with mid|tail
        · exfalso
          have gate := cut.ordinary_mother_short_next_not_peak P r part ac bc cc qa qb qc ra sq none
            different pb tc first second source record early atLate short past near ⟨z,zType,belongs⟩
            mid oldE crossE bandE
          rcases (record e mid).1 oldE with outer|later|shared|shared|uCenter|vCenter|bridge
          · obtain ⟨g,side,opp⟩ := edge_has_nonroot_face r crossE
            exact apart opp (outer.1.1.selected_reaches_destination P r oldE
              (show H < 6*oldEdgeLayer P r e by omega) side)
          · have h := startT.slot_strictly_above_floor P r proper noRoot none (later.1.2 oldE)
            omega
          · have := strand_old_layer_lt_its_peak P r shared.1.1 oldE
            omega
          · have := strand_old_layer_lt_its_peak P r shared.1.1 oldE
            omega
          · have := selected_layer_at_black P r oldE uCenter.1 uCenter.2
            omega
          · exact gate (.inl vCenter.1)
          · exact gate (.inr bridge.2.1)
        · exact tail
      obtain ⟨a,atA,ahA,aOld,aBand,_⟩ := relay_bond_layer_opposite_removals P r
        cut.loads cut.bond.flat (k+1) cross old band true
      obtain ⟨b,atB,ahB,bOld,bBand,_⟩ := relay_bond_layer_opposite_removals P r
        cut.loads cut.bond.flat (k+1) cross old band false
      have aCross := relay_directed_cross P (s := cut.bond.shore) (e := a) (by simp [atA,ahA])
      have bCross := relay_directed_cross P (s := cut.bond.shore) (e := b) (by simp [atB,ahB])
      have eq := source.onceC a (viaLate aCross aOld aBand) aOld b (viaLate bCross bOld bBand) bOld
        (aBand.trans bBand.symm)
      simp [eq,atB] at atA
  have bounded (f : Edge G) (cross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f)) :
      (k-1 ≤ level P r (src G f) ∧ level P r (src G f) ≤ k) ∧
      (k-1 ≤ level P r (dst G f) ∧ level P r (dst G f) ≤ k) := by
    obtain ⟨l,h⟩ := cut.bond.first_boundary_lower_bound P r cross
    have srcHi : level P r (src G f) ≤ k := by
      by_cases inside : level P r (src G f) ≤ k
      · exact inside
      exfalso
      have lo : level P r (src G e) < k+1 := by unfold oldEdgeLayer at eBand; omega
      have hi : k+1 ≤ level P r (src G f) := by omega
      obtain ⟨a,across,aOld,aBand⟩ := bond_crosses_intermediate_old_layer P r
        cut.bond.nonempty cut.bond.proper cut.bond.insideConnected cut.bond.outsideConnected eCross cross lo hi
      exact noNext a across aOld aBand
    have dstHi : level P r (dst G f) ≤ k := by
      by_cases inside : level P r (dst G f) ≤ k
      · exact inside
      exfalso
      have gap := edge_levels P r f
      exact noNext f cross (by unfold selected; omega) (by unfold oldEdgeLayer; omega)
    exact ⟨⟨l,srcHi⟩,h,dstHi⟩

  obtain ⟨f,ft,fh,fOld,fBand,fOn⟩ := relay_bond_layer_opposite_removals P r
    cut.loads cut.bond.flat k dCross dOld dBand (!cut.bond.shore (tail P d))
  have fCross := relay_directed_cross P (s := cut.bond.shore) (e := f) (by
    rw [ft,fh]; cases cut.bond.shore (tail P d) <;> decide)
  have fNe : f ≠ d := by
    intro eq
    subst f
    cases h : cut.bond.shore (tail P d) <;> simp [h] at ft
  have f' := fOn.resolve_left (noEarly (show k ≤ oldEdgeLayer P r f by change oldEdgeLayer P r f = k at fBand; omega) fCross fOld)
  have fMid := f'.resolve_right (fun on => fNe (source.onceC _ on fOld _ dOn dOld (fBand.trans dBand.symm)))
  have only (e : Edge G) (hit : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
      (old : selected P r e) (band : oldEdgeLayer P r e = k) : e = d ∨ e = f := by
    have whereOn := ((relay_crossing P cut.loads cut.bond.flat e hit).mp old).resolve_left
      (noEarly (band ▸ le_rfl) hit old)
    rcases whereOn with mid | late
    · exact .inr (Option.some.inj ((common le_rfl (.inl earlier) band hit old mid (safeK e)).symm.trans
        (common le_rfl (.inl earlier) fBand fCross fOld fMid (safeK f))))
    · exact .inl (source.onceC _ late old _ dOn dOld (band.trans dBand.symm))
  have peakSide : cut.bond.shore t = !cut.bond.shore r := by
    have ne := relay_walk_one_crossing P r cut.walkC
      (cut.walkC.edge_nodup P r _ 2 0 cut.simpleC) cut.bond.shore dOn dCross (fun e on hit => by
        have old := (relay_crossing P cut.loads cut.bond.flat e hit).mpr (.inr (.inr on))
        have band := cut.bond.first e hit old
        have lim := bounded e hit
        have eq : oldEdgeLayer P r e = k := by unfold oldEdgeLayer at *; omega
        exact source.onceC _ on old _ dOn dOld (eq.trans dBand.symm))
    exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ ne
  refine ⟨d,dOn,f,fMid,fun e => ⟨fun h => only e h.1 h.2.1 h.2.2,?_⟩,peakSide,bounded⟩
  rintro (rfl|rfl)
  · exact ⟨dCross,dOld,dBand⟩
  · exact ⟨fCross,fOld,fBand⟩

#print axioms GuardedRelayResidual.ordinary_mother_cut_profile
#print axioms GuardedRelayResidual.ordinary_mother_short_peak_rise
#print axioms GuardedRelayResidual.ordinary_mother_short_next_not_peak
#print axioms RelayWalk.withdrawals_flank_interior_addition
#print axioms RelayNight222MiddleTrace.earlier_shared_slot

end HeZhang.FacialMap.Sphere.Branch222
