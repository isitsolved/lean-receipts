import HeZhangSphere.Takeover222CompleteLateFloor
import HeZhangSphere.RelayNight222MiddleAnchor

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween
open private terminal_white_at_source_finish from HeZhangSphere.RelayNight222MiddleSpan
open private relay_first_layer_pos relay_directed_cross from HeZhangSphere.Split222RelayBetween
open private third_neighbor_low_flanks from HeZhangSphere.RelayNight222MiddlePortRim
open private white_opposite_wedge_unique from HeZhangSphere.RelayNight222MiddlePortRim
open private color_on_walk_edge dart_rim_data from HeZhangSphere.Branch222FractionalCutGate
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two level-preserving spokes from a one-third saddle along its
root-colored corner remain flat in the repaired potential. -/
theorem GuardedRelayResidual.third_root_spoke_flat
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w x : Fin n} {p t q : Face G} (cut : GuardedRelayResidual P r A B C u v w p t)
    (third : Third P r q v) (adj : x ∈ G.neighbors v) (same : level P r x = level P r v) :
    cut.F v = cut.F x := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have qColor : c q = 0 := (third_base_color P r third c proper).trans (by simp [c,classColor,ra])
  let d := dartOf G adj
  let e := undirected d
  have atV : atVertex v e := (dart_incident d).1
  have pairEq : e.val.val = edge v x := edge_pair _
  have ends : (src G e = v ∧ dst G e = x) ∨ (src G e = x ∧ dst G e = v) := by
    unfold src dst
    rw [pairEq]
    unfold edge
    split <;> simp
  have new : ¬selected P r e := by
    rcases ends with ⟨l,h⟩|⟨l,h⟩ <;> simp [selected,l,h,same]
  have sidesHeight : height P r (corner (left G e)) = height P r (corner (right G e)) :=
    (third.flat _ (endpoints_on_face atV (by simp [sides]))).trans
      (third.flat _ (endpoints_on_face atV (by simp [sides]))).symm
  have noA : e ∉ cut.ab := fun on =>
    (cut.walkA.ordered_addition_has_distinct_heights P r (by decide) cut.orderA on new) sidesHeight
  have orderC : cut.vc.reverse.map (relayRank P r c 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have noC : e ∉ cut.ca := fun on =>
    ((cut.walkC.reverse P r).ordered_addition_has_distinct_heights P r (by decide) orderC
      (List.mem_reverse.mpr on) new) sidesHeight
  have noB : e ∉ cut.bt := by
    intro on
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨i,iq⟩ := L.corners q third.incident
    obtain ⟨j,jx⟩ := L.neighbors x adj
    have different : i ≠ j := by
      intro eq
      rw [←jx,←eq] at same
      have low := (third_base_levels P r L i (iq.symm ▸ third)).2
      omega
    have touch : Touch q.val v x := iq ▸ jx ▸ (L.touches i j).mpr different
    have qe : q ∈ sides e := (dart_rim_data touch).1
    rcases color_on_walk_edge P r cut.walkB on qe with one|two
    · exact (by decide : (0 : ZMod 3) ≠ 1) (qColor.symm.trans one)
    · exact (by decide : (0 : ZMod 3) ≠ 2) (qColor.symm.trans two)
  have load' := cut.loads e
  unfold initial at load'
  rw [height_load,if_neg new] at load'
  have zero : load P cut.F e = 0 := by simpa [toggle,noA,noB,noC] using load'
  have white : P.part x = true := by simp [P.cross _ _ adj,third.black]
  rcases ends with ⟨l,h⟩|⟨l,h⟩
  · simpa [load,l,h,third.black,sub_eq_zero] using zero
  · simpa [load,l,h,white,sub_eq_zero] using zero

/-- If the late source crosses on a one-third saddle floor, the
repaired potential at that saddle is at least the cut value. -/
theorem GuardedRelayResidual.third_late_center_ge_band_of_source
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (third : Third P r q v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {e : Edge G} (eOn : e ∈ cut.ca) (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) :
    cut.bond.band ≤ cut.F v := by
  let k := cut.bond.firstLayer
  let H := 6*k-2
  let c := classColor (G := G) A B
  let back := cut.walkC.reverse P r
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have pos := relay_first_layer_pos P r cut.bond
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have levels : level P r u < level P r v := early.trans_eq late
    unfold level at levels
    omega
  have past : height P r (center u) ≤ H := by
    have mod := height_mod P r (center u)
    dsimp [H]
    unfold level at early
    cases b : P.part u <;> simp [phase,b] at mod <;> omega
  have near : H < 6*k := by dsimp [H]; omega
  obtain ⟨_,pt,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second uv ordered past
  obtain ⟨move,_,_,_,slot⟩ := cut.late_floor_source_withdrawal P r source late
  have eq := slot e eOn old band
  have value := RelayBond.crossing_endpoint_value P r cut.bond cross (eq.symm ▸ move.atOld)
  have finish := move.finishSlot
  rw [show 2*(cut.bond.firstLayer-1)+2 = 2*level P r v by omega] at finish
  have same := Option.some.inj (finish.symm.trans (source.terminalC q third))
  have finishHeight : height P r (corner move.finish) = 6*k := by
    rw [same,Third.corner_height_eq_layer P r third]
    dsimp [k]
    omega
  have orderC : cut.vc.reverse.map (relayRank P r c 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have offA : move.finish ∉ cut.va.reverse := by
    intro on
    have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA near
      (List.mem_reverse.mp on) finishHeight.ge
    have toT := ordered_member_above P r (by decide) back orderC near
      (List.mem_iff_getElem?.mpr ⟨_,move.finishSlot⟩) finishHeight.ge
    exact pt (high_join (via_symm toP) toT)
  have reverseLoads (a : Edge G) : load P cut.F a = load P (initial P r) a +
      toggle P r cut.ca.reverse a + toggle P r cut.bt.reverse a + toggle P r cut.ab.reverse a := by
    simpa [toggle,List.mem_reverse] using (cut.loads a).trans (by ring :
      _ = load P (initial P r) a + toggle P r cut.ca a + toggle P r cut.bt a + toggle P r cut.ab a)
  have q0 : c move.finish = 0 := by rw [same]; exact (third_base_color P r third c proper).trans r0
  have vOn : v ∈ move.finish.val := same ▸ third.incident
  have minimum := terminal_white_at_source_finish P r cut.binary reverseLoads (by decide) (by decide)
    back (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC) orderC move
    q0 offA (cut.unit _) vOn
  linarith

/-- The first narrow face reached through the late one-third saddle
increases the repaired potential by one from that saddle. -/
theorem GuardedRelayResidual.late_third_port_rise
    {A B C : List (List (Fin n))} (none : saddles P r = ∅)
    {u v w : Fin n} {p t q g : Face G}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (ra : r.val ∈ A)
    (second : MixedExit P r v t w) (third : Third P r q v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < level P r v)
    (heightG : height P r (corner g) = 6*(level P r v+1))
    {b x : Fin n} (wedge : HighWedge P r g b) (xg : x ∈ g.val) (vx : x ∈ G.neighbors v) :
    cut.F b = cut.F v+1 := by
  have base := Third.corner_height_eq_layer P r third
  have white : P.part x = true := by simp [P.cross _ _ vx,third.black]
  have flank := third_neighbor_low_flanks P r third base heightG vx
  have regular : arity P r g = 1 := by
    have pos : 0 < arity P r g := by
      by_contra! zero
      have gr : g ≠ r := by intro eq; rw [eq,root_height] at heightG; omega
      exact Nat.lt_asymm wedge.high (zero_arity_centers P r gr (by omega) b wedge.onFace)
    have upper : arity P r g ≤ 1 := by
      by_contra! tooMany
      have mem : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      simp [none] at mem
    omega
  have fromLocal {e : Edge G} (gs : g ∈ sides e)
      {y : Fin n} (on : atVertex y e) (vy : y ∈ G.neighbors v) : atVertex x e := by
    have whiteY : P.part y = true := by simp [P.cross _ _ vy,third.black]
    have low := third_neighbor_low_flanks P r third base heightG vy
    have equal := white_opposite_wedge_unique P r wedge xg (endpoints_on_face on gs) white whiteY flank low
    exact equal.symm ▸ on
  have fromStrand {L : ℕ} {dest : Site G} {e : Edge G}
      (gs : g ∈ sides e) (new : ¬selected P r e) (strand : StrandTraceEdge P r L dest e) : atVertex x e := by
    obtain ⟨a,d,z,y,step,_,rest,hit⟩ := strand
    exact StrandTraceEdge.addition_at_narrow_wedge P r regular wedge xg white flank
      ⟨a,d,z,y,step,Nat.zero_le _,rest,hit⟩ new gs
  have addedAt (e : Edge G) (new : ¬selected P r e) (gs : g ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex x e := by
    rcases on with fromA|fromB|fromC
    · rcases source.outerA e fromA with low|localPort|strand
      · have le := low g gs
        omega
      · have le := localPort.2.2 g gs
        omega
      · exact fromStrand gs new strand
    · rcases (record e fromB).2 with ⟨_,earlyPort|outer|inner⟩ | ⟨_,latePort|outer|inner⟩ | bridge
      · have le := earlyPort.height_bound P r g gs
        omega
      · exact fromStrand gs new outer
      · exact fromStrand gs new inner
      · cases latePort with
        | third _ _ on adj _ _ _ _ _ _ _ => exact fromLocal gs on adj
        | twoThirds _ _ _ _ _ _ whiteV _ _ _ => simp [third.black] at whiteV
        | selectedAtBase _ _ old _ => exact (new old).elim
      · exact fromStrand gs new outer
      · exact fromStrand gs new inner
      · have atPeak := bridge.2 new
        have wg := endpoints_on_face atPeak gs
        have above := second.fractional.1 g wg
        cases color : P.part w
        · obtain ⟨z,wz,_,sel⟩ := edge_at P r atPeak
          have lower := second.fractional.2 z wz
          have gap := centroid_gap r wz color
          have wm := height_mod P r (center w)
          have zm := height_mod P r (center z)
          have zw : P.part z = true := by simp [P.cross _ _ wz,color]
          simp [phase,color,zw] at wm zm
          exact (new (sel.mpr (by unfold level; omega))).elim
        · have high := (high_mem P r).mpr ⟨wg,color,above⟩
          rw [regular_high_wedge_no_high_white P r regular wedge] at high
          exact (List.not_mem_nil high).elim
    · rcases source.outerC e fromC with low | ⟨_,whiteV|⟨y,vy,on⟩,_⟩ | strand
      · have le := low g gs
        omega
      · simp [third.black] at whiteV
      · exact fromLocal gs on vy
      · exact fromStrand gs new strand
  have xLevel : level P r x = level P r v := by
    have step := level_step r vx third.black
    have rad := height_of_radius P r xg
    have mod := height_mod P r (center x)
    simp [phase,white] at rad mod
    unfold level at *
    omega
  have equal := cut.third_root_spoke_flat P r part ac bc cc ra third vx xLevel
  rw [cut.first_narrow_port_rise P r heightG regular wedge xg white addedAt,←equal]

/-- When the late common arm continues, at least one first crossing
is on the late source or meets the late saddle. This yields a lower
bound on the repaired value of any one-third late saddle. -/
theorem GuardedRelayResidual.long_third_late_center_ge_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (third : Third P r q v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    cut.bond.band ≤ cut.F v := by
  have classify {e : Edge G} {side : Bool}
      (tail : cut.bond.shore (tail P e) = side) (head : cut.bond.shore (head P e) = !side)
      (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer) :
      cut.bond.band ≤ cut.F v ∨ innerU cut.bond.firstLayer = some e := by
    have cross := relay_directed_cross P (s := cut.bond.shore) (e := e) (by
      rw [tail,head]
      cases side <;> decide)
    rcases cut.long_late_floor_crossing_slot P r part ac bc cc qa qb qc ra sq none uv pb tc
      first second record early late long past near mother cross old band with atV|fromC|common
    · exact .inl (RelayBond.crossing_endpoint_value P r cut.bond cross atV).ge
    · exact .inl (cut.third_late_center_ge_band_of_source P r part ac bc cc qa qb qc ra sq
        none uv pb tc first second third source early late fromC old band cross)
    · exact .inr common.2.1
  obtain ⟨e,et,eh,eo,el,_⟩ := cut.bond.firstCrossings true
  obtain ⟨f,ft,fh,fo,fl,_⟩ := cut.bond.firstCrossings false
  rcases classify et eh eo el with good|one
  · exact good
  rcases classify ft fh fo fl with good|two
  · exact good
  have eq := Option.some.inj (one.symm.trans two)
  simp [eq,ft] at et

#print axioms GuardedRelayResidual.third_root_spoke_flat
#print axioms GuardedRelayResidual.third_late_center_ge_band_of_source
#print axioms GuardedRelayResidual.late_third_port_rise
#print axioms GuardedRelayResidual.long_third_late_center_ge_band

end HeZhang.FacialMap.Sphere.Branch222
