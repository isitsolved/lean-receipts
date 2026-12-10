import HeZhangSphere.Takeover222CompleteLatePotential

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween
open private terminal_white_at_source_finish from HeZhangSphere.RelayNight222MiddleSpan
open private relay_first_layer_pos relay_directed_cross from HeZhangSphere.Split222RelayBetween
open private load_edge_at_black_white from HeZhangSphere.Takeover222CompleteBlackTerminal
open private white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- On the floor of a long white late saddle, one first crossing
must come from the actual late source. -/
theorem GuardedRelayResidual.white_late_has_source_crossing
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    ∃ e ∈ cut.ca, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) ∧
      selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer := by
  have classify {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
      (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer) :
      e ∈ cut.ca ∨ innerU cut.bond.firstLayer = some e := by
    rcases cut.long_late_floor_crossing_slot P r part ac bc cc qa qb qc ra sq none uv pb tc
      first second record early late long past near mother cross old band with vHit|fromC|fromU
    · obtain ⟨_,third,_⟩ := mixed_centered_old_third P r second.port vHit old
      have black := third.black
      simp [white] at black
    · exact .inl fromC
    · exact .inr fromU.2.1
  obtain ⟨a,atA,ahA,ao,al,_⟩ := cut.bond.firstCrossings true
  obtain ⟨b,atB,ahB,bo,bl,_⟩ := cut.bond.firstCrossings false
  have aCut := relay_directed_cross P (s := cut.bond.shore) (e := a) (by simp [atA,ahA])
  have bCut := relay_directed_cross P (s := cut.bond.shore) (e := b) (by simp [atB,ahB])
  rcases classify aCut ao al with ca|ia
  · exact ⟨a,ca,aCut,ao,al⟩
  rcases classify bCut bo bl with cb|ib
  · exact ⟨b,cb,bCut,bo,bl⟩
  have eq := Option.some.inj (ia.symm.trans ib)
  simp [eq,atB] at atA

/-- The late white saddle's ordered source entry gives a unit rise
at the actual fan black vertex, hence the saddle is at least at the
cut value. This records the real edge from the last source corner. -/
theorem GuardedRelayResidual.white_late_source_port_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    {e : Edge G} (member : e ∈ cut.ca) (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) :
    cut.bond.band ≤ cut.F v ∧ ∃ q s : Face G, ∃ b : Fin n, ∃ d : Edge G,
      TwoThirds P r q b v s ∧ d ∈ cut.ca ∧ ¬selected P r d ∧ atVertex b d ∧
      q ∈ sides d ∧ cut.bond.band+1 ≤ cut.F b := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  let back := cut.walkC.reverse P r
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have pos := relay_first_layer_pos P r cut.bond
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have levels : level P r u < level P r v := early.trans_eq late
    unfold level at levels
    omega
  obtain ⟨_,pt,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second uv ordered past
  obtain ⟨_,seed,_,_,_,entry,_⟩ := source.ports
  obtain ⟨q,d,dOn,ends,new,qHeight,qAt,whiteData⟩ := entry
  obtain ⟨b,s,_,two,atB⟩ := whiteData white
  obtain ⟨move,_,_,_,unique⟩ := cut.late_floor_source_withdrawal P r source late
  have eq := unique e member old band
  have value := RelayBond.crossing_endpoint_value P r cut.bond cross (eq.symm ▸ move.atOld)
  have finish := move.finishSlot
  rw [show 2*(cut.bond.firstLayer-1)+2 = 2*level P r v by omega] at finish
  have same := Option.some.inj (finish.symm.trans qAt)
  have finishHeight : height P r (corner move.finish) = 6*k := by
    rw [same,qHeight]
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
  have q0 : c move.finish = 0 := by rw [same]; exact (fan_root_color P r c proper two.fan).trans r0
  obtain ⟨y,byAdj,atY,_⟩ := edge_at P r atB
  have yWhite : P.part y = true := by simp [P.cross _ _ byAdj,two.fan.1]
  have qSide : q ∈ sides d := by simp [ends]
  have yOn : y ∈ move.finish.val := same.symm ▸ endpoints_on_face atY qSide
  have minimum := terminal_white_at_source_finish P r cut.binary reverseLoads (by decide) (by decide)
    back (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC) orderC move
    q0 offA (cut.unit _) yOn
  have live := cut.added_edge_load_one P r new (.inr (.inr (List.mem_reverse.mp dOn)))
  have diff := load_edge_at_black_white P (F := cut.F) atB atY two.fan.1 yWhite
  have blackValue : cut.bond.band+1 ≤ cut.F b := by linarith
  have adj := G.symmetric _ _ two.across
  have limit := (white_neighbor_value P cut.binary white adj).2
  exact ⟨by linarith, q,s,b,d, two,List.mem_reverse.mp dOn,new,atB,qSide,blackValue⟩

#print axioms GuardedRelayResidual.white_late_has_source_crossing
#print axioms GuardedRelayResidual.white_late_source_port_value

end HeZhang.FacialMap.Sphere.Branch222
