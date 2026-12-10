import HeZhangSphere.RelayNight222MiddleSynchronization

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private relay_rank_at_slot from HeZhangSphere.Branch222FractionalCutGate
open private guarded_source_gate_rise terminal_white_at_source_finish from HeZhangSphere.RelayNight222MiddleSpan
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private ordinary_late_source_no_middle_addition ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem ranked_root_corner_absent {c : Face G → ZMod 3}
    {i : ZMod 3} (ir : (0 : ZMod 3) ≠ i)
    {q z : Face G} (q0 : c q = 0) {k : ℕ} (qh : height P r (corner q) = 6*k)
    {vs : List (Face G)} {len : ℕ}
    (order : vs.map (relayRank P r c i) = List.range' 1 len)
    (slot : vs[2*k]? = some z) (different : q ≠ z) : q ∉ vs := by
  intro found
  obtain ⟨index,here⟩ := List.mem_iff_getElem?.mp found
  have rank := relay_rank_at_slot P r order here
  have eq : index = 2*k := by
    simp [relayRank,q0,ir,qh] at rank
    omega
  rw [eq] at here
  exact different (Option.some.inj (here.symm.trans slot))

private theorem early_terminal_off_late_fan
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t z : Face G}
    (proper : ∀ e, classColor (G := G) A B (left G e) ≠ classColor A B (right G e))
    (rootColor : classColor (G := G) A B r = 0) (different : u ≠ v)
    (first : MixedExit P r u p w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {k : ℕ} (positive : 0 < k) (uk : level P r u = k)
    {b : Fin n} (lateArm : Arm P r source.baseC k z b) : z ∉ cut.va := by
  obtain ⟨seedP,_,_,_,entry,_,_,_⟩ := source.ports
  obtain ⟨q,e,_,_,_,_,qSlot,white⟩ := entry
  have differentCorner : z ≠ q := by
    cases color : P.part u
    · cases first.port with
      | @third u w p g L a b d ab ad bd th _ _ _ _ =>
        have slot := source.terminalA (L.face a) th
        have same := Option.some.inj (qSlot.symm.trans slot)
        intro eq
        have fan : Fan P r (L.face a) _ := (eq.trans same) ▸ lateArm.fan P r
        obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r th
        exact noFan _ fan
      | twoThirds two _ _ _ _ _ _ _ =>
        have uw := P.cross _ _ two.across
        simp [color,two.fan.1] at uw
    · obtain ⟨_,_,earlyArm,_,_⟩ := white color
      have exactArm : Arm P r source.baseA k q _ := uk ▸ earlyArm
      exact distinct_stopped_source_corners P r different.symm source.stopC source.stopA positive lateArm exactArm
  have z0 := (fan_root_color P r _ proper (lateArm.fan P r)).trans rootColor
  exact ranked_root_corner_absent P r (by decide) z0 (arm_height P r lateArm)
    cut.orderA (by simpa only [uk] using qSlot) differentCorner

/-- An exterior first-layer crossing pins both source ears. At an
unequal first saddle the later source's next actual white is one unit
higher. Any centered withdrawal on that next layer has at least this
larger value. -/
theorem GuardedRelayResidual.unequal_first_late_source_rises_with_fan
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (atFloor : cut.bond.firstLayer = level P r u) (order : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) :
    ((∀ e : Edge G, selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer+1 →
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) → e ∉ cut.ca) ∧
    (∀ q : Face G, Third P r q v → level P r v = cut.bond.firstLayer+1 → cut.bond.band < cut.F v)) ∧
    (∃ g b, Arm P r source.baseC cut.bond.firstLayer g b ∧ cut.bond.band < cut.F b) := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  have positive := relay_first_layer_pos P r cut.bond
  have late : k+1 ≤ level P r v := by omega
  obtain ⟨moveA⟩ := source.movesA (k-1) (by omega)
  obtain ⟨moveC⟩ := source.movesC (k-1) (by omega)
  obtain ⟨next⟩ := source.movesC k late
  obtain ⟨_,fixedC⟩ := cut.common_source_ears_at_band P r part ac bc cc ra sq different source positive
    (by omega) moveA moveC fromSource aOld aCross aLayer
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  obtain ⟨q,b,atQ,arm⟩ := source.traceC k (by omega)
  have start := Option.some.inj (next.startSlot.symm.trans atQ)
  have startHeight := start ▸ arm_height P r arm
  have off : next.start ∉ cut.va.reverse := fun mem =>
    early_terminal_off_late_fan P r proper rootColor different first cut source positive atFloor.symm arm
      (start ▸ List.mem_reverse.mp mem)
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have noMid := ordinary_late_source_no_middle_addition P r first.port second cut record unique
    (show level P r u ≤ k by omega) late next startHeight
  have loads (f : Edge G) : load P cut.F f =
      load P (initial P r) f + toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f +
        toggle P r cut.ab.reverse f := by
    simpa [toggle,List.mem_reverse] using (cut.loads f).trans
      (by ring : _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f + toggle P r cut.ab f)
  have sourceRise (l : ℕ) (pos : 0 < l)
      (prev : SourceRhombusOnWalk P r (l-1) cut.vc.reverse cut.ca.reverse)
      (up : SourceRhombusOnWalk P r l cut.vc.reverse cut.ca.reverse)
      (separate : up.start ∉ cut.va.reverse) (notOn : undirected (dartOf G up.arrival.across) ∉ cut.bt) :
      cut.F up.white = cut.F prev.white+1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse at prev
    simpa [List.mem_reverse,notOn] using source_gate_step_across_middle P r cut.binary loads proper rootColor
      (by decide) (by decide) (cut.walkC.reverse P r) (by simpa using cut.simpleC)
      (cut.walkB.reverse P r) (cut.walkA.reverse P r) orderC prev up separate
  have rise := sourceRise k positive moveC next off noMid
  have fanValue : cut.bond.band < cut.F b := by
    have notRoot : q ≠ r := by
      have h := arm_height P r arm
      intro eq
      rw [eq,root_height] at h
      omega
    have eq := nonroot_fan_center_unique P r notRoot (start ▸ next.fan) (arm.fan P r)
    have le := (white_neighbor_value P cut.binary next.arrival.wedge.2.1
      (G.symmetric _ _ next.arrival.across)).1
    rw [eq] at le
    linarith
  refine ⟨?_,q,b,arm,fanValue⟩
  constructor
  · intro e old layer cross on
    obtain ⟨on',old',layer'⟩ :=
      source_rhombus_old_layer P r (by decide) (cut.walkC.reverse P r) orderC next
    have eq := source.onceC _ (List.mem_reverse.mp on') old' _ on old (layer'.trans layer.symm)
    have atWhite : atVertex next.white e := eq ▸ next.atOld
    have value := atWhite.elim (fun eq => eq ▸ (cut.bond.flat e cross).1)
      (fun eq => eq ▸ (cut.bond.flat e cross).2)
    linarith
  · intro z third vz
    have done := next.finishSlot
    rw [show 2*k+2 = 2*level P r v by omega] at done
    have finish := Option.some.inj (done.symm.trans (source.terminalC z third))
    have zHeight : height P r (corner z) = 6*(k+1) := by
      rw [Third.corner_height_eq_layer P r third,vz]
    let H := 6*k+4
    let D (x : Site G) := H < height P r x
    have ordered : height P r (center u) ≤ height P r (center v) := by unfold level at order; omega
    have past : height P r (center u) ≤ H := by
      have mod := height_mod P r (center u)
      dsimp [H]
      unfold level at atFloor
      cases col : P.part u <;> simp [phase,col] at mod <;> omega
    obtain ⟨_,pt,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
      pb tc first second different ordered past
    have vHigh : D (center v) := by unfold level at vz; dsimp [D,H]; omega
    have toT : Via D (center v) (corner t) := by
      obtain ⟨_,_,door,_⟩ := second.arms
      exact ⟨vHigh,(Relation.ReflTransGen.single ⟨door.1,vHigh,vHigh.trans door.2.1⟩).trans
        (door.2.2.mono (fun _ _ h => ⟨h.1,vHigh.trans h.2.1,vHigh.trans h.2.2⟩))⟩
    have hz : D (corner z) := by dsimp [D,H]; omega
    have offFinish : next.finish ∉ cut.va.reverse := by
      rw [finish]
      intro found
      have route := ordered_member_above P r (by decide) cut.walkA cut.orderA
        (show H < 6*(k+1) by dsimp [H]; omega) (List.mem_reverse.mp found)
        (show 6*(k+1) ≤ height P r (corner z) by omega)
      exact pt (high_join (via_symm route) ⟨hz,toT.2.head ⟨Spoke.out third.incident,hz,vHigh⟩⟩)
    have finishColor : c next.finish = 0 := by
      rw [finish]
      exact (third_base_color P r third c proper).trans rootColor
    have bound := terminal_white_at_source_finish P r cut.binary loads (by decide) (by decide)
      (cut.walkC.reverse P r) (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC)
      orderC next finishColor offFinish (cut.unit _) (finish ▸ third.incident)
    linarith

theorem GuardedRelayResidual.unequal_first_late_source_rises
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (atFloor : cut.bond.firstLayer = level P r u) (order : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) :
    (∀ e : Edge G, selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer+1 →
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) → e ∉ cut.ca) ∧
    (∀ q : Face G, Third P r q v → level P r v = cut.bond.firstLayer+1 → cut.bond.band < cut.F v) := by
  exact (cut.unequal_first_late_source_rises_with_fan P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source record atFloor order fromSource aOld aCross aLayer).1

#print axioms GuardedRelayResidual.unequal_first_late_source_rises_with_fan
#print axioms GuardedRelayResidual.unequal_first_late_source_rises

end HeZhang.FacialMap.Sphere.Branch222
