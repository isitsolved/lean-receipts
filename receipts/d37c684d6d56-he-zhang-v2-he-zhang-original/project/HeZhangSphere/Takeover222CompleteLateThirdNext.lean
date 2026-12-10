import HeZhangSphere.Takeover222CompleteLatePotential

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private strand_old_layer_lt_its_peak bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The opposite pair in the short late-saddle component must use
an actual middle withdrawal, fixing the repaired saddle value. -/
theorem GuardedRelayResidual.short_late_center_eq_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    cut.F v = cut.bond.band := by
  have vw := (short_arm_floor P r short).1
  have equal := cut.short_saddle_peak_value P r part ac bc cc ra second short
  obtain ⟨q,third,touch⟩ := short
  have white : P.part w = true := by
    have adj := touch_adj (List.mem_toFinset.mp q.property) touch
    simp [P.cross _ _ adj,third.black]
  have proper := classColor_proper part ac bc cc
  have root : classColor (G := G) A B r = 0 := by simp [classColor,ra]
  have tColor : classColor A B t = 2 := (main_class_C_iff part).mpr tc
  have diff : classColor A B t ≠ classColor A B r := by rw [tColor,root]; decide
  obtain ⟨off,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have direct {e : Edge G} {side : Bool} (et : cut.bond.shore (tail P e) = side)
      (eh : cut.bond.shore (head P e) = !side) :
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) := by
    have h : cut.bond.shore (tail P e) ≠ cut.bond.shore (head P e) := by
      rw [et,eh]
      cases side <;> decide
    cases col : P.part (src G e) <;> simpa [tail,head,col,ne_comm] using h
  have mid : ∃ e ∈ cut.bt, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) ∧
      selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer := by
    obtain ⟨a,atA,ahA,ao,al,aOn⟩ := cut.bond.firstCrossings true
    obtain ⟨b,atB,ahB,bo,bl,bOn⟩ := cut.bond.firstCrossings false
    have acut := direct atA ahA
    have bcut := direct atB ahB
    rcases aOn.resolve_left (noEarly a acut ao) with am|aC
    · exact ⟨a,am,acut,ao,al⟩
    rcases bOn.resolve_left (noEarly b bcut bo) with bm|bC
    · exact ⟨b,bm,bcut,bo,bl⟩
    have same := source.onceC a aC ao b bC bo (al.trans bl.symm)
    simp [same,atB] at atA
  obtain ⟨e,middle,cross,old,layer⟩ := mid
  obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r cross
  rcases (record e middle).1 old with outer|lateOuter|shared|lateShared|uCenter|vCenter|bridge
  · exact (off g gn (outer.1.1.selected_reaches_destination P r old (by omega) gs)).elim
  · have bound := startT.slot_strictly_above_floor P r proper diff none (lateOuter.1.2 old)
    omega
  · have bound := strand_old_layer_lt_its_peak P r shared.1.1 old
    omega
  · have bound := strand_old_layer_lt_its_peak P r lateShared.1.1 old
    omega
  · have bound := selected_layer_at_black P r old uCenter.1 uCenter.2
    omega
  · exact (RelayBond.crossing_endpoint_value P r cut.bond cross vCenter.1)
  · obtain ⟨x,atX,value⟩ := cut.white_bridge_black_value P r part ac bc cc second.fractional
      white middle old (layer.trans (late.trans vw)) bridge.2.1
    have hv := RelayBond.crossing_endpoint_value P r cut.bond cross atX
    linarith

/-- Any old first crossing in the short late-saddle component gives a
lower bound on the repaired saddle potential, including a white bridge. -/
theorem GuardedRelayResidual.short_late_center_ge_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    cut.bond.band ≤ cut.F v :=
  (cut.short_late_center_eq_band P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second short source record startT early late past near mother).ge

/-- With the late third saddle's value bounded below by the cut
value, both exterior withdrawals at its first higher layer stay on
one side of the cut. -/
theorem GuardedRelayResidual.late_third_next_no_late_outer
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (tc : t.val ∈ C)
    (second : MixedExit P r v t w) (third : Third P r q v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < level P r v)
    (value : cut.bond.band ≤ cut.F v)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = level P r v+1) :
    e ∉ cut.ca ∧ outerT (level P r v+1) ≠ some e := by
  have proper := classColor_proper part ac bc cc
  have tColor : classColor A B t = 2 := (main_class_C_iff part).mpr tc
  have root : classColor (G := G) A B r = 0 := by simp [classColor,ra]
  have diff : classColor A B t ≠ classColor A B r := by rw [tColor,root]; decide
  have forbid {g : Face G} {b x : Fin n} (heightG : height P r (corner g) = 6*(level P r v+1))
      (wedge : HighWedge P r g b) (bOn : atVertex b e) (xg : x ∈ g.val) (adj : x ∈ G.neighbors v) :
      False := by
    have rise := cut.late_third_port_rise P r none part ac bc cc ra second third
      source record early heightG wedge xg adj
    have atBand := RelayBond.crossing_endpoint_value P r cut.bond cross bOn
    linarith
  constructor
  · intro on
    have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    have once : OneRemovalPerLayer P r cut.ca.reverse := by simpa [OneRemovalPerLayer] using source.onceC
    obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      (cut.walkC.reverse P r).first_outer_withdrawal_wedge P r proper (by decide) third.black tColor orderC
        once (fun e on => source.outerC e (List.mem_reverse.mp on)) (List.mem_reverse.mpr on) old band
    exact forbid h w bOn xg adj
  · intro hit
    obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ := startT.first_third_wedge P r proper diff none third.black hit
    exact forbid h w bOn xg adj

/-- A short late-saddle omission in the mother component has no
old crossing on the successor layer. -/
theorem GuardedRelayResidual.no_short_late_successor_crossing
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) : False := by
  have value := cut.short_late_center_ge_band P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second short source record startT early late past near mother
  have peak := (short_arm_floor P r short).1
  obtain ⟨q,third,_⟩ := short
  have forbid := cut.late_third_next_no_late_outer P r part ac bc cc ra none tc second third
    source record startT (early.trans_eq late) value cross old (by omega)
  obtain ⟨off,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have on := (((relay_crossing P cut.loads cut.bond.flat e cross).mp old).resolve_left
    (noEarly e cross old)).resolve_right forbid.1
  obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r cross
  rcases (record e on).1 old with outer|lateOuter|shared|lateShared|uCenter|vCenter|bridge
  · exact off g gn (outer.1.1.selected_reaches_destination P r old (by omega) gs)
  · exact forbid.2 ((show oldEdgeLayer P r e = level P r v+1 by omega) ▸ lateOuter.1.2 old)
  · have h := strand_old_layer_lt_its_peak P r shared.1.1 old
    omega
  · have h := strand_old_layer_lt_its_peak P r lateShared.1.1 old
    omega
  · have h := selected_layer_at_black P r old uCenter.1 uCenter.2
    omega
  · have h := selected_layer_at_black P r old vCenter.1 vCenter.2
    omega
  · have h := bridge_old_layer P r second.fractional old bridge.1
    omega

#print axioms GuardedRelayResidual.short_late_center_eq_band
#print axioms GuardedRelayResidual.short_late_center_ge_band
#print axioms GuardedRelayResidual.late_third_next_no_late_outer
#print axioms GuardedRelayResidual.no_short_late_successor_crossing

end HeZhang.FacialMap.Sphere.Branch222
