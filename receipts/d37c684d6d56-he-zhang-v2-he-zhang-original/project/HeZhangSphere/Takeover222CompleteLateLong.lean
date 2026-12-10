import HeZhangSphere.Takeover222CompleteLateThirdNext

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private shared_strand_old_below_peak from HeZhangSphere.Takeover222CompleteSharedTerminal
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal
open private relay_directed_cross from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The first old edge of the continuing late third arm is at the
narrow entrance of that actual arm. -/
theorem RelayNight222InnerStart.first_third_wedge
    {v w : Fin n} {front : Face G} {slot : ℕ → Option (Edge G)}
    (start : RelayNight222InnerStart P r v w slot front) (black : P.part v = false)
    {e : Edge G} (hit : slot (level P r v+1) = some e) :
    ∃ (g : Face G) (b x : Fin n), height P r (corner g) = 6*(level P r v+1) ∧
      HighWedge P r g b ∧ atVertex b e ∧ x ∈ g.val ∧ x ∈ G.neighbors v := by
  cases start with
  | short empty _ => simp [empty] at hit
  | @third g x gh xg adj plan _ _ =>
    have idx : height P r (corner g)/6 = level P r v+1 := by omega
    cases plan with
    | blackEnd => simp at hit
    | whiteEnd => simp at hit
    | extend move old atB _ _ =>
      simp [idx] at hit
      exact ⟨g,_,x,gh,move.start,hit ▸ atB,xg,adj⟩
  | twoThirds _ white _ _ => simp [black] at white

/-- If a third late saddle's common peak lies beyond the successor
layer, the omission cannot cross that next layer. -/
theorem GuardedRelayResidual.no_long_third_late_successor_crossing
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
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (long : level P r v+1 < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) : False := by
  have value := cut.long_third_late_center_ge_band P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second third source record early late (by omega) past near mother
  obtain ⟨off,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  obtain ⟨_,_,_,_,_,startV⟩ := starts
  let j := cut.bond.firstLayer+1
  have jEq : j = level P r v+1 := by dsimp [j]; omega
  have one_slot {f : Edge G} (fc : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f))
      (fo : selected P r f) (fl : oldEdgeLayer P r f = j) :
      innerU j = some f := by
    have fAt := fl.trans jEq
    have forbid := cut.late_third_next_no_late_outer P r part ac bc cc ra none tc second third
      source record startT (early.trans_eq late) value fc fo fAt
    have on := (((relay_crossing P cut.loads cut.bond.flat f fc).mp fo).resolve_left
      (noEarly f fc fo)).resolve_right forbid.1
    obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r fc
    rcases (record f on).1 fo with outer|lateOuter|shared|lateShared|uCenter|vCenter|bridge
    · exact (off g gn (outer.1.1.selected_reaches_destination P r fo (by dsimp [j] at fl; omega) gs)).elim
    · exact (forbid.2 (fAt ▸ lateOuter.1.2 fo)).elim
    · exact fl ▸ shared.1.2 fo
    · obtain ⟨a,b,x,heightA,wedge,atB,xa,adj⟩ := startV.first_third_wedge P r third.black
        (fAt ▸ lateShared.1.2 fo)
      have rise := cut.late_third_port_rise P r none part ac bc cc ra second third source record
        (early.trans_eq late) heightA wedge xa adj
      have atBand := RelayBond.crossing_endpoint_value P r cut.bond fc atB
      linarith
    · have h := selected_layer_at_black P r fo uCenter.1 uCenter.2
      omega
    · have h := selected_layer_at_black P r fo vCenter.1 vCenter.2
      omega
    · have h := bridge_old_layer P r second.fractional fo bridge.1
      omega
  obtain ⟨a,atA,ahA,aOld,aBand,_⟩ := relay_bond_layer_opposite_removals P r
    cut.loads cut.bond.flat j cross old band true
  obtain ⟨b,atB,ahB,bOld,bBand,_⟩ := relay_bond_layer_opposite_removals P r
    cut.loads cut.bond.flat j cross old band false
  have acut := relay_directed_cross P (s := cut.bond.shore) (e := a) (by simp [atA,ahA])
  have bcut := relay_directed_cross P (s := cut.bond.shore) (e := b) (by simp [atB,ahB])
  have eq := Option.some.inj ((one_slot acut aOld aBand).symm.trans (one_slot bcut bOld bBand))
  simp [eq,atB] at atA

/-- The last possible successor layer in a long third-saddle
omission is also impossible when it is the common peak's layer. -/
theorem GuardedRelayResidual.no_terminal_third_late_successor_crossing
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
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (terminal : level P r w = level P r v+1)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) : False := by
  let c := classColor (G := G) A B
  let j := cut.bond.firstLayer+1
  have proper := classColor_proper part ac bc cc
  have value := cut.long_third_late_center_ge_band P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second third source record early late (by omega) past near mother
  obtain ⟨off,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have jEq : j = level P r w := by dsimp [j]; omega
  have inBridge {f : Edge G} (fc : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f))
      (fo : selected P r f) (fl : oldEdgeLayer P r f = j) :
      f ∈ cut.bt ∧ RelayNight222WhiteBridge P r w f ∧ (P.part w = false → atVertex w f) := by
    have fAt : oldEdgeLayer P r f = level P r v+1 := by dsimp [j] at fl; omega
    have forbid := cut.late_third_next_no_late_outer P r part ac bc cc ra none tc second third
      source record startT (early.trans_eq late) value fc fo fAt
    have on := (((relay_crossing P cut.loads cut.bond.flat f fc).mp fo).resolve_left
      (noEarly f fc fo)).resolve_right forbid.1
    obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r fc
    rcases (record f on).1 fo with outer|lateOuter|shared|lateShared|uCenter|vCenter|bridge
    · exact (off g gn (outer.1.1.selected_reaches_destination P r fo (by dsimp [j] at fl; omega) gs)).elim
    · exact (forbid.2 (fAt ▸ lateOuter.1.2 fo)).elim
    · have b := shared_strand_old_below_peak P r shared.1.1 fo
      omega
    · have b := shared_strand_old_below_peak P r lateShared.1.1 fo
      omega
    · have b := selected_layer_at_black P r fo uCenter.1 uCenter.2
      omega
    · have b := selected_layer_at_black P r fo vCenter.1 vCenter.2
      omega
    · exact ⟨on,bridge.2.1,fun h => bridge.2.2 h fo⟩
  obtain ⟨a,atA,ahA,aOld,aBand,_⟩ := relay_bond_layer_opposite_removals P r
    cut.loads cut.bond.flat j cross old band true
  obtain ⟨b,atB,ahB,bOld,bBand,_⟩ := relay_bond_layer_opposite_removals P r
    cut.loads cut.bond.flat j cross old band false
  have aCut := relay_directed_cross P (s := cut.bond.shore) (e := a) (by simp [atA,ahA])
  have bCut := relay_directed_cross P (s := cut.bond.shore) (e := b) (by simp [atB,ahB])
  obtain ⟨aOn,aPort,aBlack⟩ := inBridge aCut aOld aBand
  obtain ⟨bOn,bPort,bBlack⟩ := inBridge bCut bOld bBand
  have conflict (eq : a = b) : False := by simp [eq,atB] at atA
  cases wColor : P.part w
  · exact conflict (local_color_pair_unique P r c proper (aBlack wColor) (bBlack wColor)
      (cut.walkB.edge_colors P r aOn) (cut.walkB.edge_colors P r bOn))
  · obtain ⟨_,front,_,frontColor,_,startV⟩ := starts
    have frontInfo : ∃ y x : Fin n, height P r (corner front) = 6*(level P r v+1) ∧
        HighWedge P r front y ∧ w ∈ G.neighbors y ∧ w ∉ front.val ∧
        x ∈ front.val ∧ x ∈ G.neighbors v := by
      cases startV with
      | short _ vw =>
        have step := level_step r vw third.black
        omega
      | @third g x gh xg xv _ endF same =>
        have eq := same terminal
        rcases endF with ⟨wed,_⟩|⟨y,wed,yw,peak⟩
        · have bad := wed.black
          simp [wColor] at bad
        · exact ⟨y,x,eq.symm ▸ gh,wed,yw,white_end_outside P r wed yw peak,eq.symm ▸ xg,xv⟩
      | twoThirds _ white _ _ => simp [third.black] at white
    obtain ⟨y,x,fh,wedge,yw,wOff,xOn,xv⟩ := frontInfo
    have yValue := cut.late_third_port_rise P r none part ac bc cc ra second third source record
      (early.trans_eq late) fh wedge xOn xv
    obtain ⟨L⟩ := link_exists (G := G) w
    have sameOrigin {a b : Fin n} {f g : Face G}
        (wa : w ∈ G.neighbors a) (wb : w ∈ G.neighbors b)
        (af : a ∈ f.val) (bg : b ∈ g.val) (wf : w ∉ f.val) (wg : w ∉ g.val)
        (color : c f = c g) : a = b := by
      obtain ⟨i,ia⟩ := L.neighbors a (G.symmetric _ _ wa)
      obtain ⟨j,jb⟩ := L.neighbors b (G.symmetric _ _ wb)
      have ci := tip_color L c proper (ia.symm ▸ af) wf
      have cj := tip_color L c proper (jb.symm ▸ bg) wg
      have eq := around_distinct G c proper (L.incident i) (L.incident j)
        (ci.symm.trans (color.trans cj))
      exact ia.symm.trans ((congrArg L.nbr (L.faces eq)).trans jb)
    have mustC {f : Edge G} (fOn : f ∈ cut.bt)
        (fc : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f))
        (fo : selected P r f) (fPort : RelayNight222WhiteBridge P r w f) :
        ∃ z, w ∈ G.neighbors z ∧ atVertex z f ∧
          ∃ g, z ∈ g.val ∧ w ∉ g.val ∧ c g = 2 := by
      obtain ⟨z,_,zw,zf,g,gs,zg,out⟩ := fPort wColor fo
      rcases color_on_walk_edge P r cut.walkB fOn gs with one|two
      · have eq := sameOrigin zw yw zg wedge.onFace out wOff (one.trans frontColor.symm)
        have atBand := RelayBond.crossing_endpoint_value P r cut.bond fc (eq ▸ zf)
        linarith
      · exact ⟨z,zw,zf,g,zg,out,two⟩
    obtain ⟨z,zw,za,g,zg,wg,gc⟩ := mustC aOn aCut aOld aPort
    obtain ⟨h,hw,hb,f,hf,wf,fc⟩ := mustC bOn bCut bOld bPort
    have eq := sameOrigin zw hw zg hf wg wf (gc.trans fc.symm)
    exact conflict (local_color_pair_unique P r c proper za (eq.symm ▸ hb)
      (cut.walkB.edge_colors P r aOn) (cut.walkB.edge_colors P r bOn))

#print axioms RelayNight222InnerStart.first_third_wedge
#print axioms GuardedRelayResidual.no_long_third_late_successor_crossing
#print axioms GuardedRelayResidual.no_terminal_third_late_successor_crossing

end HeZhang.FacialMap.Sphere.Branch222
