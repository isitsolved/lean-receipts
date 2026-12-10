import HeZhangSphere.Takeover222CompleteEarlyWhiteNext

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private same_white_saddle_fans from HeZhangSphere.Takeover222CompleteEarlyWhiteAnchors
open private first_source_old_index from HeZhangSphere.Assembly222WhiteFloor
open private ranked_root_corner_absent from HeZhangSphere.RelayNight222MiddleUnequal
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private white_late_zero_off_candidate from HeZhangSphere.Takeover222CompleteLateWhiteSourceDefect
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal
open private load_edge_at_black_white edge_at_white_rim edge_at_dart_source_eq edge_at_dart_target_eq
  three_distinct_not_in_sides from HeZhangSphere.Takeover222CompleteBlackTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem crossed_source_black_high_face_has_exterior_white
    {A B C : List (List (Fin n))} {u v w b : Fin n} {p t q a g h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (two : TwoThirds P r q b u a)
    (bg : b ∈ g.val) (bh : b ∈ h.val) (qg : q ≠ g) (qh : q ≠ h) (gh : g ≠ h)
    {k : ℕ} (qH : height P r (corner q) = 6*k) (bHi : cut.bond.band < cut.F b)
    {c : Face G → ZMod 3} {opp : ZMod 3} (gColor : c g = opp)
    (quiet : ∀ {d : Edge G} {g' : Face G}, q ∈ sides d → g' ∈ sides d → c g' = opp →
      ¬selected P r d → load P cut.F d = 0)
    {e : Edge G} (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) (qe : q ∈ sides e)
    {z : Fin n} (ze : atVertex z e) (blackZ : P.part z = false) (zLev : level P r z = k)
    {l : Face G} (zl : z ∈ l.val) (lH : 6*k < height P r (corner l)) (lColor : c l = opp) :
    ∃ y, y ∈ q.val ∧ y ∈ h.val ∧ y ∈ l.val ∧ P.part y = true := by
  have zq := endpoints_on_face ze qe
  have contactValue {p' : Face G} (p'1 : c p' = opp) {b' y : Fin n}
      (black : P.part b' = false) (b'q : b' ∈ q.val)
      (touchQ : Touch q.val b' y) (touchP : Touch p'.val b' y)
      (bLev : level P r b' = k) (yLev : level P r y = k) : cut.F b' = cut.F y := by
    let adj := touch_adj (List.mem_toFinset.mp q.property) touchQ
    let d := undirected (dartOf G adj)
    have dq : q ∈ sides d := edge_at_white_rim touchQ
    have dp' : p' ∈ sides d := Disk.touch_has_side (by
      have da := edge_at_dart_source_eq adj
      have db := edge_at_dart_target_eq adj
      rcases da with a|a <;> rcases db with b|b
      · have concat := a.symm.trans b
        exact (unequal G (dartOf G adj) concat).elim
      · rwa [a,b]
      · rw [b,a]
        exact touchP.symm
      · have concat := a.symm.trans b
        exact (unequal G (dartOf G adj) concat).elim)
    have new : ¬selected P r d := by
      have da := edge_at_dart_source_eq adj
      have db := edge_at_dart_target_eq adj
      rcases da with a|a <;> rcases db with b|b
      · have concat := a.symm.trans b
        exact (unequal G (dartOf G adj) concat).elim
      · simp [selected,d,a,b,bLev,yLev]
      · simp [selected,d,a,b,bLev,yLev]
      · have concat := a.symm.trans b
        exact (unequal G (dartOf G adj) concat).elim
    have zero := quiet dq dp' p'1 new
    have wy : P.part y = true := by simp [P.cross _ _ adj,black]
    have eq := load_edge_at_black_white P (F := cut.F) (edge_at_dart_source_eq adj) (edge_at_dart_target_eq adj) black wy
    linarith
  obtain ⟨y,tzq,tzl⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp l.property) zq zl
  have yq := (touch_ends tzq).2
  have yl := (touch_ends tzl).2
  have wy : P.part y = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) tzq),blackZ]
  have yHi : height P r (corner q) < height P r (center y) := by
    have rad := height_of_radius P r yl
    have lm := height_mod P r (corner l)
    simp [phase,wy] at rad lm
    omega
  have yLev : level P r y = k := by
    have rad := height_of_radius P r yq
    simp [phase,wy] at rad
    unfold level
    omega
  have yValue := contactValue lColor blackZ zq tzq tzl zLev yLev
  have zBand := RelayBond.crossing_endpoint_value P r cut.bond cross ze
  obtain ⟨yG,tGQ,tGG⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp g.property) two.fan.2.1 bg
  obtain ⟨yH,tHQ,tHH⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp h.property) two.fan.2.1 bh
  have qRim := List.mem_toFinset.mp q.property
  have yGq := (touch_ends tGQ).2
  have yHq := (touch_ends tHQ).2
  have adG := touch_adj qRim tGQ
  have adH := touch_adj qRim tHQ
  have wG : P.part yG = true := by simp [P.cross _ _ adG,two.fan.1]
  have wH : P.part yH = true := by simp [P.cross _ _ adH,two.fan.1]
  have ghY : yG ≠ yH := by
    intro eq
    subst yH
    exact three_distinct_not_in_sides q g h qg qh gh
      (edge_at_white_rim tGQ) (edge_at_white_rim tGG) (edge_at_white_rim tHH)
  have yNotG : y ≠ yG := by
    intro eq
    have bLevel : level P r b = k := by
      have rad := height_of_radius P r two.fan.2.1
      have hi := fan_black_high P r two.fan b two.fan.2.1 two.fan.1
      simp [phase,two.fan.1] at rad
      unfold level
      omega
    have yGValue := contactValue gColor two.fan.1 two.fan.2.1 tGQ tGG bLevel (eq ▸ yLev)
    linarith [congrArg cut.F eq]
  obtain ⟨ear,adjEar,atEar,selEar⟩ := edge_at P r ze
  have we : P.part ear = true := by simp [P.cross _ _ adjEar,blackZ]
  have earq := endpoints_on_face atEar qe
  have earLow : height P r (center ear) < height P r (corner q) := by
    have step := (level_step r adjEar blackZ).resolve_left (selEar.mp old)
    unfold level at step zLev
    omega
  have yHMatch : y = yH := by
    apply Classical.byContradiction
    intro no
    have hiG := fan_neighbor_high P r two.fan yGq adG
    have hiH := fan_neighbor_high P r two.fan yHq adH
    have ge : yG ≠ ear := fun eq => Nat.lt_asymm (eq ▸ hiG) earLow
    have he : yH ≠ ear := fun eq => Nat.lt_asymm (eq ▸ hiH) earLow
    have ye : y ≠ ear := fun eq => Nat.lt_asymm (eq ▸ yHi) earLow
    have card := packing_length [yG,yH,y,ear] (q.val.filter P.part)
      (by simp [ghY,Ne.symm yNotG,Ne.symm no,ge,he,ye])
      (by simp [yGq,yHq,yq,earq,wG,wH,wy,we])
    have cnt := face_whites P q
    have len := (G.facial _ qRim).2
    simp only [List.length_cons,List.length_nil] at card
    omega
  have yh : y ∈ h.val := yHMatch.symm ▸ (touch_ends tHH).2
  exact ⟨y,yq,yh,yl,wy⟩

/-- The first AB source withdrawal can meet a high face only
through the same low white that lies on the actual exterior seed. -/
theorem GuardedRelayResidual.early_white_source_high_face_exterior_white
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w b : Fin n} {p t q a g h : Face G} (uv : u ≠ v)
    (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    (two : TwoThirds P r q b u a)
    (ug : u ∈ g.val) (uh : u ∈ h.val) (bg : b ∈ g.val) (bh : b ∈ h.val)
    (gh : g ≠ h) (g2 : classColor A B g = 2)
    (entry : RelayNight222SourcePortOnWalk P r source.baseA u h cut.va cut.ab)
    {e : Edge G} (on : e ∈ cut.ab) (old : selected P r e) (layer : oldEdgeLayer P r e = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    {z : Fin n} (ze : atVertex z e) (blackZ : P.part z = false)
    {l : Face G} (zl : z ∈ l.val) (lHigh : 6*cut.bond.firstLayer < height P r (corner l)) :
    classColor A B l = 2 ∧ ∃ y, y ∈ q.val ∧ y ∈ h.val ∧ y ∈ l.val ∧ P.part y = true := by
  classical
  let c := classColor (G := G) A B
  let k := level P r u
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have minFloor := atFloor.trans (min_eq_left early.le).symm
  obtain ⟨_,q',a',b',_,two',_,_,_,_,rise⟩ := cut.white_first_source_port_value P r part ac bc cc ra sq uv
    second source minFloor atFloor white (.inl on) old cross layer
  have fanEq := (same_white_saddle_fans P r two two').1
  have bHi : cut.bond.band < cut.F b := by linarith [congrArg cut.F fanEq]
  obtain ⟨q0,_,_,_,_,q0H,q0Slot,q0Data⟩ := entry
  obtain ⟨b0,a0,armA,two0,_⟩ := q0Data white
  have q0Eq := (same_white_saddle_fans P r two two0).2
  have qH : height P r (corner q) = 6*k := q0Eq ▸ q0H
  have qSlot : cut.va[2*k]? = some q := q0Eq ▸ q0Slot
  obtain ⟨pos,aStart,aEnd,startSlot,endSlot,eSide⟩ := first_source_old_index P r cut on old (layer.trans atFloor)
  have endEq : aEnd = q := Option.some.inj (endSlot.symm.trans qSlot)
  have eSide' : sides e = {aStart,q} := endEq ▸ eSide
  have qe : q ∈ sides e := by simp [eSide']
  have ae : aStart ∈ sides e := by simp [eSide']
  have zq := endpoints_on_face ze qe
  have za := endpoints_on_face ze ae
  have aStartH : height P r (corner aStart) = 6*oldEdgeLayer P r e := selected_at_height P r old ae
  have aLow : height P r (corner aStart) = 6*k := by rw [aStartH,layer,atFloor]
  have qq0 : c q = 0 := (fan_root_color P r c proper two.fan).trans r0
  have qaNe : q ≠ aStart := by
    intro eq
    exact (incident_pair_crossing eSide').mp cross (by rw [eq])
  have a1 : c aStart = 1 := (color_on_walk_edge P r cut.walkA on ae).resolve_left
    (fun eq => qaNe (around_distinct G c proper zq za (qq0.trans eq.symm)))
  have lH : 6*k < height P r (corner l) := by simpa [k,atFloor] using lHigh
  have ql : q ≠ l := fun eq => by rw [←eq,qH] at lH; omega
  have al : aStart ≠ l := fun eq => by rw [←eq,aLow] at lH; omega
  have l2 : c l = 2 := (by decide : ∀ a : ZMod 3, a ≠ 0 → a ≠ 1 → a = 2) _
    (fun eq => ql (around_distinct G c proper zq zl (qq0.trans eq.symm)))
    (fun eq => al (around_distinct G c proper za zl (a1.trans eq.symm)))
  have qOff : q ∉ cut.vc.reverse := by
    obtain ⟨qC,bC,atQ,armC⟩ := source.traceC k early
    have qNe := distinct_stopped_source_corners P r uv source.stopA source.stopC pos (q0Eq ▸ armA) armC
    have ordC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
      simpa using cut.orderC
    exact ranked_root_corner_absent P r (by decide) qq0 qH ordC atQ qNe
  have quiet {d : Edge G} {g' : Face G} (qd : q ∈ sides d) (gd : g' ∈ sides d)
      (gColor : c g' = 2) (new : ¬selected P r d) : load P cut.F d = 0 := by
    apply white_late_zero_off_candidate P r cut new
    · intro on
      have bad := color_on_walk_edge P r cut.walkA on gd
      change c g' = 0 ∨ c g' = 1 at bad
      rw [gColor] at bad
      exact (by decide : ¬((2 : ZMod 3) = 0 ∨ (2 : ZMod 3) = 1)) bad
    · intro on
      have bad := color_on_walk_edge P r cut.walkB on qd
      change c q = 1 ∨ c q = 2 at bad
      rw [qq0] at bad
      exact (by decide : ¬((0 : ZMod 3) = 1 ∨ (0 : ZMod 3) = 2)) bad
    · exact fun on => qOff ((cut.walkC.reverse P r).edges_on P r c 0 2 (List.mem_reverse.mpr on) qd)
  have zLev : level P r z = k := ((selected_layer_at_black P r old ze blackZ).symm.trans layer).trans atFloor
  have qg : q ≠ g := fun eq => two.outside (eq.symm ▸ ug)
  have qh : q ≠ h := fun eq => two.outside (eq.symm ▸ uh)
  exact ⟨l2,crossed_source_black_high_face_has_exterior_white P r cut two bg bh qg qh gh qH bHi g2 quiet
    old cross qe ze blackZ zLev zl lH l2⟩

#print axioms GuardedRelayResidual.early_white_source_high_face_exterior_white

end HeZhang.FacialMap.Sphere.Branch222
