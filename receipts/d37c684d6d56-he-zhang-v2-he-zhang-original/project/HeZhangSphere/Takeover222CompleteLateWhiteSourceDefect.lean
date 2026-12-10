import HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
import HeZhangSphere.Takeover222CompleteLateTransitions

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private radial_corner_at_other_side from HeZhangSphere.RelayNight222MiddlePortRim
open private late_source_old_index from HeZhangSphere.Takeover222CompleteLateWhiteOuterSource
open private late_white_exterior_rim_after_clear from HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal
open private load_edge_at_black_white edge_at_white_rim edge_at_dart_source_eq edge_at_dart_target_eq
  three_distinct_not_in_sides from HeZhangSphere.Takeover222CompleteBlackTerminal
open private ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_two_thirds_fans_agree {v b b' : Fin n} {q a q' a' g h : Face G}
    (two : TwoThirds P r q b v a) (other : TwoThirds P r q' b' v a')
    (vg : v ∈ g.val) (vh : v ∈ h.val) (bg : b ∈ g.val) (bh : b ∈ h.val)
    (gh : g ≠ h)
    (gHeight : height P r (corner g) = 6*(level P r v+1))
    (hHeight : height P r (corner h) = 6*(level P r v+1)) : b' = b ∧ q' = q := by
  obtain ⟨_,k,_,qH,vH⟩ := two_thirds_trace P r two
  obtain ⟨_,k',_,q'H,v'H⟩ := two_thirds_trace P r other
  have vk : level P r v = k := by unfold level; omega
  have a'H := other.low.trans q'H
  have ag : g ≠ a' := fun eq => by rw [eq,a'H,vk] at gHeight; omega
  have ah : h ≠ a' := fun eq => by rw [eq,a'H,vk] at hHeight; omega
  have b'g := radial_corner_at_other_side (G.symmetric _ _ other.across) other.opposite other.notShared g vg ag
  have b'h := radial_corner_at_other_side (G.symmetric _ _ other.across) other.opposite other.notShared h vh ah
  obtain ⟨d,db,ds⟩ := incident_dual_edge bg bh gh
  obtain ⟨e,eb,es⟩ := incident_dual_edge b'g b'h gh
  have ee := sides_injective (es.trans ds.symm)
  have sameB := same_black_endpoint (ee ▸ eb) db other.fan.1 two.fan.1
  have qg : q ≠ g := fun eq => two.outside (eq.symm ▸ vg)
  have qh : q ≠ h := fun eq => two.outside (eq.symm ▸ vh)
  have qEq : q' = q := (triangle_faces two.fan.2.1 bg bh qg qh gh (sameB ▸ other.fan.2.1)).resolve_right
    (fun bad => bad.elim (fun eq => other.outside (eq.symm ▸ vg)) (fun eq => other.outside (eq.symm ▸ vh)))
  exact ⟨sameB,qEq⟩

private theorem white_late_zero_off_candidate
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) {d : Edge G} (new : ¬selected P r d)
    (ab : d ∉ cut.ab) (bt : d ∉ cut.bt) (ca : d ∉ cut.ca) : load P cut.F d = 0 := by
  have eq := cut.loads d
  unfold initial at eq
  rw [height_load,if_neg new] at eq
  simpa [toggle,ab,bt,ca] using eq

private theorem white_late_source_fan_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b : Fin n} {p t q a g h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val) (bg : b ∈ g.val) (bh : b ∈ h.val)
    (gh : g ≠ h)
    (gHeight : height P r (corner g) = 6*(level P r v+1))
    (hHeight : height P r (corner h) = 6*(level P r v+1))
    {e : Edge G} (on : e ∈ cut.ca) (old : selected P r e) (layer : oldEdgeLayer P r e = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) : cut.bond.band < cut.F b := by
  obtain ⟨_,q',a',b',_,other,_,_,_,_,rise⟩ := cut.white_late_source_port_value P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white source early late past near on old layer cross
  have eq := (white_two_thirds_fans_agree P r two other vg vh bg bh gh gHeight hHeight).1
  linarith [congrArg cut.F eq]

/-- The low source withdrawal can expose a black vertex at the first
ring, but its high corner is rooted after clearing the exterior seed. -/
theorem GuardedRelayResidual.late_white_source_high_corner_root_after_clear
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b : Fin n} {p t q a g h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val) (bg : b ∈ g.val) (bh : b ∈ h.val)
    (gh : g ≠ h) (g1 : classColor A B g = 1)
    (gHeight : height P r (corner g) = 6*(level P r v+1))
    (hHeight : height P r (corner h) = 6*(level P r v+1))
    (entry : RelayNight222SourcePortOnWalk P r source.baseC v h cut.vc.reverse cut.ca.reverse)
    (hSide : cut.bond.shore h = !cut.bond.shore r) (reg : arity P r h = 1)
    {x : Fin n} (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r v+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z))
    {e : Edge G} (on : e ∈ cut.ca) (old : selected P r e) (layer : oldEdgeLayer P r e = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    {z : Fin n} (ze : atVertex z e) (blackZ : P.part z = false)
    {l : Face G} (zl : z ∈ l.val) (lHigh : 6*cut.bond.firstLayer < height P r (corner l)) :
    (if l = h then cut.bond.shore r else cut.bond.shore l) = cut.bond.shore r := by
  classical
  let c := classColor (G := G) A B
  let k := level P r v
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have bHi := white_late_source_fan_value P r part ac bc cc qa qb qc ra sq none uv pb tc first second white
    cut source early late past near two vg vh bg bh gh gHeight hHeight on old layer cross
  obtain ⟨q0,_,_,_,_,q0H,q0Slot,q0Data⟩ := entry
  obtain ⟨b0,a0,_,two0,_⟩ := q0Data white
  have q0Eq := (white_two_thirds_fans_agree P r two two0 vg vh bg bh gh gHeight hHeight).2
  have qH : height P r (corner q) = 6*k := q0Eq ▸ q0H
  have qSlot : cut.vc.reverse[2*k]? = some q := q0Eq ▸ q0Slot
  obtain ⟨_,aStart,aEnd,startSlot,endSlot,eSide⟩ := late_source_old_index P r cut on old (layer.trans late)
  have endEq : aEnd = q := Option.some.inj (endSlot.symm.trans qSlot)
  have eSide' : sides e = {aStart,q} := endEq ▸ eSide
  have qe : q ∈ sides e := by simp [eSide']
  have ae : aStart ∈ sides e := by simp [eSide']
  have zq := endpoints_on_face ze qe
  have za := endpoints_on_face ze ae
  have aStartH : height P r (corner aStart) = 6*oldEdgeLayer P r e := selected_at_height P r old ae
  have aLow : height P r (corner aStart) = 6*k := by rw [aStartH,layer,late]
  have qq0 : c q = 0 := (fan_root_color P r c proper two.fan).trans r0
  have qaNe : q ≠ aStart := by
    intro eq
    exact (incident_pair_crossing eSide').mp cross (by rw [eq])
  have a2 : c aStart = 2 := (color_on_walk_edge P r cut.walkC on ae).resolve_right
    (fun eq => qaNe (around_distinct G c proper zq za (qq0.trans eq.symm)))
  have lH : 6*k < height P r (corner l) := by simpa [k,late] using lHigh
  have ql : q ≠ l := fun eq => by rw [←eq,qH] at lH; omega
  have al : aStart ≠ l := fun eq => by rw [←eq,aLow] at lH; omega
  have l1 : c l = 1 := (by decide : ∀ a : ZMod 3, a ≠ 0 → a ≠ 2 → a = 1) _
    (fun eq => ql (around_distinct G c proper zq zl (qq0.trans eq.symm)))
    (fun eq => al (around_distinct G c proper za zl (a2.trans eq.symm)))
  have qOff : q ∉ cut.va := by
    intro qOn
    have ordered : height P r (center u) ≤ height P r (center v) := by unfold level at early late; omega
    obtain ⟨_,pt,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
      first second uv ordered past
    let back := cut.walkC.reverse P r
    have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
      simpa using cut.orderC
    have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA near qOn
      (show 6*cut.bond.firstLayer ≤ height P r (corner q) by rw [qH,late])
    have toT := ordered_member_above P r (by decide) back ord near
      (List.mem_iff_getElem?.mpr ⟨_,qSlot⟩) (show 6*cut.bond.firstLayer ≤ height P r (corner q) by rw [qH,late])
    exact pt (high_join (via_symm toP) toT)
  have contactValue {p' : Face G} (p'1 : c p' = 1) {b' y : Fin n}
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
    have ab : d ∉ cut.ab := fun on => qOff (cut.walkA.edges_on P r c 0 1 on dq)
    have bt : d ∉ cut.bt := by
      intro on
      have bad := color_on_walk_edge P r cut.walkB on dq
      change c q = 1 ∨ c q = 2 at bad
      rw [qq0] at bad
      exact (by decide : ¬((0 : ZMod 3) = 1 ∨ (0 : ZMod 3) = 2)) bad
    have ca : d ∉ cut.ca := by
      intro on
      have bad := color_on_walk_edge P r cut.walkC on dp'
      change c p' = 2 ∨ c p' = 0 at bad
      rw [p'1] at bad
      exact (by decide : ¬((1 : ZMod 3) = 2 ∨ (1 : ZMod 3) = 0)) bad
    have zero := white_late_zero_off_candidate P r cut new ab bt ca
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
  have zLev : level P r z = k := by
    have lev := selected_layer_at_black P r old ze blackZ
    omega
  have yValue := contactValue l1 blackZ zq tzq tzl zLev yLev
  have zBand := RelayBond.crossing_endpoint_value P r cut.bond cross ze
  have qg : q ≠ g := fun eq => two.outside (eq.symm ▸ vg)
  have qh : q ≠ h := fun eq => two.outside (eq.symm ▸ vh)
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
    have yGValue := contactValue g1 two.fan.1 two.fan.2.1 tGQ tGG bLevel (eq ▸ yLev)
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
  exact late_white_exterior_rim_after_clear P r two qH hHeight reg wedge hSide vh yq yh wy df hd hf both yl lH

#print axioms GuardedRelayResidual.late_white_source_high_corner_root_after_clear

end HeZhang.FacialMap.Sphere.Branch222
