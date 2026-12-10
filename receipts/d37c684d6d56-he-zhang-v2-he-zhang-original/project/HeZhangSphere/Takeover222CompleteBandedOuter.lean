import HeZhangSphere.Takeover222CompleteUpperClosure
import HeZhangSphere.RelayNight222Concavity
import HeZhangSphere.Split222RelayBetween

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private high_join edge_has_nonroot_face selected_layer_at_black shared_bridge_reaches_peak
  from HeZhangSphere.Takeover222CompleteHighProvenance
open private strand_addition_destination added_bridge_destination from HeZhangSphere.Takeover222CompleteOuterRise
open private GuardedRelayResidual.first_outer_slot StrandSlots.last_outer_move
  isolated_high_corner cap_rim_only_one_white RelayBond.no_one_white_cap from HeZhangSphere.Takeover222CompleteOuterTerminal
open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity
open private old_ear_is_exposed from HeZhangSphere.Branch330FractionalBondsRays
open private source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem early_extended_suffix {c : Face G → ZMod 3} {i j : ZMod 3}
    (ij : i ≠ j) {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {rank : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' rank (es.length+1))
    {H k : ℕ} (below : H < 6*k) {g : Face G} (mem : g ∈ vs) (high : 6*k ≤ height P r (corner g)) :
    Via (fun z => H < height P r z) (corner g) (corner y) := by
  induction walk generalizing rank with
  | nil => obtain rfl := List.mem_singleton.mp mem; exact ⟨below.trans_le high,.refl⟩
  | cons ends tag rest ih =>
    rcases List.mem_cons.mp mem with rfl|more
    · exact (RelayWalk.cons ends tag rest).ordered_high_suffix P r ij order below high
    · rw [List.length_cons,List.map_cons,List.range'_succ] at order
      exact ih (List.cons.inj order).2 more

private theorem one_full_ear_after_first_stop (sq : r.val.length = 4)
    {j h : ℕ} (stop : EndedRay P r j) (later : j ≤ h) :
    (fullEars P r (h+1)).card ≤ 1 := by
  classical
  let S (q : Face G) := decide (6*(h+1) ≤ height P r (corner q))
  have old : BoundaryAt S (level P r) h := by
    simpa only [Nat.add_sub_cancel] using full_level_boundary P r (h+1) (by omega)
  have root : S r = false := by simp [S,root_height]
  have sub : fullEars P r (h+1) ⊆ lowWhites P r S h := by
    intro x hx
    obtain ⟨white,xh,atCorner⟩ := (mem_fullEars P r).mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,?_,?_⟩
    · unfold level
      omega
    · rw [root]
      exact fun g xg => decide_eq_true (atCorner g xg).ge
  exact (Finset.card_le_card sub).trans
    ((Finset.card_le_card (old_ear_is_exposed P r old)).trans
      (stop.ordinary_ear_count_at_or_above P r sq S later))

/-- The early exterior cap uses the same terminal white endpoint on
its two paths even while the later source ray is still running. -/
theorem GuardedRelayResidual.no_bounded_early_outer_terminal_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    (movesC : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse))
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer ≤ level P r v)
    {H : ℕ} (pastU : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (top : height P r (corner p) = 6*(cut.bond.firstLayer+1))
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (corner p))
    : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := H < height P r z
  let K := 6*k+4
  let c := classColor (G := G) A B
  have kPos : 0 < k := by omega
  have clockOrder : height P r (center u) ≤ height P r (center v) := by
    unfold level at early late
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    clockOrder pastU
  have vHigh : D (center v) := by dsimp [D]; unfold level at late; omega
  have vToT : Via D (center v) (corner t) := by
    obtain ⟨x,_,exit,_⟩ := second.arms
    have xh := vHigh.trans exit.2.1
    exact ⟨vHigh,(Relation.ReflTransGen.single ⟨exit.1,vHigh,xh⟩).trans
      (exit.2.2.mono (fun _ _ step => ⟨step.1,vHigh.trans step.2.1,vHigh.trans step.2.2⟩))⟩
  have viaLate {g : Face G} (gs : v ∈ g.val) (high : D (corner g)) : Via D (corner g) (corner t) :=
    ⟨high,vToT.2.head ⟨.out gs,high,vHigh⟩⟩
  have clash {g : Face G} (gn : s g = !s r) (route : Via D (corner g) (corner t)) : False :=
    pt (high_join (via_symm (component g gn)) route)
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have fromC {g : Face G} (mem : g ∈ cut.vc.reverse) (high : 6*k ≤ height P r (corner g)) :
      Via D (corner g) (corner t) :=
    early_extended_suffix P r (by decide) (cut.walkC.reverse P r) orderC near mem high
  have stop := relay_night_mixed_ended_ray P r first
  have smallEars : (fullEars P r k).card ≤ 1 := by
    have cap := one_full_ear_after_first_stop P r sq stop (show level P r u ≤ k-1 by omega)
    rwa [show k-1+1 = k by omega] at cap
  obtain ⟨arrival⟩ := movesC (k-1) (by omega)
  obtain ⟨_,oldC,layerC⟩ := source_rhombus_old_layer P r (by decide) (cut.walkC.reverse P r) orderC arrival
  obtain ⟨_,g,_,atG,ds,_⟩ := (cut.walkC.reverse P r).edge_slot P r arrival.oldSlot
  have gEq := Option.some.inj (atG.symm.trans arrival.finishSlot)
  have finishOn : arrival.finish ∈ sides arrival.oldEdge := by simp [ds,gEq]
  have finish := selected_at_height P r oldC finishOn
  change height P r (corner arrival.finish) = 6*oldEdgeLayer P r arrival.oldEdge at finish
  rw [layerC] at finish
  have ear := source_rhombus_ear P r arrival finish
  rw [show k-1+1 = k by omega] at ear
  have nonrootHigh (g : Face G) (gn : s g = !s r) : 6*k ≤ height P r (corner g) := by
    apply Nat.le_of_not_gt
    intro low
    have h := (cut.bond.root_shore_below_first_layer P r low).symm.trans gn
    exact (by decide : ∀ a : Bool, a ≠ !a) _ h
  have pureAt (x : Fin n) (pure : Strict s (!s r) x) : k ≤ level P r x := by
    by_cases good : k ≤ level P r x
    · exact good
    exfalso
    have low := Nat.lt_of_not_ge good
    have ge := (cut.bond.first_layer_matched_root_side P r).2.1 x pure
    change k-1 ≤ level P r x at ge
    have eq : level P r x = k-1 := by omega
    have white := (cut.bond.first_layer_strict_vertex_fan P r eq pure).1
    have mod := height_mod P r (center x)
    simp [phase,white] at mod
    have hit : x ∈ fullEars P r k := by
      refine (mem_fullEars P r).mpr ⟨white,by unfold level at eq; omega,?_⟩
      intro g xg
      have gh := nonrootHigh g (pure g xg)
      have rad := height_of_radius P r xg
      simp [phase,white] at rad
      unfold level at eq
      omega
    have same := Finset.card_le_one.mp smallEars x hit arrival.white ear
    have gPure := pure _ (same.symm ▸ endpoints_on_face arrival.atOld finishOn)
    exact clash gPure (fromC (List.mem_iff_getElem?.mpr ⟨_,arrival.finishSlot⟩) (by omega))
  have pNe : p ≠ r := by rintro rfl; rw [root_height] at top; omega
  have lowOnP (x : Fin n) (xp : x ∈ p.val) : height P r (center x) ≤ K := by
    have low := zero_arity_centers P r pNe first.integer x xp
    have rad := height_of_radius P r xp
    dsimp [K]
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  have levelP (x : Fin n) (xp : x ∈ p.val) : level P r x = k := by
    have h := lowOnP x xp
    have rad := height_of_radius P r xp
    dsimp [K] at h
    unfold level
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  obtain ⟨cover,_,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    clockOrder (H := K) (by dsimp [K] at *; omega)
  have weak {x y : Site G} (path : Via (fun z => K < height P r z) x y) : Via D x y := by
    have lower (z : Site G) (hi : K < height P r z) : D z := by dsimp [D,K] at *; omega
    exact ⟨lower _ path.1,path.2.mono (fun _ _ s => ⟨s.1,lower _ s.2.1,lower _ s.2.2⟩)⟩
  have topUnique {g : Face G} (high : 6*k < height P r (corner g))
      (toP : Via D (corner g) (corner p)) : g = p := by
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    have lift : K < height P r (corner g) := by dsimp [K]; omega
    rcases cover _ lift with own|late|shared
    · exact isolated_high_corner P r lowOnP own
    · exact (pt (high_join (via_symm toP) (weak late))).elim
    · exact (pw (high_join (via_symm toP) (weak shared))).elim
  have uniquePeak := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have whiteOnly (x : Fin n) (white : P.part x = true) (pure : Strict s (!s r) x) : x ∈ p.val := by
    obtain ⟨L⟩ := link_exists (G := G) x
    have low := pureAt x pure
    have planted := pure _ (L.incident 0)
    by_cases more : k < level P r x
    · have hg := lower_relay_corner_height_ge_layer P r (rfl : level P r x = level P r x) (L.incident 0)
      have eq := topUnique (by omega) (component _ planted)
      have := levelP x (eq ▸ L.incident 0)
      omega
    have atK : level P r x = k := by omega
    have xh : D (center x) := by dsimp [D]; unfold level at atK; omega
    have toP := component _ planted
    have xToP : Via D (center x) (corner p) := ⟨xh,toP.2.head ⟨.back (L.incident 0),xh,toP.1⟩⟩
    obtain ⟨g,xg,gh⟩ : ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
      apply Classical.byContradiction
      intro absent
      have no (f : Face G) (xf : x ∈ f.val) : height P r (corner f) ≤ 6*k :=
        Nat.le_of_not_gt (fun h => absent ⟨f,xf,h⟩)
      have same := uniquePeak x (flat_white_is_peak P r white atK no)
      have actual : Via D (center w) (corner p) := same ▸ xToP
      exact pw (via_symm actual)
    have gd : D (corner g) := near.trans gh
    have eq := topUnique gh ⟨gd,xToP.2.head ⟨.out xg,gd,xh⟩⟩
    exact eq ▸ xg
  obtain ⟨g,gn⟩ : ∃ g, s g = !s r := by
    cases root : s r
    · simpa [s,root] using cut.bond.nonempty
    · simpa [s,root] using cut.bond.proper
  obtain ⟨x,xg,xPure,_⟩ := occupied_strict P cut.bond.flat g (by rw [cut.unit]; norm_num)
  have pureX : Strict s (!s r) x := gn ▸ xPure
  have pSide : s p = !s r := by
    cases col : P.part x
    · let y := cut.bond.matching.mate x
      have wy : P.part y = true := by simp [y,P.cross _ _ (cut.bond.matching.adjacent x),col]
      have py := cut.bond.paired _ _ pureX
      exact py p (whiteOnly y wy py)
    · exact pureX p (whiteOnly x col pureX)
  obtain ⟨seedP,seedT,srcP,_,caps⟩ := record.caps.sourced
  obtain ⟨slotP,slotT,slotU,slotV,planP,_,_,_,_,_,_,_,_,edges⟩ := caps.traced
  have earlyClassify (e : Edge G) (cross : s (left G e) ≠ s (right G e)) (old : selected P r e) :
      e ∈ cut.ab ∨ WithdrawalAtLayer P r slotP e := by
    obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r cross
    have lev := cut.bond.first e cross old
    have hi : H < 6*oldEdgeLayer P r e := by omega
    have rejectW (toW : Via D (corner g) (center w)) : False :=
      pw (high_join (via_symm (component g gn)) toW)
    rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with a|b|d
    · exact .inl a
    · rcases (edges e b).1 old with pArm|tArm|wArm|uPort|vPort|bridge
      · exact .inr pArm.2
      · exact (clash gn (tArm.1.selected_reaches_destination P r old hi gs)).elim
      · exact (rejectW (wArm.1.selected_reaches_destination P r old hi gs)).elim
      · have eq := selected_layer_at_black P r old uPort.1 uPort.2
        omega
      · exact (clash gn (viaLate (endpoints_on_face vPort.1 gs) (near.trans_le (nonrootHigh g gn)))).elim
      · exact (rejectW (shared_bridge_reaches_peak P r first.fractional old bridge hi gs)).elim
    · exact (clash gn ((cut.walkC.reverse P r).selected_in_endpoint_component P r (by decide) orderC
        (List.mem_reverse.mpr d) old hi gs)).elim
  obtain ⟨e,hit,value⟩ := GuardedRelayResidual.first_outer_slot P r cut
    (cut.walkA.ordered_one_removal P r cut.orderA) earlyClassify
  obtain ⟨a,b,z,move,be,route⟩ := StrandSlots.last_outer_move P r planP top hit
  have flat := cut.outer_center_flat P r part ac bc cc pb tc (.inl rfl) move (.peak first.integer)
  have bVal := blackEndpointValue_at P be move.start.black (F := cut.F)
  have zVal : cut.F z = cut.bond.band := by linarith
  have gap : 6*(level P r u+1) < height P r (corner p) := by omega
  have rejectLaterPort {e : Edge G} (port : SaddleSidePort P r v w e) (new : ¬selected P r e)
      (side : p ∈ sides e) : False := by
    have ph : D (corner p) := by dsimp [D]; omega
    cases port with
    | @third a₀ b₀ x es unused atX adj off black white same base tip cert =>
      have xv : D (center x) := by
        have mod := height_mod P r (center x)
        simp [phase,white] at mod
        dsimp [D]
        unfold level at late same
        omega
      have px := endpoints_on_face atX side
      have toP : Via D (corner p) (corner t) :=
        ⟨ph,(vToT.2.head ⟨.across (G.symmetric _ _ adj),xv,vHigh⟩).head ⟨.out px,ph,xv⟩⟩
      exact pt toP
    | twoThirds es unused atV atX adj black white same gh hh =>
      exact pt (viaLate (endpoints_on_face atV side) ph)
    | selectedAtBase _ _ old _ => exact new old

  have only (d : Edge G) (side : p ∈ sides d) (off : ¬atVertex z d) : load P cut.F d = 0 := by
    obtain ⟨aSide,bSide⟩ := side_contains side
    have new : ¬selected P r d := by simp [selected,levelP _ aSide,levelP _ bSide]
    have noA : d ∉ cut.ab := by
      intro aOn
      obtain ⟨x,xd,xRoute⟩ := (srcP d aOn).2 gap new side
      exact off ((xRoute.unique P r none route) ▸ xd)
    have noC : d ∉ cut.ca := by
      intro cOn
      have mem := (cut.walkC.reverse P r).edges_on P r c 0 2 (List.mem_reverse.mpr cOn) side
      exact pt (fromC mem (by omega))
    have noB : d ∉ cut.bt := by
      intro bOn
      have outside {g : Face G} (arm : StrandTraceEdge P r 0 (corner g) d) :
          Via D (corner p) (corner g) :=
        strand_addition_destination P r new arm side (by omega : 6*(k+1) ≤ height P r (corner p)) near
      rcases (edges d bOn).2 with port|own|lateArm|common|bridge
      · rcases port with uPort|vPort
        · exact (not_le_of_gt gap (uPort.height_bound P r p side))
        · exact rejectLaterPort vPort new side
      · obtain ⟨x,xd,xRoute⟩ := own.2 new side
        exact off ((xRoute.unique P r none route) ▸ xd)
      · exact pt (outside lateArm.1)
      · exact pw (strand_addition_destination P r new common side (by omega : 6*(k+1) ≤ height P r (corner p)) near)
      · exact pw (added_bridge_destination P r first.fractional bridge.1.1 side
          (by omega : 6*(k+1) ≤ height P r (corner p)) near)
    have load := cut.loads d
    unfold initial at load
    rw [height_load,if_neg new] at load
    simpa [toggle,noA,noB,noC] using load
  have rim := cap_rim_only_one_white P move.target move.white only (cut.unit p)
  exact RelayBond.no_one_white_cap P r cut.bond cut.binary cut.unit pSide move.target
    (by simpa [zVal] using rim) whiteOnly

theorem GuardedRelayResidual.no_bounded_early_outer_terminal
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    (movesC : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse))
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer ≤ level P r v)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (top : height P r (corner p) = 6*(cut.bond.firstLayer+1))
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => 6*cut.bond.firstLayer-3 < height P r z) (corner g) (corner p))
    : False := by
  exact cut.no_bounded_early_outer_terminal_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record movesC early late pastU (by omega) top component

#print axioms GuardedRelayResidual.no_bounded_early_outer_terminal

end HeZhang.FacialMap.Sphere.Branch222
