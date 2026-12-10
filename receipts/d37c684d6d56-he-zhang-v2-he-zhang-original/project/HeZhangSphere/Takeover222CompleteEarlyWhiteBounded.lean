import HeZhangSphere.Takeover222CompleteEarlyWhiteDefect
import HeZhangSphere.Branch330IntegerLowCharge
import HeZhangSphere.Takeover222CompleteLateWhiteCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private height_level_high_iff stable_component_rim boundary_of_high_component from HeZhangSphere.Branch330IntegerLowCharge
open private upper_path_lower_threshold from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private only_two_mixed_centers from HeZhangSphere.Takeover222CompleteCloseUpper
open private isolated_high_corner from HeZhangSphere.Takeover222CompleteOuterTerminal
open private face_height_of_high_vertex from HeZhangSphere.Takeover222CompleteUpperShell
open private bandBlack from HeZhangSphere.Sprint222CommonDifferent
open private black_endpoint_eq_bandBlack from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private black_two_low_corners_selected from HeZhangSphere.Takeover222CompleteLateTransitions
open private third_lost_white_count ringWhite ringBlack ringUpperBlack_card_le from HeZhangSphere.RelayNight222MiddleBounded
open private rollback_nonnegative_of_ring_balance from HeZhangSphere.Takeover222CompleteLateWhiteCharge
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal
open private strict_above_bounded no_deep_integer_bounded_bond from HeZhangSphere.Takeover222CompleteUpperBounded
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem separated_deep_corners_full_width {h : ℕ} (pos : 0 < h) {p t : Face G}
    (ha : 6*h < height P r (corner p)) (hb : 6*h < height P r (corner t))
    (separate : ¬Via (fun z => 6*h < height P r z) (corner p) (corner t))
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    12 ≤ boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) := by
  classical
  obtain ⟨a,aR⟩ := List.exists_mem_of_length_pos (l := p.val)
    (by have := (G.facial _ (List.mem_toFinset.mp p.property)).2; omega)
  obtain ⟨b,bR⟩ := List.exists_mem_of_length_pos (l := t.val)
    (by have := (G.facial _ (List.mem_toFinset.mp t.property)).2; omega)
  let L := highComponent P r h a
  let R := highComponent P r h b
  have apart (x : Fin n) (la : L x = true) (rb : R x = true) : False := by
    let D (z : Site G) := 6*h < height P r z
    have aHigh : D (center a) := (height_level_high_iff P r h a).mpr (stable_component_rim P r ha aR)
    have bHigh : D (center b) := (height_level_high_iff P r h b).mpr (stable_component_rim P r hb bR)
    have lift {u v : Fin n} (walk : Branch222.PrimalPath (G := G) (fun x => h ≤ level P r x) u v) :
        Relation.ReflTransGen (fun x y => Spoke x y ∧ D x ∧ D y) (center u) (center v) := by
      induction walk with
      | refl => exact .refl
      | tail _ step ih =>
        exact ih.tail ⟨Spoke.across step.1,(height_level_high_iff P r h _).mpr step.2.1,
          (height_level_high_iff P r h _).mpr step.2.2⟩
    have AL := lift ((highComponent_iff P r).mp la).2
    have BR := lift ((highComponent_iff P r).mp rb).2
    have intoA : Via D (corner p) (center a) :=
      ⟨ha,Relation.ReflTransGen.single ⟨Spoke.out aR,ha,aHigh⟩⟩
    have toB := via_symm (show Via D (center b) (center x) from ⟨bHigh,BR⟩)
    have bridge : Via D (corner p) (corner t) :=
      ⟨ha,((intoA.2.trans AL).trans toB.2).tail ⟨Spoke.back bR,bHigh,hb⟩⟩
    exact separate bridge
  have disjoint : Disjoint (gateEdges G L) (gateEdges G R) := by
    apply Finset.disjoint_left.mpr
    intro e le re
    have lx := (gateEdges_iff e).mp le
    have rx := (gateEdges_iff e).mp re
    rcases boundary_of_high_component P r le with ⟨ls,ld⟩|⟨ld,ls⟩
    · have lLow : L (dst G e) = false :=
        Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt ld) ((highComponent_iff P r).mp h).1)
      rcases boundary_of_high_component P r re with ⟨rs,rd⟩|⟨rd,rs⟩
      · have rLow : R (dst G e) = false :=
          Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt rd) ((highComponent_iff P r).mp h).1)
        exact apart _ (Bool.eq_true_of_not_eq_false (fun eq => lx (eq.trans lLow.symm)))
          (Bool.eq_true_of_not_eq_false (fun eq => rx (eq.trans rLow.symm)))
      · omega
    · have lLow : L (src G e) = false :=
        Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt ls) ((highComponent_iff P r).mp h).1)
      rcases boundary_of_high_component P r re with ⟨rs,rd⟩|⟨rd,rs⟩
      · omega
      · have rLow : R (src G e) = false :=
          Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt rs) ((highComponent_iff P r).mp h).1)
        exact apart _ (Bool.eq_true_of_not_eq_false (fun eq => lx (lLow.trans eq.symm)))
          (Bool.eq_true_of_not_eq_false (fun eq => rx (rLow.trans eq.symm)))
  let H (x : Fin n) := decide (h ≤ level P r x)
  have subset : gateEdges G L ∪ gateEdges G R ⊆ gateEdges G H := by
    intro e m
    have add {x} (hit : e ∈ gateEdges G (highComponent P r h x)) :
        e ∈ gateEdges G H := (gateEdges_iff e).mpr
      ((boundary_of_high_component P r hit).elim
        (fun ⟨p,q⟩ => by simp [H,p,Nat.not_le_of_gt q])
        (fun ⟨p,q⟩ => by simp [H,p,Nat.not_le_of_gt q]))
    exact (Finset.mem_union.mp m).elim add add
  have width := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint,gateEdges_card_eq,gateEdges_card_eq,gateEdges_card_eq] at width
  have lw : 6 ≤ boundaryLength (G := G) L := high_component_width_ge_six P r pos ha aR noThree
  have rw' : 6 ≤ boundaryLength (G := G) R := high_component_width_ge_six P r pos hb bR noThree
  exact (Nat.add_le_add lw rw').trans width

private theorem strand_integer_eq_of_not_rising {p h : Face G}
    (route : Strand P r h (corner p)) (bound : height P r (corner p) ≤ height P r (corner h)) : h = p := by
  cases route with
  | peak => rfl
  | @extend h g b y _ step rest =>
    have rises := step.rise
    have up := (via_symm (strand_above P r rest
      (show height P r (corner h) < height P r (corner g) by omega))).1
    omega

/-- At an adjacent isolated exterior peak, any other high face
meeting the exterior peak's white rim uses the actual white saddle. -/
private theorem early_white_shallow_outer_rim_only_saddle
    (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (early : level P r u < level P r v)
    (pHeight : height P r (corner p) = 6*(level P r u+1))
    (pr : p ≠ r) {y : Fin n} (yp : y ∈ p.val) (white : P.part y = true)
    {l : Face G} (yl : y ∈ l.val) (lp : l ≠ p)
    (lHigh : 6*level P r u < height P r (corner l)) : y = u := by
  let K := 6*level P r u+4
  have low (x : Fin n) (xp : x ∈ p.val) : height P r (center x) ≤ K := by
    have below := zero_arity_centers P r pr first.integer x xp
    have rad := height_of_radius P r xp
    dsimp [K]
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  obtain ⟨z,ypTouch,ylTouch⟩ := common_edge_at_vertex
    (List.mem_toFinset.mp p.property) (List.mem_toFinset.mp l.property) yp yl
  have zp := (touch_ends ypTouch).2
  have zl := (touch_ends ylTouch).2
  have yz := touch_adj (List.mem_toFinset.mp p.property) ypTouch
  have black : P.part z = false := by simp [P.cross _ _ yz,white]
  have lMod := height_mod P r (corner l)
  simp [phase] at lMod
  have habove : K < height P r (corner p) := by dsimp [K]; omega
  have labove : K < height P r (corner l) := by dsimp [K]; omega
  rcases upper_white_bridge_or_two_thirds P r black (G.symmetric _ _ yz) lp.symm zp zl yp yl habove labove with
    path|⟨q,a,two,_⟩
  · exact (lp (isolated_high_corner P r low (via_symm path))).elim
  · have eq := only_two_mixed_centers P r sq uv first second (.inr ⟨_,_,_,two⟩)
    refine eq.resolve_right ?_
    intro eq
    have bound := low y yp
    rw [eq] at bound
    dsimp [K] at bound
    unfold level at early bound
    omega

/-- The bounded cut at an unequal early white saddle is impossible.
The tentative width-six cut has an adjacent exterior peak, which
then removes the early source black defect from the rollback count. -/
theorem GuardedRelayResidual.no_bounded_unequal_early_white_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (inner : RelayNight222InnerSeed P r u w innerU)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    False := by
  classical
  let k := cut.bond.firstLayer
  let j := k+1
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  let R (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  have atMin := atFloor.trans (min_eq_left early.le).symm
  have laterWhite : level P r v = k → P.part v = true := by intro eq; omega
  have earlyWhite : level P r u = k → P.part u = true := fun _ => white
  obtain ⟨a,aOn,d,dOn,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second atMin earlyWhite laterWhite
  obtain ⟨aCross,aOld,aLayer⟩ := (pair a).mpr (.inl rfl)
  obtain ⟨dCross,dOld,dLayer⟩ := (pair d).mpr (.inr rfl)
  have pureAt := cut.white_first_floor_no_strict_low P r part ac bc cc sq uv first second source atMin earlyWhite laterWhite
  have fanSafe {f : Face G} {x : Fin n} (fan : Fan P r f x) (lev : level P r x = k)
      (e : Edge G) (on : atVertex x e) : s (left G e) = s (right G e) := by
    have value := cut.unequal_first_white_fan_safe P r part ac bc cc qa qb qc ra sq none uv pb tc
      first second source record atFloor early white (.inl aOn) aOld aCross aLayer fan lev
    apply Classical.byContradiction
    intro hit
    linarith [RelayBond.crossing_endpoint_value P r cut.bond hit on]
  have width := (cut.bounded_first_saddle_high_width P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second source atMin pureAt fanSafe bounded).1
  have ears := relay_night_middle_full_ears_le_one P r sq (relay_night_mixed_ended_ray P r first)
    (show level P r u ≤ k by exact atFloor.symm.le)
  have width6 : boundaryLength (G := G) R ≤ 6 := by
    change boundaryLength (G := G) R ≤ 3+3*(fullEars P r (k+1)).card at width
    omega
  obtain ⟨pOpp,tOpp⟩ := cut.white_first_bounded_outer_peaks P r first second atMin earlyWhite laterWhite bounded
  have allHigh (g : Face G) (hi : 6*k < height P r (corner g)) : s g = !s r := by
    obtain ⟨cover,_⟩ := cut.bounded_unequal_first_high_regions P r part ac bc cc qa qb qc ra sq none uv pb tc
      first second atFloor early bounded
    exact (cover g hi).elim (fun h => h.2.trans pOpp) (fun h => h.2.trans tOpp)
  have rEq : R = (fun x => decide (j ≤ level P r x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [R,decide_eq_true_eq]
    refine ⟨fun h => h.1,?_⟩
    intro hi
    obtain ⟨L⟩ := link_exists (G := G) x
    have gHigh := face_height_of_high_vertex P r (j := j) (L.incident 0) hi
    have hi' : k < level P r x := by change j ≤ level P r x; exact hi
    exact ⟨hi',(allHigh (L.face 0) (by change 6*(k+1) ≤ height P r (corner (L.face 0)) at gHigh; omega)) ▸
      strict_above_bounded P r bounded hi' (L.incident 0)⟩
  have ordered : height P r (center u) ≤ height P r (center v) := by unfold level at early; omega
  have past : height P r (center u) ≤ 6*k+4 := by
    have mod := height_mod P r (center u)
    simp [phase,white] at mod
    unfold level at atFloor
    omega
  obtain ⟨_,apart,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc first second uv ordered past
  obtain ⟨tSeed,tHeight,tPath⟩ := second.integerArm
  have tDeep := (via_symm (strand_above P r tPath
    (show 6*(k+2)-1 < height P r (corner tSeed) by omega))).1
  have pShallow : height P r (corner p) ≤ 6*j := by
    apply Nat.le_of_not_gt
    intro deep
    have strictApart : ¬Via (fun z => 6*j < height P r z) (corner p) (corner t) :=
      fun route => apart (upper_path_lower_threshold P r (show 6*k+4 ≤ 6*j by dsimp [j]; omega) route)
    have wide := separated_deep_corners_full_width P r (h := j) (by dsimp [j]; omega) deep
      (show 6*j < height P r (corner t) by dsimp [j]; omega) strictApart noThree
    rw [rEq] at width6
    omega
  obtain ⟨q,opp,g,h,b,two,ug,gHeight,g2,gPlan,uh,bh,bg,gh,hHeight,hPath,entry⟩ :=
    cut.early_white_inner_plan P r part ac bc cc qa qb qc ra sq none uv pb tc first second source white inner early
  have hEq : h = p := strand_integer_eq_of_not_rising P r hPath (pShallow.trans (by dsimp [j,k]; omega))
  subst p
  have hr : h ≠ r := fun eq => by rw [eq,root_height] at hHeight; omega
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have wHigh := upper_arm_floor P r (relay_shared_floors P r first second uv early.le).1
  have highWhite (x : Fin n) (whiteX : P.part x = true) (lev : level P r x = k) :
      ∃ f : Face G, x ∈ f.val ∧ 6*k < height P r (corner f) := by
    apply Classical.byContradiction
    intro absent
    have flat (f : Face G) (xf : x ∈ f.val) : height P r (corner f) ≤ 6*k :=
      Nat.le_of_not_gt (fun hi => absent ⟨f,xf,hi⟩)
    have eq := unique x (flat_white_is_peak P r whiteX lev flat)
    rw [eq] at lev
    omega
  have defects (x : Fin n) (black : P.part x = false) (lev : level P r x = k)
      (low : ∃ f : Face G, x ∈ f.val ∧ height P r (corner f) = 6*k ∧ s f = !s r)
      (high : ∃ f : Face G, x ∈ f.val ∧ 6*k < height P r (corner f) ∧ s f = !s r) :
      Strict s (!s r) x ∨ x = bandBlack P d := by
    by_cases pure : Strict s (!s r) x
    · exact .inl pure
    right
    obtain ⟨l,xl,lH,lMark⟩ := low
    obtain ⟨j,xj,jH,jMark⟩ := high
    obtain ⟨o,xo,oRoot⟩ : ∃ o : Face G, x ∈ o.val ∧ s o = s r := by
      apply Classical.byContradiction
      intro missing
      exact pure (fun g xg => (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _
        (fun eq => missing ⟨g,xg,eq⟩))
    have clash : s r ≠ !s r := by cases s r <;> decide
    have lo : l ≠ o := fun eq => clash (oRoot.symm.trans (eq ▸ lMark))
    have jo : j ≠ o := fun eq => clash (oRoot.symm.trans (eq ▸ jMark))
    have lj : l ≠ j := fun eq => by rw [eq] at lH; omega
    have range (f : Face G) (xf : x ∈ f.val) :
        height P r (corner f) = 6*k ∨ height P r (corner f) = 6*(k+1) := by
      have rad := height_of_radius P r xf
      have mf := height_mod P r (corner f)
      have mx := height_mod P r (center x)
      simp [phase,black] at rad mf mx
      unfold level at lev
      omega
    have jHeight := (range j xj).resolve_left (by omega)
    have oHeight : height P r (corner o) = 6*k := by
      rcases range o xo with low|high
      · exact low
      · exact (clash (oRoot.symm.trans (allHigh o (by omega)))).elim
    obtain ⟨e,xe,es⟩ := incident_dual_edge xl xo lo
    have ec : s (left G e) ≠ s (right G e) :=
      (incident_pair_crossing es).mpr (fun eq => clash (oRoot.symm.trans (eq.symm.trans lMark)))
    have eo := black_two_low_corners_selected P r part ac bc cc qa qb qc ra sq none pb tc first second
      (relay_first_layer_pos P r cut.bond) black lev xl xj xo lo lj jo lH jHeight oHeight xe es
    have ek := (selected_layer_at_black P r eo xe black).trans lev
    rcases (pair e).mp ⟨ec,eo,ek⟩ with rfl|rfl
    · obtain ⟨j2,y,yq,yh,yj,yWhite⟩ := cut.early_white_source_high_face_exterior_white P r part ac bc cc ra sq uv
        second white source atFloor early two ug uh bg bh gh g2 entry aOn eo ek ec xe black xj jH
      have h1 := (main_class_B_iff part).mpr pb
      have jh : j ≠ h := fun eq => (by decide : (2 : ZMod 3) ≠ 1) (j2.symm.trans (eq.symm ▸ h1))
      have yu := early_white_shallow_outer_rim_only_saddle P r sq uv first second early hHeight hr yh yWhite yj jh
        (by simpa [k,atFloor] using jH)
      exact (two.outside (yu ▸ yq)).elim
    · exact black_endpoint_eq_bandBlack P xe black
  have count := third_lost_white_count P r (s := s) (k := k) {bandBlack P d} highWhite (by
    intro x b l low high
    exact (defects x b l low high).imp id (fun eq => Finset.mem_singleton.mpr eq))
  have sub := ringUpperBlack_card_le P r s k
  have loss : (ringWhite P r s k).card ≤ (ringBlack P r s k).card := by
    rw [Finset.card_singleton] at count
    omega
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  have chargeS : 0 ≤ charge P S (!S r) := rollback_nonnegative_of_ring_balance P r
    (le_of_eq (cut.bond.balanced _).symm) pureAt (fun _ low => cut.bond.root_shore_below_first_layer P r low) loss
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r (s := s) (k := k) bounded
  have edgeWidth := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  have agree : R = highShore P r S k := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [R,highShore,highPart,decide_eq_true_eq]
    exact ⟨fun on => ⟨on.1,(kept x on.1).mpr on.2⟩,fun on => ⟨on.1,(kept x on.1).mp on.2⟩⟩
  rw [←agree] at edgeWidth
  change (boundaryLength (G := G) R : ℤ) ≤ -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at edgeWidth
  have width3 : boundaryLength (G := G) R ≤ 3 := by omega
  exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) tOpp width3 noThree

#print axioms GuardedRelayResidual.no_bounded_unequal_early_white_cut

end HeZhang.FacialMap.Sphere.Branch222
