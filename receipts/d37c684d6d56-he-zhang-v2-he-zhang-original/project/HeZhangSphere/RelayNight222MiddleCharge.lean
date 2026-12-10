import HeZhangSphere.RelayNight222MiddleBetween

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity
open private old_ear_is_exposed from HeZhangSphere.Branch330FractionalBondsRays
open private source_rhombus_ear no_lower_white_peak from HeZhangSphere.Split222RelayBelowInterior
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private relay_night_upper_join from HeZhangSphere.RelayNight222UpperComponent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Only one source ray can still supply full old ears after the
other ray has stopped. -/
theorem relay_night_middle_full_ears_le_one (sq : r.val.length = 4)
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

/-- A two-withdrawal ring with a nonroot flat black vertex cannot gain
white charge when its first ring is restored. The assertion also
applies to a single old upper component. -/
theorem relay_night_middle_rollback_charge
    {s : Face G → Bool} {k : ℕ} (balanced : charge P s (!s r) = 0)
    (pureAt : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (below : ∀ g : Face G, height P r (corner g) < 6*k → s g = s r)
    (coherent : ∀ x, level P r x = k → ∀ g, x ∈ g.val → height P r (corner g) = 6*k →
      s g = !s r → ∀ h, x ∈ h.val → 6*k < height P r (corner h) → s h = !s r)
    (noWhitePeak : ∀ x, P.part x = true → level P r x = k →
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))
    {a d : Edge G} (pair : ∀ e : Edge G,
      (s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k) ↔ e = a ∨ e = d)
    (witness : ∃ x, x ∈ flatBlackTriangles P r k ∧ ∃ g : Face G, x ∈ g.val ∧ s g = !s r) :
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    0 ≤ charge P S (!S r) := by
  classical
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let U (g : Face G) := if 6*k < height P r (corner g) then !s r else s g
  have sr : S r = s r := by simp [S,root_height]
  have ur : U r = s r := by simp [U,root_height]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have allUpper (g : Face G) (hg : 6*k < height P r (corner g)) : U g = !U r := by
    simp [U,hg,ur]
  have samePair (e : Edge G) :
      (U (left G e) ≠ U (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k) ↔ e = a ∨ e = d := by
    have eq (old : selected P r e) (band : oldEdgeLayer P r e = k) {g : Face G} (on : g ∈ sides e) :
        U g = s g := by
      have hg := selected_at_height P r old on
      change height P r (corner g) = 6*oldEdgeLayer P r e at hg
      rw [band] at hg
      simp [U,hg]
    have sideEq (old : selected P r e) (band : oldEdgeLayer P r e = k) :
        (U (left G e) ≠ U (right G e)) ↔ (s (left G e) ≠ s (right G e)) := by
      rw [eq old band (show left G e ∈ sides e by simp [sides]),
        eq old band (show right G e ∈ sides e by simp [sides])]
    constructor
    · rintro ⟨cross,old,band⟩
      exact (pair e).mp ⟨(sideEq old band).mp cross,old,band⟩
    · intro hit
      obtain ⟨cross,old,band⟩ := (pair e).mpr hit
      exact ⟨(sideEq old band).mpr cross,old,band⟩
  have flat : ∃ x, x ∈ flatBlackTriangles P r k ∧ ∃ g : Face G, x ∈ g.val ∧ U g = !U r := by
    obtain ⟨x,xFlat,g,xg,gSide⟩ := witness
    have gh := ((mem_flatBlackTriangles P r).mp xFlat).2 g xg
    exact ⟨x,xFlat,g,xg,by simp [U,ur,gh,gSide]⟩
  let ring (x : Fin n) := ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let lost (x : Fin n) := Strict s (!s r) x ∧ ring x
  let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
  have lostEq {x : Fin n} (levelX : level P r x = k) :
      (Strict U (!U r) x ∧ ring x) ↔ lost x := by
    rw [ur]
    constructor
    · rintro ⟨pure,g,xg,gh⟩
      have gSide : s g = !s r := by simpa [U,gh] using pure g xg
      refine ⟨fun h xh => ?_,g,xg,gh⟩
      by_cases high : 6*k < height P r (corner h)
      · exact coherent x levelX g xg gh gSide h xh high
      · simpa [U,high] using pure h xh
    · rintro ⟨pure,onRing⟩
      exact ⟨fun h xh => by by_cases hi : 6*k < height P r (corner h) <;> simp [U,hi,pure h xh],onRing⟩
  have count := (lower_relay_lost_white_excess P r allUpper noWhitePeak samePair).2 flat
  have wb : W.card ≤ B.card := by
    have eq (b : Bool) :
        (Finset.univ.filter (fun x : Fin n => P.part x = b ∧ level P r x = k ∧
          Strict U (!U r) x ∧ ring x)) =
        Finset.univ.filter (fun x => P.part x = b ∧ level P r x = k ∧ lost x) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases atK : level P r x = k
      · simp only [atK,true_and]
        rw [lostEq atK]
      · simp [atK]
    rw [eq true,eq false] at count
    exact count
  have strictS (x : Fin n) : Strict S (!S r) x ↔ Strict s (!s r) x ∧ ¬ring x := by
    rw [sr]
    constructor
    · intro mark
      have high (g : Face G) (xg : x ∈ g.val) : 6*k < height P r (corner g) := by
        by_contra h
        exact clash (by simpa [S,h] using mark g xg)
      refine ⟨fun g xg => by simpa [S,high g xg] using mark g xg,?_⟩
      rintro ⟨g,xg,gh⟩
      have := high g xg
      omega
    · rintro ⟨mark,notRing⟩ g xg
      have high : 6*k < height P r (corner g) := by
        by_contra! le
        rcases le.eq_or_lt with eq | lt
        · exact notRing ⟨g,xg,eq⟩
        · exact clash ((below g lt).symm.trans (mark g xg))
      simp [S,high,mark g xg]
  have lostAt {x : Fin n} (hx : lost x) : level P r x = k := by
    have lo := pureAt x hx.1
    obtain ⟨g,xg,gh⟩ := hx.2
    have rad := height_of_radius P r xg
    unfold level
    unfold level at lo
    cases col : P.part x <;> simp [phase,col,gh] at rad <;> omega
  have split (x : Fin n) :
      (if Strict s (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) =
      (if Strict S (!S r) x then if P.part x then (1 : ℤ) else -1 else 0) +
      (if x ∈ W then (1 : ℤ) else 0) - (if x ∈ B then (1 : ℤ) else 0) := by
    by_cases pure : Strict s (!s r) x <;> by_cases on : ring x <;> cases col : P.part x
    all_goals simp [strictS,W,B,lost,pure,on,col]
    all_goals simp [lostAt ⟨pure,on⟩]
  change 0 ≤ charge P S (!S r)
  have wbZ : (W.card : ℤ) ≤ (B.card : ℤ) := by exact_mod_cast wb
  unfold charge at balanced ⊢
  simp_rw [split,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at balanced
  omega

/-- A matched cut in the late saddle's component is impossible when
its first layer is strictly between the saddle floors and the
successor is either below the late floor or on that floor with a long shared arm. The two original
components must already be separated. -/
theorem GuardedRelayResidual.no_ordinary_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : RelayNight222LateCoverage P r v w t outerT (cut.bond.firstLayer+1))
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) z) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  let D (x : Site G) := H < height P r x
  let E (x : Site G) := K < height P r x
  have pos : 0 < k := by omega
  have lateBound : k+1 ≤ level P r v := late.le_floor P r
  have clash : s r ≠ !s r := by cases s r <;> decide
  obtain ⟨d,dOn,f,fOn,pair,tSide,bounded⟩ := cut.ordinary_mother_cut_profile P r part ac bc cc
    qa qb qc ra sq none different pb tc first second source record early late past near mother
  obtain ⟨dCross,dOld,dBand⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨fCross,fOld,fBand⟩ := (pair f).mpr (.inr rfl)
  have stop := relay_night_mixed_ended_ray P r first
  have earsK : (fullEars P r k).card ≤ 1 := by
    have count := relay_night_middle_full_ears_le_one P r sq stop (show level P r u ≤ k-1 by omega)
    rwa [show k-1+1 = k by omega] at count
  have earsNext := relay_night_middle_full_ears_le_one P r sq stop (show level P r u ≤ k by omega)
  obtain ⟨move⟩ := source.movesC (k-1) (by omega)
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  obtain ⟨mOn,mOld,mBand⟩ := source_rhombus_old_layer P r (by decide)
    (cut.walkC.reverse P r) orderC move
  have moveD := source.onceC _ (List.mem_reverse.mp mOn) mOld d dOn dOld
    (show oldEdgeLayer P r move.oldEdge = oldEdgeLayer P r d by omega)
  obtain ⟨_,g,_,atG,dside,_⟩ := (cut.walkC.reverse P r).edge_slot P r move.oldSlot
  have finishG := Option.some.inj (atG.symm.trans move.finishSlot)
  have finishOn : move.finish ∈ sides move.oldEdge := by simp [dside,finishG]
  have finish := selected_at_height P r mOld finishOn
  change height P r (corner move.finish) = 6*oldEdgeLayer P r move.oldEdge at finish
  rw [mBand] at finish
  have moveEar := source_rhombus_ear P r move finish
  rw [show k-1+1 = k by omega] at moveEar
  have below (g : Face G) (hg : height P r (corner g) < 6*k) : s g = s r :=
    cut.bond.root_shore_below_first_layer P r hg
  have pureAt (x : Fin n) (pure : Strict s (!s r) x) : k ≤ level P r x := by
    by_contra! low
    have ge := (cut.bond.first_layer_matched_root_side P r).2.1 x pure
    have eq : level P r x = k-1 := by dsimp [k] at *; omega
    have white := (cut.bond.first_layer_strict_vertex_fan P r eq pure).1
    have rad := height_mod P r (center x)
    simp [phase,white] at rad
    have ear : x ∈ fullEars P r k := by
      refine (mem_fullEars P r).mpr ⟨white,by unfold level at eq; omega,?_⟩
      intro g xg
      have hi : 6*k ≤ height P r (corner g) :=
        Nat.le_of_not_gt (fun h => clash ((below g h).symm.trans (pure g xg)))
      have hg := height_of_radius P r xg
      simp [phase,white] at hg
      unfold level at eq
      omega
    have same := Finset.card_le_one.mp earsK x ear move.white moveEar
    have on : atVertex x d := same.symm ▸ moveD ▸ move.atOld
    exact dCross ((pure _ (endpoints_on_face on (by simp [sides]))).trans
      (pure _ (endpoints_on_face on (by simp [sides]))).symm)
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have levels : level P r u < level P r v := by omega
    unfold level at levels
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered past
  obtain ⟨z,zType,inMother⟩ := mother
  have avoid {g : Face G} (side : s g = !s r) : ¬Via D (corner g) (corner p) := by
    intro toP
    have route := relay_night_upper_join P r (via_symm toP) (inMother g side)
    rcases zType with rfl | rfl
    · exact pt route
    · exact pw route
  obtain ⟨q,qSide,qOpp⟩ := edge_has_nonroot_face r fCross
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have shared := ((record f fOn).earlier_shared_slot P r second unique early (.inl (show k < level P r v by omega))
    (show H < 6*k by omega) fOld fBand qSide (avoid qOpp) (fun eq => by omega)).2
  have flat : ∃ x, x ∈ flatBlackTriangles P r k ∧ ∃ g : Face G, x ∈ g.val ∧ s g = !s r := by
    obtain ⟨a,b,x,y,inward,_,_,applied⟩ := shared
    obtain ⟨_,atX,aSide⟩ := applied.2.resolve_right (fun h => h.1 fOld)
    have ha := selected_at_height P r fOld aSide
    change height P r (corner a) = 6*oldEdgeLayer P r f at ha
    rw [fBand] at ha
    exact ⟨x,(mem_flatBlackTriangles P r).mpr ⟨inward.start.black,fun g xg =>
      (wedge_corners P r inward.start xg).trans ha⟩,q,endpoints_on_face atX qSide,qOpp⟩
  have pastK : height P r (center u) ≤ K := by dsimp [K] at *; omega
  obtain ⟨cover,_,_,lateCommon⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered pastK
  have tW : Via E (corner t) (center w) :=
    lateCommon.mpr (show K < height P r (center v) by dsimp [K]; unfold level at lateBound; omega)
  have upper (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k :=
    ⟨(bounded e cross).1.2,(bounded e cross).2.2⟩
  let mask (x : Fin n) := if level P r x ≤ k then 0 else 1
  have maskCut : BoundaryAt s mask 0 := by
    intro e cross
    exact ⟨if_pos (upper e cross).1,if_pos (upper e cross).2⟩
  have highStrict (v : Fin n) (vh : k < level P r v) {g : Face G} (vg : v ∈ g.val) : Strict s (s g) v :=
    strict_off_level maskCut (show mask v ≠ 0 by simp [mask,not_le_of_gt vh]) vg
  have highConst {g : Face G} (route : Via E (corner g) (corner t)) : s g = s t := by
    refine spoke_shore_constant (D := E) (fun x xh q xq => highStrict x ?_ xq) route
    have rad := height_mod P r (center x)
    change K < height P r (center x) at xh
    dsimp [K] at xh
    unfold level
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  have coherent (x : Fin n) (lev : level P r x = k)
      (g : Face G) (xg : x ∈ g.val) (gh : height P r (corner g) = 6*k)
      (opp : s g = !s r) (h : Face G) (xh : x ∈ h.val) (high : 6*k < height P r (corner h)) :
      s h = !s r := by
    have mod := height_mod P r (corner h)
    simp [phase] at mod
    have hh : E (corner h) := by change K < height P r (corner h); dsimp [K]; omega
    have xHigh : D (center x) := by
      have rem := height_mod P r (center x)
      change H < height P r (center x)
      unfold level at lev
      cases col : P.part x <;> simp [phase,col] at rem <;> omega
    have gh' : D (corner g) := by change H < height P r (corner g); omega
    have hh' : D (corner h) := by change H < height P r (corner h); omega
    have ghPath : Via D (corner g) (corner h) :=
      ⟨gh',(Relation.ReflTransGen.single ⟨Spoke.out xg,gh',xHigh⟩).tail
        ⟨Spoke.back xh,xHigh,hh'⟩⟩
    have route : Via E (corner h) (corner t) := by
      rcases cover _ hh with toP | toT | toW
      · have weakened : Via D (corner h) (corner p) := by
          refine ⟨hh',toP.2.mono (fun _ _ ⟨edge,lo,hi⟩ => ⟨edge,?_,?_⟩)⟩
          · dsimp [D,E,K] at *; omega
          · dsimp [D,E,K] at *; omega
        exact (avoid opp (relay_night_upper_join P r ghPath weakened)).elim
      · exact toT
      · exact relay_night_upper_join P r toW (via_symm tW)
    exact (highConst route).trans tSide
  have noWhite := no_lower_white_peak P r part ac bc cc qa qb qc ra sq none second (show k < level P r v by omega)
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let R := highShore P r S k
  have sRoot : S r = s r := by simp [S,root_height]
  have chargeBound : 0 ≤ charge P S (!S r) :=
    relay_night_middle_rollback_charge P r (cut.bond.balanced _) pureAt below coherent noWhite pair flat
  obtain ⟨old,kept⟩ := lower_bond_upper_rollback P r upper
  have width := original_cut_boundary_le_ear_history P r old (h := k+1) (by omega) le_rfl
  have widthBound : boundaryLength (G := G) R ≤ 3 := by
    change (boundaryLength (G := G) R : ℤ) ≤ -3 * charge P S (!S r) +
      3 * ((fullEars P r (k+1)).card : ℤ) at width
    omega
  have tHeight : 6*(k+2) ≤ height P r (corner t) := by
    obtain ⟨g,gh,strand⟩ := second.integerArm
    have route := strand_above P r strand (show 6*(k+2)-1 < height P r (corner g) by omega)
    have upper := (via_symm route).1
    change 6*(k+2)-1 < height P r (corner t) at upper
    omega
  have insideT (v : Fin n) (vt : v ∈ t.val) : R v = true := by
    have rad := height_of_radius P r vt
    have high : k < level P r v := by
      unfold level
      cases color : P.part v <;> simp [phase,color] at rad <;> omega
    have on : s t = !s r := tSide
    have strict := on ▸ highStrict v high vt
    exact decide_eq_true ⟨high,(kept v high).mpr strict⟩
  have outsideRoot (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    apply decide_eq_false
    intro hit
    exact clash (sRoot.symm.trans ((hit.2 r vr).trans (congrArg Bool.not sRoot)))
  obtain ⟨a,atA⟩ := List.exists_mem_of_length_pos (show 0 < t.val.length by
    have len := (G.facial _ (List.mem_toFinset.mp t.property)).2
    omega)
  obtain ⟨b,c,bc,tb,tc'⟩ := two_neighbors (List.mem_toFinset.mp t.property) atA
  obtain ⟨x,atX⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨y,z,yz,ty,tz⟩ := two_neighbors (List.mem_toFinset.mp r.property) atX
  have yy := outsideRoot y (touch_ends ty).2
  have zz := outsideRoot z (touch_ends tz).2
  have byes := insideT b (touch_ends tb).2
  have cyes := insideT c (touch_ends tc').2
  have lower := at_least_three_crossings (G := G) R ⟨b,byes⟩ ⟨y,yy⟩
  exact noThree ⟨R,by omega,⟨b,c,byes,cyes,bc⟩,⟨y,z,by simp [yy],by simp [zz],yz⟩⟩

#print axioms GuardedRelayResidual.no_ordinary_mother_cut
#print axioms relay_night_middle_full_ears_le_one
#print axioms relay_night_middle_rollback_charge

end HeZhang.FacialMap.Sphere.Branch222
