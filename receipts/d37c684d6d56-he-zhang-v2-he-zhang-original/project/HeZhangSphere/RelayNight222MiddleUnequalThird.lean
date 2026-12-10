import HeZhangSphere.RelayNight222MiddleUnequal
import HeZhangSphere.RelayNight222MiddleFirst

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private ranked_root_corner_absent from HeZhangSphere.RelayNight222MiddleUnequal
open private high_join selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private white_opposite_wedge_unique third_neighbor_low_flanks from HeZhangSphere.RelayNight222MiddlePortRim
open private ordered_member_above bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem GuardedRelayResidual.unequal_first_third_port_lower_bound
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (atFloor : cut.bond.firstLayer = level P r u)
    (order : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) :
    ∀ x ∈ G.neighbors u, level P r x = level P r u → cut.bond.band ≤ cut.F x := by
  let k := level P r u
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  have positive : 0 < k := Third.has_positive_level P r third
  obtain ⟨aMove⟩ := source.movesA (k-1) (by omega)
  obtain ⟨dMove⟩ := source.movesC (k-1) (by omega)
  obtain ⟨fixed,_⟩ := cut.common_source_ears_at_band P r part ac bc cc ra sq different source positive
    (le_min (le_refl _) order.le) aMove dMove fromSource aOld aCross (aLayer.trans atFloor)
  obtain ⟨z,b,atZ,arm⟩ := source.traceC k order
  have qz : q ≠ z := by
    intro eq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r third
    exact noFan b (eq.symm ▸ arm.fan P r)
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) :=
    by simpa using cut.orderC
  have q0 := (third_base_color P r third c proper).trans root
  have off : q ∉ cut.vc := fun hit =>
    ranked_root_corner_absent P r (by decide) q0 (Third.corner_height_eq_layer P r third) orderC atZ qz
      (List.mem_reverse.mpr hit)
  intro x adj heightX
  have lower := cut.walkA.terminal_third_rim_minimum P r cut.binary cut.loads proper root
    (by decide) (by decide) cut.walkB cut.walkC cut.simpleA cut.orderA third (source.terminalA q third)
    (rfl : k = level P r u) aMove off (cut.unit q) x (Third.same_level_neighbor_on_corner P r third adj heightX)
  simpa only [fixed] using lower

/-- One layer above the earlier black third, every occupied edge at a
narrow exterior tip is incident to its entry white or its wedge black. -/
private theorem GuardedRelayResidual.unequal_first_third_outer_rim_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t d q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (third : Third P r d u) (order : level P r u < level P r v)
    (heightQ : height P r (corner q) = 6*(level P r u+1))
    {x b : Fin n} (wedge : HighWedge P r q b) (xq : x ∈ q.val) (adj : x ∈ G.neighbors u)
    (there : Via (fun y => 6*level P r u+2 < height P r y) (corner q) (corner p)) :
    cut.F b = cut.F x+1 := by
  let k := level P r u
  let H := 6*k+2
  let D (y : Site G) := H < height P r y
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have uHeight : height P r (center u) = H := by
    have mod := height_mod P r (center u)
    simp [phase,third.black] at mod
    dsimp [H,k]
    unfold level
    omega
  have vHigh : D (center v) := by
    dsimp [D,H,k]
    unfold level at order
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uHeight.trans_le vHigh.le) uHeight.le
  have noT (path : Via D (corner q) (corner t)) : False := pt (high_join (via_symm there) path)
  have noW (path : Via D (corner q) (center w)) : False := pw (high_join (via_symm there) path)
  have qHigh : D (corner q) := by dsimp [D,H,k]; omega
  have vToT : Via D (center v) (corner t) := by
    obtain ⟨_,_,out,_⟩ := second.arms
    have high := vHigh.trans out.2.1
    exact ⟨vHigh,(Relation.ReflTransGen.single ⟨out.1,vHigh,high⟩).trans
      (out.2.2.mono (fun _ _ step => ⟨step.1,vHigh.trans step.2.1,vHigh.trans step.2.2⟩))⟩
  have regular : arity P r q = 1 := by
    have qr : q ≠ r := by intro eq; rw [eq,root_height] at heightQ; omega
    have notPeak (g : Face G) (eq : q = g) (zero : arity P r g = 0) : False :=
      Nat.lt_asymm (zero_arity_centers P r qr (eq.symm ▸ zero) b wedge.onFace) wedge.high
    exact (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
      q qr (fun eq => notPeak p eq first.integer) (fun eq => notPeak t eq second.integer)
  have white : P.part x = true := by simp [P.cross _ _ adj,third.black]
  have dh : height P r (corner d) = 6*k := Third.corner_height_eq_layer P r third
  have flank := third_neighbor_low_flanks P r third dh heightQ adj
  have fromLocal {e : Edge G} (qs : q ∈ sides e) {y : Fin n} (on : atVertex y e)
      (uy : y ∈ G.neighbors u) : atVertex x e := by
    have yq := endpoints_on_face on qs
    have yw : P.part y = true := by simp [P.cross _ _ uy,third.black]
    have low := third_neighbor_low_flanks P r third dh heightQ uy
    exact (white_opposite_wedge_unique P r wedge xq yq white yw flank low).symm ▸ on
  have addedAt (e : Edge G) (new : ¬selected P r e) (qs : q ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex x e := by
    rcases on with fromA|fromB|fromC
    · rcases source.outerA e fromA with bounded | ⟨_,col|⟨y,uy,yOn⟩,_⟩ | strand
      · have := bounded q qs
        omega
      · simp [third.black] at col
      · exact fromLocal qs yOn uy
      · obtain ⟨a,b,z,y,step,_,rest,hit⟩ := strand
        exact StrandTraceEdge.addition_at_narrow_wedge P r regular wedge xq white flank
          ⟨a,b,z,y,step,Nat.zero_le _,rest,hit⟩ new qs
    · rcases (record e fromB).2 with ⟨_,localPort|outer|shared⟩ | ⟨_,latePort|outer|shared⟩ | bridge
      · cases localPort with
        | third _ _ on uy _ _ _ _ _ _ _ => exact fromLocal qs on uy
        | twoThirds _ _ _ _ _ _ col _ _ _ => simp [third.black] at col
        | selectedAtBase _ _ old _ => exact (new old).elim
      · exact outer.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · exact shared.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · apply False.elim
        apply noT
        cases latePort with
        | @third a b y _ _ atY vy _ _ yw yl _ _ _ =>
          have yh : D (center y) := by
            have rem := height_mod P r (center y)
            simp [phase,yw] at rem
            unfold level at yl
            dsimp [D,H,k]
            omega
          exact ⟨qHigh,vToT.2.head ⟨Spoke.across (G.symmetric _ _ vy),yh,vHigh⟩
            |>.head ⟨Spoke.out (endpoints_on_face atY qs),qHigh,yh⟩⟩
        | twoThirds _ _ atV _ _ _ _ _ _ _ =>
          exact ⟨qHigh,vToT.2.head ⟨Spoke.out (endpoints_on_face atV qs),qHigh,vHigh⟩⟩
        | selectedAtBase _ _ old _ => exact (new old).elim
      · exact outer.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · exact shared.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · have wq := endpoints_on_face (bridge.2 new) qs
        have wh := qHigh.trans (first.fractional.1 q wq)
        exact (noW ⟨qHigh,Relation.ReflTransGen.single ⟨Spoke.out wq,qHigh,wh⟩⟩).elim
    · have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) :=
        by simpa using cut.orderC
      have mem := cut.walkC.edges_on P r c 2 0 fromC qs
      have floor : H < 6*(k+1) := by dsimp [H]; omega
      exact (noT (ordered_member_above P r (by decide) (cut.walkC.reverse P r) ord
        floor (List.mem_reverse.mpr mem) heightQ.ge)).elim
  exact cut.first_narrow_port_rise P r heightQ regular wedge xq white addedAt

private theorem RelayNight222InnerStart.slot_strictly_above_floor
    {v w : Fin n} {slot : ℕ → Option (Edge G)} {front : Face G}
    (start : RelayNight222InnerStart P r v w slot front)
    {j : ℕ} {e : Edge G} (hit : slot j = some e) : level P r v < j := by
  cases start with
  | short none _ => simp [none] at hit
  | third height' _ _ plan _ _ =>
    have bound := plan.recorded_layer_ge_start P r hit
    omega
  | twoThirds height' _ _ plan =>
    have bound := plan.recorded_layer_ge_start P r hit
    omega

/-- After a black earlier third, an actual first-layer source crossing
blocks every successor withdrawal except the single early shared slot.
That slot cannot supply both required crossing orientations. -/
theorem GuardedRelayResidual.unequal_first_third_no_next_crossing
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (shared : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (third : Third P r q u) (atFloor : cut.bond.firstLayer = level P r u)
    (order : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    {e : Edge G} (eOld : selected P r e)
    (eCross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (eLayer : oldEdgeLayer P r e = cut.bond.firstLayer+1) : False := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let H := 6*level P r u+2
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : c t = 2 := main_class_C_iff part |>.mpr tc
  have root : c r = 0 := by simp [c,classColor,ra]
  have pNotRoot : c p ≠ c r := by rw [pColor,root]; decide
  have tNotRoot : c t ≠ c r := by rw [tColor,root]; decide
  have anchor := cut.unequal_first_third_port_lower_bound P r part ac bc cc ra sq different
    source third atFloor order fromSource aOld aCross aLayer
  obtain ⟨offC,lateRise⟩ := cut.unequal_first_late_source_rises P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source record atFloor order fromSource aOld aCross aLayer
  obtain ⟨_,_,_,_,_,startV⟩ := shared
  have oneSlot {d : Edge G} (old : selected P r d) (hit : s (left G d) ≠ s (right G d))
      (band : oldEdgeLayer P r d = k+1) : innerU (k+1) = some d := by
    have atBand {x : Fin n} (on : atVertex x d) : cut.F x = cut.bond.band :=
      on.elim (fun eq => eq ▸ (cut.bond.flat d hit).1) (fun eq => eq ▸ (cut.bond.flat d hit).2)
    have high : H < 6*oldEdgeLayer P r d := by dsimp [H]; omega
    have vLevel : oldEdgeLayer P r d ≤ level P r v := by omega
    have block {g : Face G} {b x : Fin n}
        (gh : height P r (corner g) = 6*(level P r u+1))
        (wedge : HighWedge P r g b) (bOn : atVertex b d) (xg : x ∈ g.val)
        (ux : x ∈ G.neighbors u)
        (there : Via (fun y => H < height P r y) (corner g) (corner p)) : False := by
      have xWhite : P.part x = true := by simp [P.cross _ _ ux,third.black]
      have radius := height_of_radius P r xg
      simp [phase,xWhite] at radius
      have gap := centroid_gap r ux third.black
      have rem := height_mod P r (center u)
      simp [phase,third.black] at rem
      have xu : level P r x = level P r u := by unfold level at gh ⊢; omega
      have grow := cut.unequal_first_third_outer_rim_rise P r part ac bc cc qa qb qc ra sq none different
        pb tc first second source record third order gh wedge xg ux there
      linarith [atBand bOn,anchor x ux xu]
    rcases (relay_crossing P cut.loads cut.bond.flat d hit).mp old with ab|bt|ca
    · obtain ⟨g,b,x,gh,wedge,bOn,xg,ux,gOn⟩ :=
        cut.walkA.first_outer_withdrawal_wedge_on P r proper (by decide) third.black pColor cut.orderA
          source.onceA source.outerA ab old (band.trans (congrArg (fun j => j+1) atFloor))
      have route := cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA ab old high gOn
      exact (block gh wedge bOn xg ux route).elim
    · rcases (record d bt).1 old with ap|tp|au|tv|atU|atV|bridge
      · obtain ⟨g,b,x,gh,wedge,bOn,xg,ux,gOn⟩ :=
          startP.first_third_wedge_on P r proper pNotRoot none third.black
            ((congrArg (fun j => j+1) atFloor.symm) ▸ (band ▸ ap.1.2 old))
        exact (block gh wedge bOn xg ux (ap.1.1.selected_reaches_destination P r old high gOn)).elim
      · have j := startT.slot_strictly_above_floor P r proper tNotRoot none (band ▸ tp.1.2 old)
        omega
      · exact band ▸ au.1.2 old
      · have j := startV.slot_strictly_above_floor P r (band ▸ tv.1.2 old)
        omega
      · have eq := selected_layer_at_black P r old atU.1 atU.2
        omega
      · obtain ⟨z,lateThird,_⟩ := mixed_centered_old_third P r second.port atV.1 old
        have eq := selected_layer_at_black P r old atV.1 atV.2
        have rise := lateRise z lateThird (eq.symm.trans band)
        linarith [atBand atV.1]
      · have wBand := (bridge_old_layer P r second.fractional old bridge.1).symm.trans band
        have close := fractional_arm_height P r second.fractionalArm
        have eq : level P r v = k+1 := by omega
        obtain ⟨z,lateThird,touch⟩ := second.fractionalArm.resolve_right
          (fun long => by have := upper_arm_floor P r long; omega)
        have adj := touch_adj (List.mem_toFinset.mp z.property) touch
        have white : P.part w = true := by simp [P.cross _ _ adj,lateThird.black]
        have short : ShortArm P r v w := ⟨z,lateThird,touch⟩
        have rise := lateRise z lateThird eq
        have values := cut.short_saddle_peak_value P r part ac bc cc ra second short
        obtain ⟨x,xOn,flip⟩ := cut.white_bridge_black_value P r part ac bc cc second.fractional white
          bt old (band.trans wBand.symm) bridge.2.1
        linarith [atBand xOn]
    · exact (offC d old band hit ca).elim
  obtain ⟨d,dt,dh,dOld,dLayer,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat
    (k+1) eCross eOld eLayer (!s (tail P e))
  have dCross : s (left G d) ≠ s (right G d) := by
    have dir : s (tail P d) ≠ s (head P d) := by
      change cut.bond.shore (tail P d) ≠ cut.bond.shore (head P d)
      rw [dt,dh]
      cases s (tail P e) <;> decide
    cases col : P.part (src G d) <;> simpa [tail,head,col,ne_comm] using dir
  have eq := Option.some.inj ((oneSlot eOld eCross eLayer).symm.trans (oneSlot dOld dCross dLayer))
  subst d
  change s (tail P e) = !s (tail P e) at dt
  cases col : s (tail P e) <;> simp [col] at dt

#print axioms GuardedRelayResidual.unequal_first_third_no_next_crossing

#print axioms GuardedRelayResidual.unequal_first_third_port_lower_bound
#print axioms GuardedRelayResidual.unequal_first_third_outer_rim_rise

end HeZhang.FacialMap.Sphere.Branch222
