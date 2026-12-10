import HeZhangSphere.RelayNight222MiddleUnequal
import HeZhangSphere.Branch222RelayLowerEars

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private old_source_rhombus from HeZhangSphere.Branch222RelayLowerEars
open private centered_cut_threshold equal_third_corner_unique from HeZhangSphere.Split222RelayBetweenCentered
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem RelayWalk.first_layer_source_ear_not_strict
    {A B C : List (List (Fin n))} {f : Fin n → ℚ} {ab bt ca ds : List (Edge G)}
    {floor : ℕ} (bond : RelayBond P r A B C f ab bt ca floor)
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} {j : ZMod 3} (j0 : (0 : ZMod 3) ≠ j)
    {p : Face G} {vs : List (Face G)} (walk : RelayWalk P r c 0 j r p vs ds)
    (order : vs.map (relayRank P r c j) = List.range' 1 (ds.length+1))
    (on : ∀ e ∈ ds, e ∈ ab ∨ e ∈ bt ∨ e ∈ ca)
    (once : OneRemovalPerLayer P r ds)
    (move : SourceRhombusOnWalk P r (bond.firstLayer-1) vs ds) :
    ¬Strict bond.shore (!bond.shore r) move.white := by
  have positive := relay_first_layer_pos P r bond
  obtain ⟨mem,old,band⟩ := source_rhombus_old_layer P r j0 walk order move
  have atLayer : oldEdgeLayer P r move.oldEdge = bond.firstLayer := by omega
  intro pure
  have same : bond.shore (left G move.oldEdge) = bond.shore (right G move.oldEdge) :=
    (pure _ (endpoints_on_face move.atOld (by simp [sides]))).trans
      (pure _ (endpoints_on_face move.atOld (by simp [sides]))).symm
  have noCross (e : Edge G) (memE : e ∈ ds) (oldE : selected P r e)
      (eq : oldEdgeLayer P r e = bond.firstLayer) :
      bond.shore (left G e) = bond.shore (right G e) := by
    rw [once e memE oldE _ mem old (eq.trans atLayer.symm)]
    exact same
  have root := relay_center_pair_source_prefix P r bond loads j0 walk order on noCross
    (show 2*(bond.firstLayer-1)+2 ≤ 2*bond.firstLayer by omega) move.finishSlot
  have side := pure move.finish move.arrival.wedge.1
  exact (by decide : ∀ b : Bool, b ≠ !b) _ (root.symm.trans side)

/-- Each actual source entry at the first layer is still a fan or is
the terminal corner of a black third. -/
private theorem first_floor_source_corner
    {base u w : Fin n} {p seed : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (exit : MixedExit P r u p w) {k : ℕ} (floor : k ≤ level P r u)
    (trace : ∀ j < level P r u, ∃ q b, vs[2*j]? = some q ∧ Arm P r base j q b)
    (terminal : ∀ q, Third P r q u → vs[2*level P r u]? = some q)
    (port : RelayNight222SourcePortOnWalk P r base u seed vs es) :
    ∃ q, vs[2*k]? = some q ∧ (Third P r q u ∨ ∃ b, Arm P r base k q b) := by
  rcases floor.lt_or_eq with below|same
  · obtain ⟨q,b,slot,arm⟩ := trace k below
    exact ⟨q,slot,.inr ⟨b,arm⟩⟩
  · cases geometry : P.part u
    · cases exit.port with
      | @third u w p g L i j m ij im jm th _ _ _ _ =>
        exact ⟨L.face i,by simpa only [same] using terminal _ th,.inl th⟩
      | twoThirds two _ _ _ _ _ _ =>
        have white := P.cross _ _ two.across
        simp [two.fan.1,geometry] at white
    · obtain ⟨q,_,_,_,_,_,slot,white⟩ := port
      obtain ⟨b,_,arm,_,_⟩ := white geometry
      exact ⟨q,by simpa only [same] using slot,.inr ⟨b,by simpa only [same] using arm⟩⟩

/-- The actual source ears exhaust the strict vertices that could lie
below the first saddle ring. Each is impure whether its old edge
crosses or its source prefix stays on the root shore. -/
theorem GuardedRelayResidual.first_saddle_no_strict_low
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v)) :
    ∀ x, Strict cut.bond.shore (!cut.bond.shore r) x → cut.bond.firstLayer ≤ level P r x := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  have positive : 0 < k := relay_first_layer_pos P r cut.bond
  have ku : k ≤ level P r u := atFloor.trans_le (min_le_left _ _)
  have kv : k ≤ level P r v := atFloor.trans_le (min_le_right _ _)
  obtain ⟨a⟩ := source.movesA (k-1) (by omega)
  obtain ⟨d⟩ := source.movesC (k-1) (by omega)
  obtain ⟨_,_,_,_,entryA,entryC,_⟩ := source.ports
  obtain ⟨q,qAt,qCase⟩ := first_floor_source_corner P r first ku source.traceA source.terminalA entryA
  obtain ⟨z,zAt,zCase⟩ := first_floor_source_corner P r second kv source.traceC source.terminalC entryC
  have differentCorner : q ≠ z := by
    intro eq
    subst z
    rcases qCase with qThird|⟨b,aArm⟩ <;> rcases zCase with zThird|⟨b',dArm⟩
    · exact different (equal_third_corner_unique P r qThird zThird)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r qThird
      exact noFan b' (dArm.fan P r)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r zThird
      exact noFan b (aArm.fan P r)
    · exact distinct_stopped_source_corners P r different source.stopA source.stopC positive aArm dArm rfl
  have aEq : a.finish = q := Option.some.inj (a.finishSlot.symm.trans
    (by simpa only [show 2*(k-1)+2 = 2*k by omega] using qAt))
  have dEq : d.finish = z := Option.some.inj (d.finishSlot.symm.trans
    (by simpa only [show 2*(k-1)+2 = 2*k by omega] using zAt))
  have ordC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have onceC : OneRemovalPerLayer P r cut.ca.reverse := by simpa [OneRemovalPerLayer] using source.onceC
  have aOff := cut.walkA.first_layer_source_ear_not_strict P r cut.bond cut.loads (by decide)
    cut.orderA (fun _ on => .inl on) source.onceA a
  have dOff := (cut.walkC.reverse P r).first_layer_source_ear_not_strict P r cut.bond cut.loads (by decide)
    ordC (fun _ on => .inr (.inr (List.mem_reverse.mp on))) onceC d
  obtain ⟨_,oldA,_,aLevel,aFaces⟩ := old_source_rhombus P r (by decide) cut.walkA cut.orderA a
  obtain ⟨_,oldC,_,dLevel,dFaces⟩ := old_source_rhombus P r (by decide) (cut.walkC.reverse P r) ordC d
  have distinct : a.white ≠ d.white := by
    let c := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    have aColor : c a.finish = c r := wedge_color P r c proper a.arrival.wedge
    have dColor : c d.finish = c r := wedge_color P r c proper d.arrival.wedge
    intro eq
    have finishEq := around_distinct G c proper a.arrival.wedge.1 (eq.symm ▸ d.arrival.wedge.1)
      (aColor.trans dColor.symm)
    exact differentCorner (aEq.symm.trans (finishEq.trans dEq))
  let U (g : Face G) := decide (6*(k-1) < height P r (corner g))
  let W := lowWhites P r U (k-1)
  have uRoot : U r = false := by simp [U,root_height]
  have card : W.card ≤ 2 := lowWhites_card P r sq (centered_cut_threshold P r)
  have ear (x : Fin n) (white : P.part x = true) (lev : level P r x = k-1)
      (faces : ∀ g : Face G, x ∈ g.val → height P r (corner g) = 6*k) : x ∈ W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,lev,?_⟩
    intro g xg
    simp [U,uRoot,faces g xg,show 6*(k-1) < 6*k by omega]
  have all : W = {a.white,d.white} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact ear _ a.arrival.wedge.2.1 aLevel (fun g on => (aFaces g on).trans (by omega))
      · obtain rfl := Finset.mem_singleton.mp h
        exact ear _ d.arrival.wedge.2.1 dLevel (fun g on => (dFaces g on).trans (by omega))
    · rw [Finset.card_pair distinct]
      exact card
  intro x pure
  apply Nat.le_of_not_gt
  intro below
  have every (g : Face G) (xg : x ∈ g.val) : 6*k ≤ height P r (corner g) :=
    Nat.le_of_not_gt (fun lo => (by decide : ∀ b : Bool, b ≠ !b) _
      ((cut.bond.root_shore_below_first_layer P r lo).symm.trans (pure g xg)))
  have white : P.part x = true := by
    cases xb : P.part x
    · obtain ⟨g,xg,lo⟩ := black_has_low_corner P r xb
      have gh := every g xg
      have mod := height_mod P r (center x)
      simp [phase,xb] at mod
      unfold level at below
      omega
    · rfl
  have corners (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*k := by
    have rad := height_of_radius P r xg
    have ge := every g xg
    have mod := height_mod P r (corner g)
    simp [phase,white] at rad mod
    unfold level at below
    omega
  obtain ⟨L⟩ := link_exists (G := G) x
  have lev : level P r x = k-1 := by
    have rad := height_of_radius P r (L.incident 0)
    rw [corners _ (L.incident 0)] at rad
    simp [phase,white] at rad
    unfold level at below ⊢
    omega
  have xOn := ear x white lev corners
  rw [all] at xOn
  rcases Finset.mem_insert.mp xOn with rfl|h
  · exact aOff pure
  · obtain rfl := Finset.mem_singleton.mp h
    exact dOff pure

private theorem first_saddle_root_black_origins (sq : r.val.length = 4)
    {baseA baseC u v : Fin n} (different : u ≠ v)
    (stopA : StopsAt P r baseA (center u)) (stopC : StopsAt P r baseC (center v)) :
    ∀ b ∈ r.val, P.part b = false → b = baseA ∨ b = baseC := by
  classical
  let roots := (r.val.filter (fun x => !P.part x)).toFinset
  have nRoots : roots.card = 2 := by
    have nd := ((G.facial _ (List.mem_toFinset.mp r.property)).1).filter (fun x => !P.part x)
    have lengthEq := List.toFinset_card_of_nodup nd
    have white := face_whites P r
    have total := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at total
    change roots.card = (r.val.filter (fun x => !P.part x)).length at lengthEq
    omega
  have distinct : baseA ≠ baseC := by
    intro eq
    subst baseC
    exact different (Site.center.inj (single_stop P r stopA stopC))
  have rootsEq : roots = {baseA,baseC} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro b inPair
      rcases Finset.mem_insert.mp inPair with rfl|h
      · obtain ⟨_,_,_,arm,_⟩ := stopA
        have fan := Arm.base_fan P r arm
        simpa [roots,fan.1] using fan.2.1
      · obtain rfl := Finset.mem_singleton.mp h
        obtain ⟨_,_,_,arm,_⟩ := stopC
        have fan := Arm.base_fan P r arm
        simpa [roots,fan.1] using fan.2.1
    · rw [Finset.card_pair distinct,nRoots]
  intro b on black
  have member : b ∈ roots := by simp [roots,on,black]
  rw [rootsEq] at member
  simpa using member

/-- The first ring of a strictly earlier black third has exactly one
possible fan, and the next actual move of the later source raises
that fan's black potential above the bond value. -/
theorem GuardedRelayResidual.unequal_first_third_fan_safe
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (third : Third P r q u) (atFloor : cut.bond.firstLayer = level P r u)
    (order : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) :
    ∀ {f : Face G} {x : Fin n}, Fan P r f x → level P r x = cut.bond.firstLayer →
      ∀ e : Edge G, atVertex x e → cut.bond.shore (left G e) = cut.bond.shore (right G e) := by
  let k := cut.bond.firstLayer
  have classify := first_saddle_root_black_origins P r sq different source.stopA source.stopC
  obtain ⟨base,z,baseOn,baseBlack,_,j,g,b,rootArm,arrival,_⟩ := third_terminal P r third
  have stop : StopsAt P r base (center u) := ⟨j,g,b,rootArm,.third arrival third⟩
  have baseEq : base = source.baseA := (classify base baseOn baseBlack).resolve_right
    (fun eq => different (Site.center.inj (single_stop P r (eq ▸ stop) source.stopC)))
  have above : j < k := by
    have gh := arm_height P r rootArm
    have qh : height P r (corner q) = 6*k :=
      (Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) atFloor.symm)
    have rise : height P r (corner q) = height P r (corner g)+6 := arrival.unitRise
    omega
  obtain ⟨_,q',b',lateArm,lateValue⟩ := cut.unequal_first_late_source_rises_with_fan P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source record atFloor order fromSource aOld aCross aLayer
  intro f x fan xLevel e on
  obtain ⟨root,j',arm,heightF⟩ := every_fan_on_arm P r fan
  have armLevel : j' = k := by
    have rad := height_of_radius P r fan.2.1
    have high := fan_black_high P r fan _ fan.2.1 fan.1
    have rem := height_mod P r (center x)
    simp [phase,fan.1] at rad rem
    unfold level at xLevel
    omega
  have arm' : Arm P r root k f x := armLevel ▸ arm
  have rootFan := Arm.base_fan P r arm'
  rcases classify root rootFan.2.1 rootFan.1 with early|late
  · have same := early.trans baseEq.symm
    have ub := stopped_arm_max_index P r rootArm (.third arrival third) (same ▸ arm')
    exact (Nat.not_le_of_gt above ub).elim
  · obtain ⟨_,eq⟩ := Arm.deterministic P r (late ▸ arm') lateArm
    apply Classical.byContradiction
    intro crossed
    have value := on.elim (fun h => h ▸ (cut.bond.flat e crossed).1)
      (fun h => h ▸ (cut.bond.flat e crossed).2)
    have xAbove : cut.bond.band < cut.F x := eq.symm ▸ lateValue
    linarith

#print axioms GuardedRelayResidual.first_saddle_no_strict_low
#print axioms GuardedRelayResidual.unequal_first_third_fan_safe

end HeZhang.FacialMap.Sphere.Branch222
