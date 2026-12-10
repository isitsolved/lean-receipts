import HeZhangSphere.RelayNight222MiddleFloorWhiteBounded
import HeZhangSphere.SeparatingTriangle

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private dart_rim_data color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private first_saddle_root_black_origins first_floor_source_corner from HeZhangSphere.RelayNight222MiddleFloor
open private load_edge_at_black_white from HeZhangSphere.Takeover222CompleteBlackTerminal
open private remaining_color from HeZhangSphere.Branch222FractionalCutAbove
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_source_exact_finish_contacts
    {u v w base base' : Fin n} {p seed : Face G} {vs es}
    (sq : r.val.length = 4) (different : u ≠ v)
    (stop : StopsAt P r base (center u)) (peerStop : StopsAt P r base' (center v))
    (m : MixedPortSeed P r u p w seed)
    (entry : RelayNight222SourcePortOnWalk P r base u seed vs es)
    (white : P.part u = true) :
    ∃ q g : Face G, ∃ b : Fin n, vs[2*level P r u]? = some q ∧
      height P r (corner q) = 6*level P r u ∧ Fan P r q b ∧ b ∈ seed.val ∧ b ∈ g.val ∧
      u ∈ seed.val ∧ u ∈ g.val ∧ height P r (corner g) = 6*(level P r u+1) ∧
      Strand P r seed (corner p) ∧ Strand P r g (center w) ∧ seed ≠ g := by
  obtain ⟨q,_,_,_,_,_,qSlot,whiteData⟩ := entry
  obtain ⟨a,_,sourceArm,_,_⟩ := whiteData white
  cases m with
  | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
  | @twoThirds b u w f h seed g p two se bf us bg ug outer inner =>
    obtain ⟨root,j,fArm,fHeight,uHeight⟩ := two_thirds_trace P r two
    have actual : StopsAt P r root (center u) := ⟨j,f,b,fArm,.twoThirds two⟩
    have rootFan := Arm.base_fan P r fArm
    have baseEq : root = base :=
      (first_saddle_root_black_origins P r sq different stop peerStop root rootFan.2.1 rootFan.1).resolve_right
        (fun eq => different (Site.center.inj (single_stop P r (eq ▸ actual) peerStop)))
    have jEq : j = level P r u := by unfold level; omega
    have fArm' : Arm P r base (level P r u) f b := baseEq ▸ jEq ▸ fArm
    obtain ⟨qEq,_⟩ := Arm.deterministic P r sourceArm fArm'
    have hF : height P r (corner f) = 6*level P r u := fHeight.trans (congrArg (fun j => 6*j) jEq)
    have gHeight : height P r (corner g) = 6*(level P r u+1) := by
      have ne : g ≠ f := fun eq => two.outside (eq ▸ ug)
      have above := two.fan.2.2 g bg ne
      have rad := height_of_radius P r ug
      simp [phase,white] at rad
      unfold level
      omega
    exact ⟨f,g,b,qEq ▸ qSlot,hF,two.fan,bf,bg,us,ug,gHeight,outer,inner,se⟩

private theorem white_first_source_other_live_black
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {vs es} (mv : SourceRhombusOnWalk P r (cut.bond.firstLayer-1) vs es)
    (whiteValue : cut.F mv.white = cut.bond.band)
    (finishHeight : height P r (corner mv.finish) = 6*cut.bond.firstLayer)
    (finishSide : cut.bond.shore mv.finish = !cut.bond.shore r)
    (untouched : ∀ e : Edge G, mv.finish ∈ sides e → atVertex mv.white e →
      selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer →
      e ≠ mv.oldEdge → e ∉ cut.ab ∧ e ∉ cut.bt ∧ e ∉ cut.ca) :
    ∃ x, P.part x = false ∧ level P r x = cut.bond.firstLayer ∧
      Strict cut.bond.shore (!cut.bond.shore r) x ∧ x ∈ mv.finish.val ∧
      ∃ f : Face G, ∃ e : Edge G, f ≠ mv.finish ∧ x ∈ f.val ∧
        height P r (corner f) = 6*cut.bond.firstLayer ∧ atVertex mv.white e ∧
        sides e = {mv.finish,f} ∧ e ≠ mv.oldEdge := by
  let k := cut.bond.firstLayer
  have positive : 0 < k := relay_first_layer_pos P r cut.bond
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp mv.finish.property) mv.arrival.wedge.1
  have get (x : Fin n) (touch : Touch mv.finish.val mv.white x) :
      ∃ e : Edge G, mv.finish ∈ sides e ∧ atVertex mv.white e ∧ atVertex x e ∧ P.part x = false ∧
        selected P r e ∧ oldEdgeLayer P r e = k := by
    let e := undirected (dartOf G (touch_adj (List.mem_toFinset.mp mv.finish.property) touch))
    obtain ⟨on,ends⟩ := dart_rim_data touch
    have wh := mv.arrival.wedge.2.1
    have adj := touch_adj (List.mem_toFinset.mp mv.finish.property) touch
    have black : P.part x = false := by simp [P.cross _ _ adj,wh]
    have wx := mv.arrival.wedge.2.2.1
    have xh := mv.arrival.wedge.2.2.2 x touch
    have wLev : level P r mv.white < k := by unfold level; omega
    have xLev : k ≤ level P r x := by unfold level; omega
    have old : selected P r e := by
      unfold selected
      rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> omega
    have eq := selected_at_height P r old on
    change height P r (corner mv.finish) = 6*oldEdgeLayer P r e at eq
    exact ⟨e,on,ends.elim (fun z => .inl z.1) (fun z => .inr z.2),
      ends.elim (fun z => .inr z.2) (fun z => .inl z.1),black,old,by omega⟩
  obtain ⟨e,eOn,eWhite,eBlack,ac,eOld,eBand⟩ := get a ta
  obtain ⟨d,dOn,dWhite,dBlack,bc,dOld,dBand⟩ := get b tb
  have liveCorner {e : Edge G} {x : Fin n} (eOn : mv.finish ∈ sides e) (eWhite : atVertex mv.white e)
      (eBlack : atVertex x e) (black : P.part x = false) (old : selected P r e)
      (band : oldEdgeLayer P r e = k) (different : e ≠ mv.oldEdge) :
      P.part x = false ∧ level P r x = k ∧ Strict cut.bond.shore (!cut.bond.shore r) x ∧ x ∈ mv.finish.val ∧
        ∃ f : Face G, ∃ d : Edge G, f ≠ mv.finish ∧ x ∈ f.val ∧ height P r (corner f) = 6*k ∧
          atVertex mv.white d ∧ sides d = {mv.finish,f} ∧ d ≠ mv.oldEdge := by
    have ⟨notA,notB,notC⟩ := untouched e eOn eWhite old band different
    have live := cut.loads e
    unfold initial at live
    rw [height_load,if_pos old] at live
    simp [toggle,notA,notB,notC] at live
    have diff := load_edge_at_black_white P (F := cut.F) eBlack eWhite black mv.arrival.wedge.2.1
    have off : cut.F x ≠ cut.bond.band := by linarith
    have xq := endpoints_on_face eBlack eOn
    have pure := cut.bond.strict_of_off_band P r xq off
    have lev := (selected_layer_at_black P r old eBlack black).symm.trans band
    have corners : ∃ f ∈ sides e, f ≠ mv.finish := by
      obtain ⟨c,proper⟩ := face_three_color G
      have neq : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
      by_cases eq : left G e = mv.finish
      · exact ⟨right G e,by simp [sides],fun h => neq (eq.trans h.symm)⟩
      · exact ⟨left G e,by simp [sides],eq⟩
    obtain ⟨f,fOn,fq⟩ := corners
    have h := selected_at_height P r old fOn
    change height P r (corner f) = 6*oldEdgeLayer P r e at h
    have side : sides e = {mv.finish,f} := by
      simp only [sides,Finset.mem_insert,Finset.mem_singleton] at eOn fOn
      rcases eOn with ea|ea <;> rcases fOn with eb|eb
      · exact (fq (eb.trans ea.symm)).elim
      · simp [sides,ea,eb]
      · simp [sides,ea,eb,Finset.pair_comm]
      · exact (fq (eb.trans ea.symm)).elim
    exact ⟨black,lev,finishSide ▸ pure,xq,f,e,fq,endpoints_on_face eBlack fOn,
      h.trans (congrArg (fun j => 6*j) band),eWhite,side,different⟩
  by_cases eq : e = mv.oldEdge
  · have diff : d ≠ mv.oldEdge := fun h => ab (same_black_endpoint eBlack
      ((h.trans eq.symm) ▸ dBlack) ac bc)
    exact ⟨b,liveCorner dOn dWhite dBlack bc dOld dBand diff⟩
  · exact ⟨a,liveCorner eOn eWhite eBlack ac eOld eBand eq⟩

private theorem same_white_endpoint
    {e : Edge G} {x y : Fin n} (xe : atVertex x e) (ye : atVertex y e)
    (xWhite : P.part x = true) (yWhite : P.part y = true) : x = y := by
  have bad := P.cross _ _ (adjacent G e.val)
  change P.part (dst G e) = !P.part (src G e) at bad
  rcases xe with rfl|rfl <;> rcases ye with rfl|rfl <;> first | rfl |
    simp [xWhite,yWhite] at bad

private theorem two_thirds_origin_arm
    {u v b base base' : Fin n} {q z : Face G} (sq : r.val.length = 4) (different : u ≠ v)
    (stop : StopsAt P r base (center u)) (peer : StopsAt P r base' (center v))
    (two : TwoThirds P r q b u z) : Arm P r base (level P r u) q b := by
  obtain ⟨origin,j,arm,_,height'⟩ := two_thirds_trace P r two
  have actual : StopsAt P r origin (center u) := ⟨j,q,b,arm,.twoThirds two⟩
  have root := Arm.base_fan P r arm
  have originEq : origin = base :=
    (first_saddle_root_black_origins P r sq different stop peer origin root.2.1 root.1).resolve_right
      (fun eq => different (Site.center.inj (single_stop P r (eq ▸ actual) peer)))
  have jEq : j = level P r u := by unfold level; omega
  exact originEq ▸ jEq ▸ arm

/-- At a first layer containing two white saddles, both actual
incoming fan blacks are above the bond value. -/
theorem GuardedRelayResidual.both_white_first_fans_safe
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (whiteU : P.part u = true) (whiteV : P.part v = true)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) :
    ∀ {f : Face G} {x : Fin n}, Fan P r f x → level P r x = cut.bond.firstLayer →
      ∀ e : Edge G, atVertex x e → cut.bond.shore (left G e) = cut.bond.shore (right G e) := by
  let k := cut.bond.firstLayer
  have floor : k = min (level P r u) (level P r v) := by omega
  obtain ⟨_,q,z,b,_,two,_,_,_,_,bVal⟩ := cut.white_first_source_port_value P r part ac bc cc ra sq different
    second source floor uk whiteU fromSource aOld aCross aLayer
  obtain ⟨_,q',z',b',_,two',_,_,_,_,bVal'⟩ := cut.white_second_source_port_value_at_first_floor
    P r part ac bc cc ra sq different first source floor vk whiteV fromSource aOld aCross aLayer
  have aArm := uk.symm ▸ two_thirds_origin_arm P r sq different source.stopA source.stopC two
  have cArm := vk.symm ▸ two_thirds_origin_arm P r sq different.symm source.stopC source.stopA two'
  intro f x fan lev e on
  obtain ⟨base,j,arm,fh⟩ := every_fan_on_arm P r fan
  have jk : j = k := by
    have rad := height_of_radius P r fan.2.1
    have high := fan_black_high P r fan _ fan.2.1 fan.1
    have rem := height_mod P r (center x)
    simp [phase,fan.1] at rad rem
    unfold level at lev
    omega
  have arm' : Arm P r base k f x := jk ▸ arm
  have root := Arm.base_fan P r arm'
  have atValue : cut.bond.band < cut.F x := by
    rcases first_saddle_root_black_origins P r sq different source.stopA source.stopC base root.2.1 root.1 with a|c
    · obtain ⟨_,eq⟩ := Arm.deterministic P r (a ▸ arm') aArm
      have fEq := congrArg cut.F eq
      linarith
    · obtain ⟨_,eq⟩ := Arm.deterministic P r (c ▸ arm') cArm
      have fEq := congrArg cut.F eq
      linarith
  apply Classical.byContradiction
  intro cross
  have val := on.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  linarith

private theorem RelayWalk.other_first_ear_face_color
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (distinct : (0 : ZMod 3) ≠ i) (ij : i ≠ j) (j0 : j ≠ 0)
    {p : Face G} {vs es} (walk : RelayWalk P r c 0 i r p vs es)
    (order : vs.map (relayRank P r c i) = List.range' 1 (es.length+1))
    {k : ℕ} (mv : SourceRhombusOnWalk P r k vs es)
    (qColor : c mv.finish = 0)
    {e : Edge G} {g : Face G} (neq : g ≠ mv.finish) (side : sides e = {mv.finish,g})
    (atY : atVertex mv.white e) (different : e ≠ mv.oldEdge) : c g = j := by
  obtain ⟨a,b,_,atB,oldSide,port⟩ := walk.edge_slot P r mv.oldSlot
  have eq : b = mv.finish := Option.some.inj (atB.symm.trans mv.finishSlot)
  obtain ⟨_,old,_⟩ := source_rhombus_old_layer P r distinct walk order mv
  have aColor := (port.resolve_left (fun h => h.2.2 old)).1
  have ya := endpoints_on_face mv.atOld (show a ∈ sides mv.oldEdge by simp [oldSide])
  have yg := endpoints_on_face atY (show g ∈ sides e by simp [side])
  have gNotI : c g ≠ i := by
    intro col
    have ga := around_distinct G c proper yg ya (col.trans aColor.symm)
    have same := sides_injective (side.trans (by simpa [ga,eq,Finset.pair_comm] using oldSide.symm))
    exact different same
  have gNotRoot : c g ≠ 0 := fun eq' => neq
    (around_distinct G c proper yg mv.arrival.wedge.1 (eq'.trans qColor.symm))
  exact remaining_color _ _ _ _ ij distinct.symm j0 gNotI gNotRoot

/-- The two source ears on a common white floor each have a retained
old edge. Their strictly nonroot black endpoints see two low faces,
whose colors identify their possible third, high face. -/
theorem GuardedRelayResidual.both_white_first_live_ear_contacts_at_seed_shores
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (whiteU : P.part u = true) (whiteV : P.part v = true)
    (none : saddles P r = ∅)
    (seedShoreA : ∀ h, 6*cut.bond.firstLayer < height P r (corner h) →
      RelayNight222SourcePortOnWalk P r source.baseA u h cut.va cut.ab → cut.bond.shore h = !cut.bond.shore r)
    (seedShoreC : ∀ h, 6*cut.bond.firstLayer < height P r (corner h) →
      RelayNight222SourcePortOnWalk P r source.baseC v h cut.vc.reverse cut.ca.reverse →
      cut.bond.shore h = !cut.bond.shore r) :
    ∃ qA qC : Face G, qA ≠ qC ∧
      cut.va[2*cut.bond.firstLayer]? = some qA ∧ cut.vc.reverse[2*cut.bond.firstLayer]? = some qC ∧
      (∃ x f, P.part x = false ∧ level P r x = cut.bond.firstLayer ∧ Strict cut.bond.shore (!cut.bond.shore r) x ∧
        x ∈ qA.val ∧ x ∈ f.val ∧ height P r (corner f) = 6*cut.bond.firstLayer ∧ classColor A B f = 2) ∧
      (∃ x f, P.part x = false ∧ level P r x = cut.bond.firstLayer ∧ Strict cut.bond.shore (!cut.bond.shore r) x ∧
        x ∈ qC.val ∧ x ∈ f.val ∧ height P r (corner f) = 6*cut.bond.firstLayer ∧ classColor A B f = 1) := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rColor : c r = 0 := by simp [c,classColor,ra]
  have floor : k = min (level P r u) (level P r v) := by omega
  have positive : 0 < k := relay_first_layer_pos P r cut.bond
  obtain ⟨a,aOn,d,dOn,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second floor
    (fun _ => whiteU) (fun _ => whiteV)
  obtain ⟨aCross,aOld,aLayer⟩ := (pair a).mpr (.inl rfl)
  obtain ⟨dCross,dOld,dLayer⟩ := (pair d).mpr (.inr rfl)
  obtain ⟨mvA⟩ := source.movesA (k-1) (by omega)
  obtain ⟨mvC⟩ := source.movesC (k-1) (by omega)
  obtain ⟨valueA,valueC⟩ := cut.common_source_ears_at_band P r part ac bc cc ra sq different source positive
    floor.le mvA mvC (.inl aOn) aOld aCross aLayer
  have ordC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) :=
    by simpa using cut.orderC
  have back := cut.walkC.reverse P r
  obtain ⟨memA,selA,layerA⟩ := source_rhombus_old_layer P r (by decide) cut.walkA cut.orderA mvA
  obtain ⟨memC,selC,layerC⟩ := source_rhombus_old_layer P r (by decide) back ordC mvC
  have layerA' : oldEdgeLayer P r mvA.oldEdge = k := by omega
  have layerC' : oldEdgeLayer P r mvC.oldEdge = k := by omega
  have qAColor : c mvA.finish = 0 := (wedge_color P r c proper mvA.arrival.wedge).trans rColor
  have qCColor : c mvC.finish = 0 := (wedge_color P r c proper mvC.arrival.wedge).trans rColor
  obtain ⟨seedA,seedC,portA,portC,entA,entC,_,_⟩ := source.ports
  have atSeedA := fun high => seedShoreA seedA high entA
  have atSeedC := fun high => seedShoreC seedC high entC
  obtain ⟨qA,eA,eAOn,eASide,eANew,qAH,atA,whiteA⟩ := entA
  obtain ⟨qC,eC,eCOn,eCSide,eCNew,qCH,atC,whiteC⟩ := entC
  obtain ⟨bA,_,armA,_,_⟩ := whiteA whiteU
  obtain ⟨bC,_,armC,_,_⟩ := whiteC whiteV
  have armsA : Arm P r source.baseA k qA bA := by simpa only [←uk] using armA
  have armsC : Arm P r source.baseC k qC bC := by simpa only [←vk] using armC
  have neq := distinct_stopped_source_corners P r different source.stopA source.stopC positive armsA armsC
  have slotA : cut.va[2*k]? = some qA := by simpa only [←uk] using atA
  have slotC : cut.vc.reverse[2*k]? = some qC := by simpa only [←vk] using atC
  have eqA : mvA.finish = qA := Option.some.inj (mvA.finishSlot.symm.trans
    (by simpa only [show 2*(k-1)+2 = 2*k by omega] using slotA))
  have eqC : mvC.finish = qC := Option.some.inj (mvC.finishSlot.symm.trans
    (by simpa only [show 2*(k-1)+2 = 2*k by omega] using slotC))
  have differentWhites : mvA.white ≠ mvC.white := by
    intro same
    have eq := around_distinct G c proper mvA.arrival.wedge.1 (same.symm ▸ mvC.arrival.wedge.1)
      (qAColor.trans qCColor.symm)
    exact neq (eqA.symm.trans (eq.trans eqC))
  have cSeedA : c seedA ≠ c r := by
    have qA0 : c qA = 0 := eqA ▸ qAColor
    intro eq
    have diff : qA ≠ seedA := by
      have atLeft : left G eA ∈ sides eA := by simp [sides]
      have atRight : right G eA ∈ sides eA := by simp [sides]
      intro same
      rw [eASide,same] at atLeft atRight
      simp at atLeft atRight
      exact proper eA (congrArg c (atLeft.trans atRight.symm))
    exact diff (around_distinct G c proper (side_contains (show qA ∈ sides eA by simp [eASide])).1
      (side_contains (show seedA ∈ sides eA by simp [eASide])).1 (qA0.trans ((eq.trans rColor).symm)))
  have cSeedC : c seedC ≠ c r := by
    have qC0 : c qC = 0 := eqC ▸ qCColor
    intro eq
    have diff : qC ≠ seedC := by
      have atLeft : left G eC ∈ sides eC := by simp [sides]
      have atRight : right G eC ∈ sides eC := by simp [sides]
      intro same
      rw [eCSide,same] at atLeft atRight
      simp at atLeft atRight
      exact proper eC (congrArg c (atLeft.trans atRight.symm))
    exact diff (around_distinct G c proper (side_contains (show qC ∈ sides eC by simp [eCSide])).1
      (side_contains (show seedC ∈ sides eC by simp [eCSide])).1 (qC0.trans ((eq.trans rColor).symm)))
  have portColor {x w : Fin n} {p seed : Face G} (port : MixedPortSeed P r x p w seed) :
      c p = c seed := by
    cases port with
    | third _ _ _ _ _ _ _ arm _ => exact (arm.endpoint P r c proper).1
    | twoThirds _ _ _ _ _ _ arm _ => exact (arm.endpoint P r c proper).1
  have seedAHigh := portA.seed_height P r proper (fun eq => cSeedA ((portColor portA).symm.trans eq)) none
  have seedCHigh := portC.seed_height P r proper (fun eq => cSeedC ((portColor portC).symm.trans eq)) none
  have qAOpp : cut.bond.shore mvA.finish = !cut.bond.shore r := by
    have live := cut.added_edge_load_one P r eANew (.inl eAOn)
    have loc : qA ∈ sides eA := by simp [eASide]
    exact eqA.symm ▸ cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
      (show seedA ∈ sides eA by simp [eASide]) (atSeedA (by omega)) qA loc
  have qCOpp : cut.bond.shore mvC.finish = !cut.bond.shore r := by
    have live := cut.added_edge_load_one P r eCNew (.inr (.inr (List.mem_reverse.mp eCOn)))
    have loc : qC ∈ sides eC := by simp [eCSide]
    exact eqC.symm ▸ cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
      (show seedC ∈ sides eC by simp [eCSide]) (atSeedC (by omega)) qC loc
  have noMiddle {g : Face G} (col : c g = 0) {e : Edge G} (on : g ∈ sides e) : e ∉ cut.bt := by
    intro mem
    rcases color_on_walk_edge P r cut.walkB mem on with h|h
    · exact (by decide : (0 : ZMod 3) ≠ 1) (col.symm.trans h)
    · exact (by decide : (0 : ZMod 3) ≠ 2) (col.symm.trans h)
  obtain ⟨x,xBlack,xLevel,xPure,xOn,f,e,fne,xF,fh,atY,side,de⟩ :=
    white_first_source_other_live_black P r cut mvA valueA
      (eqA.symm ▸ qAH.trans (congrArg (fun j => 6*j) uk.symm)) qAOpp
      (fun e qOn yOn old band ne => ⟨
        fun mem => ne (source.onceA _ mem old _ memA selA (band.trans layerA'.symm)),
        noMiddle qAColor qOn,
        fun mem => differentWhites (same_white_endpoint P yOn
          ((source.onceC _ mem old _ (List.mem_reverse.mp memC) selC (band.trans layerC'.symm)).symm ▸ mvC.atOld)
          mvA.arrival.wedge.2.1 mvC.arrival.wedge.2.1)⟩)
  obtain ⟨y,yBlack,yLevel,yPure,yOn,g,e',gne,yG,gh,atY',side',de'⟩ :=
    white_first_source_other_live_black P r cut mvC valueC
      (eqC.symm ▸ qCH.trans (congrArg (fun j => 6*j) vk.symm)) qCOpp
      (fun e qOn yOn old band ne => ⟨
        fun mem => differentWhites (same_white_endpoint P
          ((source.onceA _ mem old _ memA selA (band.trans layerA'.symm)).symm ▸ mvA.atOld) yOn
          mvA.arrival.wedge.2.1 mvC.arrival.wedge.2.1),
        noMiddle qCColor qOn,
        fun mem => ne (source.onceC _ mem old _ (List.mem_reverse.mp memC) selC (band.trans layerC'.symm))⟩)
  have fColor := RelayWalk.other_first_ear_face_color P r proper (by decide : (0 : ZMod 3) ≠ 1)
    (by decide : (1 : ZMod 3) ≠ 2) (by decide) cut.walkA cut.orderA mvA qAColor fne side atY de
  have gColor := RelayWalk.other_first_ear_face_color P r proper (by decide : (0 : ZMod 3) ≠ 2)
    (by decide : (2 : ZMod 3) ≠ 1) (by decide) back ordC mvC qCColor gne side' atY' de'
  exact ⟨qA,qC,neq,slotA,slotC,⟨x,f,xBlack,xLevel,xPure,eqA ▸ xOn,xF,fh,fColor⟩,
    ⟨y,g,yBlack,yLevel,yPure,eqC ▸ yOn,yG,gh,gColor⟩⟩

theorem GuardedRelayResidual.both_white_first_live_ear_contacts
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (whiteU : P.part u = true) (whiteV : P.part v = true)
    (none : saddles P r = ∅)
    (highSide : ∀ g : Face G, 6*cut.bond.firstLayer < height P r (corner g) → cut.bond.shore g = !cut.bond.shore r) :
    ∃ qA qC : Face G, qA ≠ qC ∧
      cut.va[2*cut.bond.firstLayer]? = some qA ∧ cut.vc.reverse[2*cut.bond.firstLayer]? = some qC ∧
      (∃ x f, P.part x = false ∧ level P r x = cut.bond.firstLayer ∧ Strict cut.bond.shore (!cut.bond.shore r) x ∧
        x ∈ qA.val ∧ x ∈ f.val ∧ height P r (corner f) = 6*cut.bond.firstLayer ∧ classColor A B f = 2) ∧
      (∃ x f, P.part x = false ∧ level P r x = cut.bond.firstLayer ∧ Strict cut.bond.shore (!cut.bond.shore r) x ∧
        x ∈ qC.val ∧ x ∈ f.val ∧ height P r (corner f) = 6*cut.bond.firstLayer ∧ classColor A B f = 1) := by
  exact cut.both_white_first_live_ear_contacts_at_seed_shores P r part ac bc cc ra sq different
    first second source uk vk whiteU whiteV none
    (fun h high _ => highSide h high) (fun h high _ => highSide h high)

#print axioms white_source_exact_finish_contacts
#print axioms white_first_source_other_live_black
#print axioms GuardedRelayResidual.both_white_first_fans_safe
#print axioms GuardedRelayResidual.both_white_first_live_ear_contacts_at_seed_shores
#print axioms GuardedRelayResidual.both_white_first_live_ear_contacts

end HeZhang.FacialMap.Sphere.Branch222
