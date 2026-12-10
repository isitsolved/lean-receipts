import HeZhangSphere.RelayNight222MiddleAnchoredRise
import HeZhangSphere.RelayNight222MiddlePureWidth
import HeZhangSphere.RelayNight222MiddleBounded

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private radial_corner_at_other_side from HeZhangSphere.RelayNight222MiddlePortRim
open private peak_corner_levels from HeZhangSphere.Branch330FractionalBondsRollback
open private cap_rim_only_one_white StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private corner_lower_level from HeZhangSphere.Split222RelayBelowCoarea
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private fourth_impossible from HeZhangSphere.FoldTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem strand_addition_at_integer_peak {L : ℕ} {dest : Site G} {e : Edge G}
    (trace : StrandTraceEdge P r L dest e) (new : ¬selected P r e)
    {m : Face G} (side : m ∈ sides e) (mr : m ≠ r) (zero : arity P r m = 0) :
    dest = corner m ∧ L+6 ≤ height P r (corner m) := by
  obtain ⟨q,p,b,w,move,low,rest,hit⟩ := trace
  obtain ⟨_,on,pSide⟩ := hit.2.resolve_left (fun h => new h.1)
  have wm := endpoints_on_face on side
  have eq : m = p := by
    by_contra ne
    have off := ((move.tips P r p).2.mpr rfl).2
    have bm := radial_corner_at_other_side (G.symmetric _ _ move.across) move.target off m wm ne
    have bound := zero_arity_centers P r mr zero w wm
    have h := wedge_corners P r move.start bm
    have rad := height_of_radius P r move.target
    simp [phase,move.white] at rad
    have rise := move.rise
    omega
  subst m
  refine ⟨?_,by have := move.rise; omega⟩
  cases rest with
  | peak => rfl
  | blackEnd wedge _ => exact (not_lt_of_gt (zero_arity_centers P r mr zero _ wedge.onFace) wedge.high).elim
  | whiteEnd wedge _ _ => exact (not_lt_of_gt (zero_arity_centers P r mr zero _ wedge.onFace) wedge.high).elim
  | extend next _ => exact (not_lt_of_gt (zero_arity_centers P r mr zero _ next.start.onFace) next.start.high).elim

private theorem third_outer_corner_neighbor
    {v w x : Fin n} {m seed : Face G} (link : Link (G := G) v) {a d i : Fin 3}
    (ia : i ≠ a) (id : i ≠ d) (ad : a ≠ d) (third : Third P r (link.face i) v)
    (outer : link.nbr a ∈ seed.val) (outerOff : v ∉ seed.val)
    (shared : ThirdEndpoint P r v (link.nbr d) w)
    {k : ℕ} (vk : level P r v = k) (wHigh : k < level P r w)
    (xm : x ∈ m.val) (vm : v ∉ m.val) (adj : x ∈ G.neighbors v)
    (xk : level P r x = k) (mHigh : 6*k+2 < height P r (corner m)) :
    (m = seed ∧ x = link.nbr a) ∨
      (x = link.nbr d ∧ Via (fun s => 6*k+2 < height P r s) (corner m) (center w)) := by
  obtain ⟨j,jx⟩ := link.neighbors x adj
  have ji : j ≠ i := by
    intro eq
    have low := (third_base_levels P r link i third).2
    rw [←jx,eq] at xk
    omega
  have split : j = a ∨ j = d := (by decide : ∀ i a d j : Fin 3,
    i ≠ a → i ≠ d → a ≠ d → j ≠ i → j = a ∨ j = d) _ _ _ _ ia id ad ji
  rcases split with rfl|rfl
  · left
    refine ⟨?_,jx.symm⟩
    apply Classical.byContradiction
    intro ne
    exact vm (other_corners_shared (G.symmetric _ _ (link.adjacent j)) outer outerOff (jx.symm ▸ xm) ne)
  · right
    cases shared with
    | short eq =>
      rw [eq,jx] at wHigh
      omega
    | @long q xq vq path =>
      have same : m = q := Classical.byContradiction (fun ne =>
        vm (other_corners_shared (G.symmetric _ _ (link.adjacent j)) xq vq (jx.symm ▸ xm) ne))
      exact ⟨jx.symm,strand_above P r (same.symm ▸ path) mHigh⟩

private theorem peak_rim_contact_at_common_third
    {A B C : List (List (Fin n))} {u v w a b : Fin n} {p t m other seed farSeed : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {k : ℕ} (ak : level P r a = k) (bk : level P r b = k)
    (blackA : P.part a = false) (blackB : P.part b = false)
    (wHigh : k < level P r w) (zero : arity P r m = 0) (heightM : height P r (corner m) = 6*(k+1))
    (portA : MixedPortSeed P r a m w seed) (portB : MixedPortSeed P r b other w farSeed)
    (seedEq : seed = m) (nm : m ≠ other)
    (noOther : ¬Via (fun s => 6*k+2 < height P r s) (corner m) (corner other))
    (noShared : ¬Via (fun s => 6*k+2 < height P r s) (corner m) (center w))
    (anchor : ∀ x ∈ G.neighbors a, level P r x = k → cut.bond.band ≤ cut.F x)
    (trace : ∀ e : Edge G, e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca →
      ¬selected P r e → m ∈ sides e →
      RelayNight222SourceDetailed P r a m e ∨ MiddleAllTraceSeeded P r a b w seed farSeed m other e) :
    ∃ x ∈ m.val, P.part x = true ∧ cut.bond.band ≤ cut.F x ∧
      ∀ y ∈ m.val, y ≠ x → cut.F y = cut.F x+1 := by
  have mr : m ≠ r := by intro eq; rw [eq,root_height] at heightM; omega
  cases portA with
  | @third a w m seed link i j d ij id jd th xa vSeed route shared =>
    have xm : link.nbr j ∈ m.val := seedEq ▸ xa
    have xWhite : P.part (link.nbr j) = true := by simp [P.cross _ _ (link.adjacent j),blackA]
    have centerLevel {x : Fin n} (xq : x ∈ m.val) : level P r x = k := by
      have l := peak_corner_levels P r mr zero _ xq
      omega
    refine ⟨link.nbr j,xm,xWhite,anchor _ (link.adjacent j) (centerLevel xm),?_⟩
    apply cap_rim_only_one_white P xm xWhite ?_ (cut.unit m)
    intro e side off
    have fresh : ¬selected P r e := by
      obtain ⟨srcOn,dstOn⟩ := side_contains side
      unfold selected
      rw [centerLevel srcOn,centerLevel dstOn]
      simp
    have am : a ∉ m.val := fun am => by
      have eq := (th.flat m am).trans (Third.corner_height_eq_layer P r th)
      omega
    have own {x : Fin n} (on : atVertex x e) (adj : x ∈ G.neighbors a) : False := by
      have atM := endpoints_on_face on side
      rcases third_outer_corner_neighbor P r link ij id jd th xa vSeed shared ak wHigh atM am adj
          (centerLevel atM) (by omega) with ⟨_,same⟩|bad
      · exact off (same ▸ on)
      · exact noShared bad.2
    have peer {x : Fin n} (on : atVertex x e) (adj : x ∈ G.neighbors b) : False := by
      cases portB with
      | @third b w other farSeed L i a d ia id ad th' outer vOff path shortOrLong =>
        have bm : b ∉ m.val := fun bm => by
          have eq := (th'.flat m bm).trans (Third.corner_height_eq_layer P r th')
          omega
        have xOn := endpoints_on_face on side
        rcases third_outer_corner_neighbor P r L ia id ad th' outer vOff shortOrLong bk wHigh xOn bm adj
            (centerLevel xOn) (by omega) with ⟨same,_⟩|bad
        · exact noOther (strand_above P r (same.symm ▸ path) (by omega))
        · exact noShared bad.2
      | twoThirds ha _ _ _ _ _ _ _ =>
        have white := P.cross _ _ ha.across
        simp [blackB,ha.fan.1] at white
    have noPort {x : Fin n} (col : P.part x = false) (kill : ∀ y, atVertex y e → y ∈ G.neighbors x → False)
        (tag : SaddleSidePort P r x w e) : False := by
      cases tag with
      | third _ _ on adj _ _ _ _ _ _ _ => exact kill _ on adj
      | twoThirds _ _ _ _ _ _ white _ _ _ => simp [col] at white
      | selectedAtBase _ _ old _ => exact fresh old
    have zeroLoad : load P cut.F e = 0 := by
      by_cases member : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca
      · exfalso
        rcases trace e member fresh side with raw|middle
        · rcases raw with low|⟨_,bad|⟨x,adj,on⟩,_⟩|arm
          · have le := low m side
            omega
          · simp [blackA] at bad
          · exact own on adj
          · have h := (strand_addition_at_integer_peak P r arm fresh side mr zero).2
            omega
        · rcases middle with (ownPort|peerPort)|⟨_,outer⟩|⟨peerArm,_⟩|sharedArm|⟨bridge,_⟩
          · exact noPort blackA (fun _ on adj => own on adj) ownPort
          · exact noPort blackB (fun _ on adj => peer on adj) peerPort
          · obtain ⟨_,_,route⟩ := outer fresh side
            exact (lt_irrefl _ (seedEq ▸ route.rise P r))
          · have bad := (strand_addition_at_integer_peak P r peerArm fresh side mr zero).1
            exact nm (Site.corner.inj bad.symm)
          · have bad := (strand_addition_at_integer_peak P r sharedArm fresh side mr zero).1
            contradiction
          · have wm := endpoints_on_face (bridge.2 fresh) side
            have lev := centerLevel wm
            omega
      · have loadEq := cut.loads e
        unfold initial at loadEq
        rw [height_load,if_neg fresh] at loadEq
        push_neg at member
        simpa [toggle,member.1,member.2.1,member.2.2] using loadEq
    exact zeroLoad
  | twoThirds h _ _ _ _ _ _ _ =>
    have white := P.cross _ _ h.across
    simp [blackA,h.fan.1] at white

private theorem integer_cap_white_exits_le_one
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) (binary : Binary P F)
    {m : Face G} (opp : bond.shore m = !bond.shore r)
    {x : Fin n} (xm : x ∈ m.val) (low : bond.band ≤ F x)
    (rim : ∀ y ∈ m.val, y ≠ x → F y = F x+1) :
    ((crossings (G := G) (pureShore bond.shore (!bond.shore r))).filter
      (fun d => P.part d.val.1 ∧ d.val.1 ∈ m.val)).card ≤ 1 := by
  classical
  let s := bond.shore
  let S := pureShore s (!s r)
  let exits := (crossings (G := G) S).filter (fun d => P.part d.val.1 ∧ d.val.1 ∈ m.val)
  change exits.card ≤ 1
  have starts (d : Dart G) (mem : d ∈ exits) : d.val.1 = x := by
    obtain ⟨cut,white,on⟩ := Finset.mem_filter.mp mem
    obtain ⟨yes,no⟩ := mem_crossings.mp cut
    obtain ⟨g,_,_,dg,eg,_,_⟩ := edge_faces (adjacent G d)
    have pure : Strict s (!s r) d.val.1 := of_decide_eq_true yes
    have band : F d.val.2 = bond.band := by
      by_contra off
      have before : Strict s (s g) d.val.2 := bond.strict_of_off_band P r eg off
      have strict : Strict s (!s r) d.val.2 := (congrArg (fun c => Strict s c d.val.2) (pure g dg)).mp before
      exact Bool.noConfusion ((decide_eq_true strict : S d.val.2 = true).symm.trans no)
    have notHigh := (white_neighbor_value P binary white (adjacent G d)).1
    apply Classical.byContradiction
    intro different
    linarith [rim _ on different]
  obtain ⟨a,b,ab,xa,xb⟩ := two_neighbors (List.mem_toFinset.mp m.property) xm
  have interior {v : Fin n} (touch : Touch m.val x v) : S v = true := by
    have ne : v ≠ x :=
      (unequal G (dartOf G (touch_adj (List.mem_toFinset.mp m.property) touch))).symm
    have value := rim v (touch_ends touch).2 ne
    exact decide_eq_true (opp ▸ bond.strict_of_off_band P r (touch_ends touch).2 (by linarith))
  apply Finset.card_le_one.mpr
  intro d dm e em
  have dx := starts d dm
  have ex := starts e em
  have da := (mem_crossings.mp (Finset.mem_filter.mp dm).1).2
  have ea := (mem_crossings.mp (Finset.mem_filter.mp em).1).2
  have d1 : d.val.2 ≠ a := fun eq => by rw [eq,interior xa] at da; contradiction
  have d2 : d.val.2 ≠ b := fun eq => by rw [eq,interior xb] at da; contradiction
  have e1 : e.val.2 ≠ a := fun eq => by rw [eq,interior xa] at ea; contradiction
  have e2 : e.val.2 ≠ b := fun eq => by rw [eq,interior xb] at ea; contradiction
  have same := fourth_impossible (Nat.le_of_eq (G.cubic x))
    (touch_adj (List.mem_toFinset.mp m.property) xa) (touch_adj (List.mem_toFinset.mp m.property) xb)
    (dx ▸ adjacent G d) (ex ▸ adjacent G e) ab d1.symm e1.symm d2.symm e2.symm
  exact Subtype.ext (Prod.ext (dx.trans ex.symm) same)

/-- If no strict vertex survives above a bounded common-third ring,
every strict white must lie at one of the two adjacent integer caps.
Their combined white exits are too few for the actual matched bond. -/
theorem GuardedRelayResidual.no_same_third_bounded_without_high
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    (uk : level P r u = cut.bond.firstLayer) (vk : level P r v = cut.bond.firstLayer)
    (anchorU : ∀ x ∈ G.neighbors u, level P r x = cut.bond.firstLayer → cut.bond.band ≤ cut.F x)
    (anchorV : ∀ x ∈ G.neighbors v, level P r x = cut.bond.firstLayer → cut.bond.band ≤ cut.F x)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (empty : ∀ x, cut.bond.firstLayer < level P r x → ¬Strict cut.bond.shore (!cut.bond.shore r) x) :
    False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let c := classColor (G := G) A B
  let D (x : Site G) := 6*k+2 < height P r x
  let S := pureShore s (!s r)
  let W := (crossings (G := G) S).filter (fun d => P.part d.val.1)
  let capExits (m : Face G) := (crossings (G := G) S).filter (fun d => P.part d.val.1 ∧ d.val.1 ∈ m.val)
  have proper := classColor_proper part ac bc cc
  have hp : c p = 1 := main_class_B_iff part |>.mpr pb
  have ht : c t = 2 := main_class_C_iff part |>.mpr tc
  have hr : c r = 0 := by simp [c,classColor,ra]
  have pr : p ≠ r := fun eq => (by decide : (1 : ZMod 3) ≠ 0) (hp.symm.trans (eq ▸ hr))
  have tr : t ≠ r := fun eq => (by decide : (2 : ZMod 3) ≠ 0) (ht.symm.trans (eq ▸ hr))
  have pt : p ≠ t := fun eq => (by decide : (1 : ZMod 3) ≠ 2) (hp.symm.trans (eq.symm ▸ ht))
  have atU : height P r (center u) = 6*k+2 := by
    have mod := height_mod P r (center u)
    simp [phase,third.black] at mod
    unfold level at uk
    dsimp [k]
    omega
  have atV : height P r (center v) = 6*k+2 := by
    have mod := height_mod P r (center v)
    simp [phase,other.black] at mod
    unfold level at vk
    dsimp [k]
    omega
  obtain ⟨_,noPT,noPW,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
    pb tc first second different (atU.trans atV.symm).le atU.le
  have noTW : ¬Via D (corner t) (center w) := fun path => (Nat.not_lt_of_ge atV.le) (tw.mp path)
  have core := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have wHigh : k < level P r w := by
    have order : level P r u ≤ level P r v := by omega
    have up := upper_arm_floor P r (relay_shared_floors P r first second different order).1
    omega
  have pureAt := cut.same_third_floor_strict_levels P r sq different first second source third other uk.symm vk.symm
  have exactLevel (x : Fin n) (pure : Strict s (!s r) x) : level P r x = k :=
    le_antisymm (Nat.le_of_not_gt (fun high => empty x high pure)) (pureAt x pure)
  have onCaps (x : Fin n) (white : P.part x = true) (strict : Strict s (!s r) x) :
      x ∈ p.val ∨ x ∈ t.val := by
    have lev := exactLevel x strict
    obtain ⟨g,xg,high⟩ : ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
      apply Classical.byContradiction
      intro noHigh
      have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
        Nat.le_of_not_gt (fun h => noHigh ⟨g,xg,h⟩)
      exact (Nat.ne_of_gt wHigh) (core.2 x (flat_white_is_peak P r white lev flat) ▸ lev)
    by_cases gp : g = p
    · exact .inl (gp ▸ xg)
    by_cases gt : g = t
    · exact .inr (gt ▸ xg)
    exfalso
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at high; omega
    have arity := core.1 g gr gp gt
    have degree := degree_eq_twice_arity P r g
    rw [arity] at degree
    obtain ⟨e,mem⟩ := List.exists_mem_of_length_pos (show 0 < ((darts g.val).filter
      (fun d => decide (level P r d.1 ≠ level P r d.2))).length by omega)
    obtain ⟨dart,separate⟩ := List.mem_filter.mp mem
    have ends := dart_ends dart
    have gOpp := strict g xg
    have onlyLevel (y : Fin n) (yg : y ∈ g.val) : level P r y = k := by
      apply le_antisymm _ (corner_lower_level P r yg high)
      apply Nat.le_of_not_gt
      intro hy
      exact empty y hy (gOpp ▸ strict_above_bounded P r bounded hy yg)
    exact (of_decide_eq_true separate) ((onlyLevel _ ends.1).trans (onlyLevel _ ends.2).symm)
  obtain ⟨seedP,seedT,portP,portT,_,_,middle,_⟩ := source.ports
  obtain ⟨slotP,slotT,_,_,planP,planT,_,_,_,_,_,_,_,edgeTrace⟩ := middle.traced
  have capBound (m : Face G) (rm : m ≠ r) (zero : arity P r m = 0)
      (rim : height P r (corner m) = 6*(k+1) →
        ∃ x ∈ m.val, P.part x = true ∧ cut.bond.band ≤ cut.F x ∧
          ∀ y ∈ m.val, y ≠ x → cut.F y = cut.F x+1) : (capExits m).card ≤ 1 := by
    by_cases any : (capExits m).Nonempty
    · obtain ⟨d,mem⟩ := any
      obtain ⟨edge,white,dm⟩ := Finset.mem_filter.mp mem
      have strict : Strict s (!s r) d.val.1 := of_decide_eq_true (mem_crossings.mp edge).1
      have opp := strict m dm
      have side := peak_corner_levels P r rm zero _ dm
      rw [exactLevel _ strict] at side
      have mod := height_mod P r (corner m)
      simp [phase] at mod
      have eq : height P r (corner m) = 6*(k+1) := by omega
      obtain ⟨x,xm,_,hx,all⟩ := rim eq
      exact integer_cap_white_exits_le_one P r cut.bond cut.binary opp xm hx all
    · have eq := Finset.not_nonempty_iff_eq_empty.mp any
      simp [eq]
  have left : (capExits p).card ≤ 1 := by
    apply capBound p pr first.integer
    intro eq
    have seedHeight := portP.seed_height P r proper (fun bad => (by decide : (1 : ZMod 3) ≠ 0)
      (hp.symm.trans (bad.trans hr))) none
    have seedIs := (StrandSlots.corner_height P r planP).2 (by omega)
    apply peak_rim_contact_at_common_third P r cut uk vk third.black other.black wHigh first.integer eq
      portP portT seedIs pt noPT noPW anchorU
    intro e hit _ side
    rcases hit with left|mid|right
    · exact .inl (source.outerA e left)
    · exact .inr (edgeTrace e mid).2
    · rcases color_on_walk_edge P r cut.walkC right side with h|h
      · exact ((by decide : (1 : ZMod 3) ≠ 2) (hp.symm.trans h)).elim
      · exact ((by decide : (1 : ZMod 3) ≠ 0) (hp.symm.trans h)).elim
  have right : (capExits t).card ≤ 1 := by
    apply capBound t tr second.integer
    intro eq
    have seedHeight := portT.seed_height P r proper (fun bad => (by decide : (2 : ZMod 3) ≠ 0)
      (ht.symm.trans (bad.trans hr))) none
    have seedIs := (StrandSlots.corner_height P r planT).2 (by omega)
    apply peak_rim_contact_at_common_third P r cut vk uk other.black third.black wHigh second.integer eq
      portT portP seedIs pt.symm (fun bad => noPT (via_symm bad)) noTW anchorV
    intro e hit _ side
    rcases hit with left|mid|right
    · rcases color_on_walk_edge P r cut.walkA left side with h|h
      · exact ((by decide : (2 : ZMod 3) ≠ 0) (ht.symm.trans h)).elim
      · exact ((by decide : (2 : ZMod 3) ≠ 1) (ht.symm.trans h)).elim
    · right
      rcases (edgeTrace e mid).2 with portal|pSide|tSide|shared|bridge
      · exact .inl (portal.elim Or.inr Or.inl)
      · exact .inr (.inr (.inl pSide))
      · exact .inr (.inl tSide)
      · exact .inr (.inr (.inr (.inl shared)))
      · exact .inr (.inr (.inr (.inr bridge)))
    · exact .inl (source.outerC e right)
  have contain : W ⊆ capExits p ∪ capExits t := by
    intro d mem
    obtain ⟨e,white⟩ := Finset.mem_filter.mp mem
    have strict : Strict s (!s r) d.val.1 := of_decide_eq_true (mem_crossings.mp e).1
    rcases onCaps _ white strict with pOn|tOn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨e,white,pOn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨e,white,tOn⟩)
  have few := (Finset.card_le_card contain).trans (Finset.card_union_le _ _)
  have many : 3 ≤ W.card := cut.bond.strict_white_exit_count_ge_three P r part ac bc cc sq sep noThree cut.unit
  omega

/-- The only possible high strict vertex in a bounded common-third
first-layer omission is its black common peak one band above. -/
theorem GuardedRelayResidual.same_third_bounded_unique_high_black_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    (uk : level P r u = cut.bond.firstLayer) (vk : level P r v = cut.bond.firstLayer)
    (anchorU : ∀ x ∈ G.neighbors u, level P r x = cut.bond.firstLayer → cut.bond.band ≤ cut.F x)
    (anchorV : ∀ x ∈ G.neighbors v, level P r x = cut.bond.firstLayer → cut.bond.band ≤ cut.F x)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    P.part w = false ∧ level P r w = cut.bond.firstLayer+1 ∧
      ∀ x, (cut.bond.firstLayer < level P r x ∧ Strict cut.bond.shore (!cut.bond.shore r) x) ↔ x = w := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let R (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  obtain ⟨v₀,high,pure⟩ : ∃ x, k < level P r x ∧ Strict s (!s r) x := by
    apply Classical.byContradiction
    intro no
    exact cut.no_same_third_bounded_without_high P r part ac bc cc qa qb qc ra sq none sep noThree
      different pb tc first second source third other uk vk anchorU anchorV bounded
      (fun x hx pure => no ⟨x,hx,pure⟩)
  have onV : R v₀ = true := decide_eq_true ⟨high,pure⟩
  have width : boundaryLength (G := G) R ≤ 3 :=
    cut.bounded_same_third_first_width P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source third other uk.symm vk.symm bounded
  have rootOff (x : Fin n) (xr : x ∈ r.val) : R x = false := by
    apply decide_eq_false
    intro yes
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (yes.2 r xr)
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨b,d,bd,ab,ad⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have minimum := at_least_three_crossings (G := G) R ⟨v₀,onV⟩ ⟨a,rootOff a ar⟩
  have singleton (x : Fin n) (on : R x = true) : x = v₀ := by
    apply Classical.byContradiction
    intro diff
    exact noThree ⟨R,by omega,⟨x,v₀,on,onV,diff⟩,
      ⟨b,d,by simp [rootOff b (touch_ends ab).2],by simp [rootOff d (touch_ends ad).2],bd⟩⟩
  have adjacentLevel (x : Fin n) (adj : x ∈ G.neighbors v₀) : level P r x ≤ k := by
    apply Nat.le_of_not_gt
    intro tooHigh
    obtain ⟨g,_,_,vg,xg,_,_⟩ := edge_faces adj
    have oldPure : Strict s (s g) x := strict_above_bounded P r bounded tooHigh xg
    have xPure := (congrArg (fun b => Strict s b x) (pure g vg)).mp oldPure
    have eq := singleton x (decide_eq_true ⟨tooHigh,xPure⟩)
    exact (G.simple v₀).2 (eq ▸ adj)
  obtain ⟨L⟩ := link_exists (G := G) v₀
  have black : P.part v₀ = false := by
    cases partV : P.part v₀
    · rfl
    · have adj := L.adjacent 0
      have otherBlack : P.part (L.nbr 0) = false := by simp [P.cross _ _ adj,partV]
      have bound := adjacentLevel _ adj
      have step := level_step r (G.symmetric _ _ adj) otherBlack
      omega
  have peakCorner (g : Face G) (vg : v₀ ∈ g.val) :
      height P r (corner g) < height P r (center v₀) := by
    apply Nat.lt_of_not_ge
    intro reverse
    have enough : 6*level P r v₀ < height P r (corner g) := by
      have rem := height_mod P r (center v₀)
      simp [phase,black] at rem
      unfold level
      omega
    obtain ⟨n,_,_,vn,_⟩ := two_neighbors (List.mem_toFinset.mp g.property) vg
    have ng := (touch_ends vn).2
    have lower := corner_lower_level P r ng enough
    exact (Nat.not_lt_of_ge (adjacentLevel _ (touch_adj (List.mem_toFinset.mp g.property) vn)))
      (high.trans_le lower)
  have centerTop : CenterPeak P r v₀ := by
    refine ⟨peakCorner,fun x adj => ?_⟩
    have small := adjacentLevel x adj
    have rem := height_mod P r (center v₀)
    simp [phase,black] at rem
    unfold level at high small
    omega
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have eq := unique v₀ centerTop
  have layer : level P r v₀ = k+1 := by
    have small := adjacentLevel _ (L.adjacent 0)
    rcases level_step r (L.adjacent 0) black with h|h <;> omega
  have wBlack : P.part w = false := (congrArg (fun x => P.part x = false) eq).mp black
  have wLayer : level P r w = k+1 := (congrArg (fun x => level P r x = k+1) eq).mp layer
  have wStrict : k < level P r w ∧ Strict s (!s r) w :=
    (congrArg (fun x => k < level P r x ∧ Strict s (!s r) x) eq).mp ⟨high,pure⟩
  refine ⟨wBlack,wLayer,fun x => ?_⟩
  exact ⟨fun hit => (singleton x (decide_eq_true hit)).trans eq,
    fun h => (congrArg (fun x => k < level P r x ∧ Strict s (!s r) x) h).mpr wStrict⟩

#print axioms peak_rim_contact_at_common_third
#print axioms GuardedRelayResidual.no_same_third_bounded_without_high
#print axioms GuardedRelayResidual.same_third_bounded_unique_high_black_peak

end HeZhang.FacialMap.Sphere.Branch222
