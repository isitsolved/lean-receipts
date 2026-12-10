import HeZhangSphere.RelayNight222MiddleCaps
import HeZhangSphere.Takeover222CompleteUpperEntry

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private proper_pair from HeZhangSphere.FourClassification
open private equal_third_corner_unique from HeZhangSphere.Split222RelayBetweenCentered
open private third_outer_corner_neighbor from HeZhangSphere.RelayNight222MiddleCaps
open private uncrossed_walk_has_constant_shore from HeZhangSphere.RelayNight222MiddleCentered
open private cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace
open private recorded_step_above from HeZhangSphere.RelayNight222MiddleTrace
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry
open private StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal
open private relay_walk_one_crossing from HeZhangSphere.RelayNight222MiddleBetween
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem third_face_shares_high_white {u : Fin n} {q g : Face G}
    (third : Third P r q u) (ug : u ∈ g.val) :
    ∃ x ∈ q.val, x ∈ g.val ∧ P.part x = true ∧ height P r (corner g) < height P r (center x) := by
  obtain ⟨L⟩ := link_exists (G := G) u
  obtain ⟨i,iq⟩ := L.corners q third.incident
  obtain ⟨j,jg⟩ := L.corners g ug
  obtain ⟨l,il,jl⟩ := (by decide : ∀ i j : Fin 3, ∃ l, i ≠ l ∧ j ≠ l) i j
  have xq : L.nbr l ∈ q.val := iq ▸ (neighbor_on_corner L i l).mpr il
  have xg : L.nbr l ∈ g.val := jg ▸ (neighbor_on_corner L j l).mpr jl
  have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),third.black]
  have h := third.rise _ (iq ▸ (L.touches i l).mpr il)
  exact ⟨_,xq,xg,white,by rw [third.flat g ug]; exact h⟩

private theorem common_thirds_disjoint_on_nonroot_color
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {u v : Fin n} {q z g : Face G} (third : Third P r q u) (other : Third P r z v)
    (different : u ≠ v) (gColor : c g ≠ c r) (ug : u ∈ g.val) (vg : v ∈ g.val) : False := by
  obtain ⟨x,xq,xg,xw,xh⟩ := third_face_shares_high_white P r third ug
  obtain ⟨y,yz,yg,yw,yh⟩ := third_face_shares_high_white P r other vg
  have xy : x ≠ y := by
    intro eq
    have qz := around_distinct G c proper xq (eq.symm ▸ yz)
      ((third_base_color P r third c proper).trans (third_base_color P r other c proper).symm)
    exact different (equal_third_corner_unique P r third (qz.symm ▸ other))
  exact gColor (two_high_color P r c proper xg yg xy xw yw xh yh)

private theorem relay_walk_crosses_face_tag
    {c : Face G → ZMod 3} {i j : ZMod 3} {p t : Face G} {vs es}
    (walk : RelayWalk P r c i j p t vs es) {tag : Face G → Bool} (different : tag p ≠ tag t) :
    ∃ e ∈ es, tag (left G e) ≠ tag (right G e) := by
  apply Classical.byContradiction
  intro no
  exact different (uncrossed_walk_has_constant_shore P r walk tag
    (fun e mem => Classical.byContradiction (fun cross => no ⟨e,mem,cross⟩)))

private theorem third_known_low_face_of_port {v x : Fin n} {a b : Face G} {e : Edge G}
    (side : sides e = {a,b}) (off : v ∉ a.val) (atX : atVertex x e) (adj : x ∈ G.neighbors v)
    (different : b ≠ a) : v ∈ b.val :=
  other_corners_shared (G.symmetric _ _ adj) (endpoints_on_face atX (by simp [side])) off
    (endpoints_on_face atX (by simp [side])) different

private theorem peak_black_incident_selected {w : Fin n} (peak : CenterPeak P r w)
    (black : P.part w = false) {e : Edge G} (on : atVertex w e) : selected P r e := by
  obtain ⟨x,adj,_,edge⟩ := edge_at P r on
  have white : P.part x = true := by simp [P.cross _ _ adj,black]
  have lower := peak.2 x adj
  have wMod := height_mod P r (center w)
  have xMod := height_mod P r (center x)
  simp [phase,black] at wMod
  simp [phase,white] at xMod
  apply edge.mpr
  unfold level
  omega

/-- Crossing an original high-component boundary along the middle
walk exposes the actual local third port on that boundary. With
the first low corners included, the crossing uses the common arm. -/
private theorem GuardedRelayResidual.same_third_middle_boundary_port
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (wBlack : P.part w = false) (wLayer : level P r w = k+1)
    (withLow : Bool) :
    let D (g : Site G) := 6*k+2 < height P r g
    ∃ e ∈ cut.bt, ∃ a b : Face G, ∃ x : Fin n,
      sides e = {a,b} ∧ ¬selected P r e ∧
      height P r (corner a) = 6*(k+1) ∧ height P r (corner b) = 6*k ∧
      u ∈ b.val ∧ x ∈ a.val ∧ x ∈ G.neighbors u ∧ level P r x = k ∧
      (Via D (corner a) (corner p) ↔ withLow = false) ∧
      (Via D (corner a) (center w) ↔ withLow = true) := by
  classical
  let D (g : Site G) := 6*k+2 < height P r g
  let c := classColor (G := G) A B
  let outer (g : Face G) := Via D (corner g) (corner p)
  let low (g : Face G) := u ∈ g.val ∧ height P r (corner g) = 6*k
  let tag (g : Face G) := decide (outer g ∨ (withLow = true ∧ low g))
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  have wAboveU : level P r u < level P r w := by omega
  have wAboveV : level P r v < level P r w := by omega
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    unfold level at uk
    omega
  have vHeight : height P r (center v) = 6*k+2 := by
    have rem := height_mod P r (center v)
    simp [phase,other.black] at rem
    unfold level at vk
    omega
  obtain ⟨_,pt,pw,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uHeight.trans vHeight.symm).le uHeight.le
  have tw' : ¬Via D (corner t) (center w) := fun path => (Nat.not_lt_of_ge vHeight.le) (tw.mp path)
  have pHigh : D (corner p) := by
    obtain ⟨_,_,exit,_⟩ := first.arms
    simpa [D,uHeight] using (via_symm exit.2).1
  have tHigh : D (corner t) := by
    obtain ⟨_,_,exit,_⟩ := second.arms
    simpa [D,vHeight] using (via_symm exit.2).1
  have start : tag p = true := decide_eq_true (.inl ⟨pHigh,.refl⟩)
  have finish : tag t = false := by
    apply decide_eq_false
    rintro (route|⟨_,_,ht⟩)
    · exact pt (via_symm route)
    · change 6*k+2 < height P r (corner t) at tHigh
      omega
  have mismatch : tag p ≠ tag t := by rw [start,finish]; decide
  obtain ⟨e,mem,cross⟩ := relay_walk_crosses_face_tag P r cut.walkB mismatch
  have color {g : Face G} (on : g ∈ sides e) : c g ≠ c r := by
    rcases color_on_walk_edge P r cut.walkB mem on with h|h
    · change c g = 1 at h
      rw [h,root]
      decide
    · change c g = 2 at h
      rw [h,root]
      decide
  have notLow {g : Face G} (hi : 6*(k+1) ≤ height P r (corner g)) : ¬low g := by
    intro l
    have lo := l.2
    omega
  have noBothHigh (h : ∀ g ∈ sides e, 6*(k+1) ≤ height P r (corner g)) : False := by
    have l : left G e ∈ sides e := by simp [sides]
    have rs : right G e ∈ sides e := by simp [sides]
    have across := recorded_step_above P r (show (6*k+2)+2 < 6*(k+1) by omega)
      (rfl : sides e = {left G e,right G e}) h
    have equal : outer (left G e) ↔ outer (right G e) :=
      ⟨fun a => high_join (via_symm across) a,fun a => high_join across a⟩
    apply cross
    simp only [tag,notLow (h _ l),notLow (h _ rs),and_false,or_false]
    by_cases o : outer (left G e)
    · simp [o,equal.mp o]
    · have otherOut : ¬outer (right G e) := fun h => o (equal.mpr h)
      simp [o,otherOut]
  have baseOuterFalse {g : Face G} (low : height P r (corner g) = 6*k) : ¬outer g := fun h => by
    have := h.1
    dsimp [D] at this
    omega
  have twoSidesDistinct {a b : Face G} (side : sides e = {a,b}) : a ≠ b := by
    intro eq
    have ls : left G e ∈ sides e := by simp [sides]
    have rs : right G e ∈ sides e := by simp [sides]
    rw [side,eq] at ls rs
    simp at ls rs
    exact proper e (congrArg c (ls.trans rs.symm))
  have sameAt {a b : Face G} (side : sides e = {a,b}) : tag a ≠ tag b :=
    (cross_iff_slots (s := tag) side).mp cross
  obtain ⟨seedP,seedT,mP,mT,_,_,_,bands⟩ := source.ports
  have fromP {a b : Face G} {x : Fin n} (side : sides e = {a,b})
      (atX : atVertex x e) (adj : x ∈ G.neighbors u) (off : u ∉ a.val) (heightX : level P r x = k)
      (aHeight : height P r (corner a) = 6*(k+1)) :
      (outer a ∧ c a = c p) ∨ Via D (corner a) (center w) := by
    have xA := endpoints_on_face atX (show a ∈ sides e by simp [side])
    cases mP with
    | @third u w p seedP L i j l ij il jl th xP uP path arm =>
      rcases third_outer_corner_neighbor P r L ij il jl th xP uP arm uk (by omega) xA off adj heightX
        (by omega) with ⟨eq,_⟩|⟨_,route⟩
      · exact .inl ⟨strand_above P r (eq.symm ▸ path) (by omega),
          eq ▸ (path.endpoint P r c proper).1.symm⟩
      · exact .inr route
    | twoThirds two _ _ _ _ _ _ _ =>
      have white := P.cross _ _ two.across
      simp [third.black,two.fan.1] at white
  rcases bands e mem with early|late|bridge
  · rcases early with localPort|arm|arm
    · cases localPort with
      | @third a b x side new atX adj off _ _ same base _ top =>
        have base := base.trans (congrArg (fun j => 6*j) uk)
        have tip := (top ⟨none,unique,wAboveU⟩).trans (congrArg (fun j => 6*(j+1)) uk)
        have atU := third_known_low_face_of_port side off atX adj (twoSidesDistinct side).symm
        have aLow := notLow tip.ge
        have bOuter := baseOuterFalse base
        have bLow : low b := ⟨atU,base⟩
        have diff := sameAt side
        have relation : outer a ↔ withLow = false := by
          cases switch : withLow <;> simp [tag,switch,aLow,bLow,bOuter] at diff ⊢
          · exact diff
          · exact diff
        have split := fromP side atX adj off (same.trans uk) tip
        have common : Via D (corner a) (center w) ↔ withLow = true := by
          constructor
          · intro wPath
            cases flag : withLow
            · exact (pw (high_join (via_symm (relation.mpr flag)) wPath)).elim
            · rfl
          · intro flag
            exact split.resolve_left (fun a => by simpa [flag] using relation.mp a.1)
        exact ⟨e,mem,a,b,x,side,new,tip,base,atU,endpoints_on_face atX (by simp [side]),adj,
          same.trans uk,relation,common⟩
      | twoThirds _ _ _ _ _ _ white _ _ _ => simp [third.black] at white
      | selectedAtBase atU _ _ base =>
        apply False.elim
        let l := left G e
        let h := right G e
        have ls : l ∈ sides e := by simp [l,sides]
        have hs : h ∈ sides e := by simp [h,sides]
        have lowAt {g : Face G} (on : g ∈ sides e) : low g :=
          ⟨endpoints_on_face atU on,(base g on).trans (congrArg (fun j => 6*j) uk)⟩
        have lLow : low (left G e) := lowAt ls
        have rLow : low (right G e) := lowAt hs
        have lOut : ¬outer (left G e) := baseOuterFalse lLow.2
        have rOut : ¬outer (right G e) := baseOuterFalse rLow.2
        exact cross (by simp [tag,lLow,rLow,lOut,rOut])
    · exact (noBothHigh (fun g on => by simpa [uk] using arm.height_bound P r on)).elim
    · exact (noBothHigh (fun g on => by simpa [uk] using arm.height_bound P r on)).elim
  · rcases late with localPort|arm|arm
    · cases localPort with
      | @third a b x side new atX adj off _ _ same base _ top =>
        have base := base.trans (congrArg (fun j => 6*j) vk)
        have tip := (top ⟨none,unique,wAboveV⟩).trans (congrArg (fun j => 6*(j+1)) vk)
        have atV := third_known_low_face_of_port side off atX adj (twoSidesDistinct side).symm
        have aLow := notLow tip.ge
        have bLow : ¬low b := fun lb =>
          common_thirds_disjoint_on_nonroot_color P r proper third other different (color (by simp [side])) lb.1 atV
        have bOuter := baseOuterFalse base
        have aOuter : ¬outer a := by
          intro route
          cases mT with
          | @third v w t seedT L i j l ij il jl th xT vT path arm =>
            have wHigh : k < level P r w := wLayer.symm ▸ Nat.lt_succ_self k
            rcases third_outer_corner_neighbor P r L ij il jl th xT vT arm vk wHigh
                (endpoints_on_face atX (by simp [side])) off adj (same.trans vk) route.1
                with ⟨eq,_⟩|⟨_,common⟩
            · exact pt (high_join (via_symm route) (strand_above P r (eq.symm ▸ path) route.1))
            · exact pw (high_join (via_symm route) common)
          | twoThirds two _ _ _ _ _ _ _ =>
            have white := P.cross _ _ two.across
            simp [other.black,two.fan.1] at white
        exact ((sameAt side) (by simp [tag,aOuter,bOuter,aLow,bLow])).elim
      | twoThirds _ _ _ _ _ _ white _ _ _ => simp [other.black] at white
      | selectedAtBase atV _ _ base =>
        apply False.elim
        let l := left G e
        let h := right G e
        have ls : l ∈ sides e := by simp [l,sides]
        have hs : h ∈ sides e := by simp [h,sides]
        have noLow {g : Face G} (on : g ∈ sides e) : ¬low g := fun lb =>
          common_thirds_disjoint_on_nonroot_color P r proper third other different (color on) lb.1
            (endpoints_on_face atV on)
        have baseAt {g : Face G} (on : g ∈ sides e) : ¬outer g :=
          baseOuterFalse ((base _ on).trans (congrArg (fun j => 6*j) vk))
        have lLow : ¬ low (left G e) := noLow ls
        have rLow : ¬ low (right G e) := noLow hs
        have lOut : ¬ outer (left G e) := baseAt ls
        have rOut : ¬ outer (right G e) := baseAt hs
        exact cross (by simp [tag,lLow,rLow,lOut,rOut])
    · exact (noBothHigh (fun g on => by simpa [vk] using arm.height_bound P r on)).elim
    · exact (noBothHigh (fun g on => by simpa [vk] using arm.height_bound P r on)).elim
  · have old : selected P r e := by
      apply Classical.byContradiction
      intro new
      exact new (peak_black_incident_selected P r first.fractional wBlack (bridge.2 new))
    have layer := bridge_old_layer P r first.fractional old bridge.1
    apply False.elim
    apply noBothHigh
    intro g on
    have eq := selected_at_height P r old on
    change height P r (corner g) = 6*oldEdgeLayer P r e at eq
    omega

private theorem high_shared_corner_at_next_black_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t a : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {k : ℕ} (uHeight : height P r (center u) = 6*k+2) (vHeight : height P r (center v) = 6*k+2)
    (wBlack : P.part w = false) (wLayer : level P r w = k+1)
    (aHeight : height P r (corner a) = 6*(k+1))
    (path : Via (fun z => 6*k+2 < height P r z) (corner a) (center w)) : w ∈ a.val := by
  let H := 6*k+2
  let D (x : Site G) := H < height P r x
  have order := (uHeight.trans vHeight.symm).le
  obtain ⟨_,_,pw,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different order uHeight.le
  have noTW : ¬Via D (corner t) (center w) := fun path => (Nat.not_lt_of_ge vHeight.le) (tw.mp path)
  have wHeight : height P r (center w) = 6*(k+1)+2 := by
    have md := height_mod P r (center w)
    simp [phase,wBlack] at md
    unfold level at wLayer
    omega
  have maximum {x : Site G} (join : Via D x (center w)) : height P r x ≤ height P r (center w) := by
    apply Nat.le_of_not_gt
    intro larger
    let T := height P r (center w)
    have clear : H ≤ T := by dsimp [H,T]; omega
    obtain ⟨cover,_,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
      first second different order (show height P r (center u) ≤ T by omega)
    have weaken {a b : Site G} (ride : Via (fun y => T < height P r y) a b) : Via D a b :=
      ⟨clear.trans_lt ride.1,ride.2.mono (fun _ _ step =>
        ⟨step.1,clear.trans_lt step.2.1,clear.trans_lt step.2.2⟩)⟩
    rcases cover x larger with toP|toT|toW
    · exact pw (high_join (via_symm (weaken toP)) join)
    · exact noTW (high_join (via_symm (weaken toT)) join)
    · exact (Nat.lt_irrefl T) (via_symm toW).1
  have ar := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
    a (fun eq => by rw [eq,root_height] at aHeight; omega)
    (fun eq => pw (eq ▸ path)) (fun eq => noTW (eq ▸ path))
  have pos : 0 < (highs P r a false).length := by
    have counts := (caps P r a).1
    unfold arity at ar
    omega
  obtain ⟨b,mem⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨ba,black,higher⟩ := (high_mem P r).mp mem
  have bD : D (center b) := by dsimp [D,H]; omega
  have bPath : Via D (center b) (center w) := ⟨bD,path.2.head ⟨Spoke.back ba,bD,path.1⟩⟩
  have bHeight : height P r (center b) = height P r (center w) := by
    have bd := height_of_radius P r ba
    simp [phase,black] at bd
    have upto := maximum bPath
    omega
  have higherLimit {x : Site G} (step : Spoke x (center b)) : height P r x ≤ height P r (center b) := by
    apply Nat.le_of_not_gt
    intro up
    have xd := bD.trans up
    exact (Nat.not_lt_of_ge (maximum ⟨xd,bPath.2.head ⟨step,xd,bD⟩⟩)) (bHeight ▸ up)
  have peak : CenterPeak P r b := by
    refine ⟨fun g bg => lt_of_le_of_ne (higherLimit (.out bg)) (radial_ne P r bg).symm,?_⟩
    intro y adj
    have yh := higherLimit (.across (G.symmetric _ _ adj))
    have white : P.part y = true := by simp [P.cross _ _ adj,black]
    have ym := height_mod P r (center y)
    simp [phase,white] at ym
    omega
  exact ((mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2 b peak) ▸ ba

/-- The two actual early local additions join the outer and common
port corners to the two different low corners at the early third. -/
private theorem GuardedRelayResidual.strict_first_third_of_outer_and_common
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (wBlack : P.part w = false) (wLayer : level P r w = k+1)
    (pHeight : height P r (corner p) = 6*(k+1))
    (pSide : cut.bond.shore p = !cut.bond.shore r) (wSide : Strict cut.bond.shore (!cut.bond.shore r) w) :
    Strict cut.bond.shore (!cut.bond.shore r) u := by
  let s := cut.bond.shore
  let D (x : Site G) := 6*k+2 < height P r x
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have root : c r = 0 := by simp [c,classColor,ra]
  have qColor : c q = 0 := (third_base_color P r third c proper).trans root
  obtain ⟨seedP,seedT,portP,_,entryP,_,middle,_⟩ := source.ports
  obtain ⟨_,_,_,_,planP,_,_,_,_,_,_,_,_,_⟩ := middle.traced
  have heightSeed := portP.seed_height P r proper (fun eq => (by decide : (1 : ZMod 3) ≠ 0)
    (pColor.symm.trans (eq.trans root))) none
  have seedP_eq := (StrandSlots.corner_height P r planP).2 (by
    have h : height P r (corner seedP) = 6*(level P r u+1) := heightSeed
    omega)
  obtain ⟨b₀,e₀,e₀Mem,e₀Sides,e₀New,_,slot,_⟩ := entryP
  have qEq := Option.some.inj (slot.symm.trans (source.terminalA q third))
  have qSide : s q = !s r := by
    have live := cut.added_edge_load_one P r e₀New (.inl e₀Mem)
    have ea : sides e₀ = {q,p} := by simpa [qEq,seedP_eq] using e₀Sides
    exact cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
      (show p ∈ sides e₀ by simp [ea]) pSide q (by simp [ea])
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    unfold level at uk
    omega
  have vHeight : height P r (center v) = 6*k+2 := by
    have rem := height_mod P r (center v)
    simp [phase,other.black] at rem
    unfold level at vk
    omega
  obtain ⟨_,_,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uHeight.trans vHeight.symm).le uHeight.le
  obtain ⟨e,eMem,a,b,x,side,new,ah,bh,ub,xa,adj,xk,toP,_⟩ :=
    cut.same_third_middle_boundary_port P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source third other uk vk wBlack wLayer false
  obtain ⟨f,fMem,g,d,y,side',new',gh,dh,ud,yg,adj',yk,noP,toW⟩ :=
    cut.same_third_middle_boundary_port P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source third other uk vk wBlack wLayer true
  have notU {a : Face G} (h : height P r (corner a) = 6*(k+1)) : u ∉ a.val := fun on => by
    have flat := (third.flat a on).trans (Third.corner_height_eq_layer P r third)
    omega
  have shapes : a = p ∧ c g ≠ c p := by
    cases portP with
    | @third u w p seedP L i j l ij il jl th xP uP path arm =>
      have noCommonA : ¬Via D (corner a) (center w) :=
        fun bad => pw (high_join (via_symm (toP.mpr rfl)) bad)
      have aData := (third_outer_corner_neighbor P r L ij il jl th xP uP arm uk (by omega) xa
        (notU ah) adj xk (by omega)).resolve_right (fun h => noCommonA h.2)
      have noOuterG : ¬Via D (corner g) (corner p) := fun bad => by simpa using noP.mp bad
      have yData := (third_outer_corner_neighbor P r L ij il jl th xP uP arm uk (by omega) yg
        (notU gh) adj' yk (by omega)).resolve_left (fun h => noOuterG (strand_above P r (h.1.symm ▸ path) (by omega)))
      have gColor : c g = c (L.face l) := by
        rw [yData.1] at yg
        exact tip_color L c proper yg (notU gh)
      have seedColor : c seedP = c (L.face j) := tip_color L c proper xP uP
      have neq : c (L.face l) ≠ c (L.face j) := fun e =>
        jl (L.faces (around_distinct G c proper (L.incident j) (L.incident l) e.symm))
      refine ⟨aData.1.trans seedP_eq,?_⟩
      intro eq
      exact neq (gColor.symm.trans (eq.trans ((congrArg c seedP_eq).symm.trans seedColor)))
    | twoThirds two _ _ _ _ _ _ _ =>
      have uw := P.cross _ _ two.across
      simp [third.black,two.fan.1] at uw
  have vgb : w ∈ g.val := high_shared_corner_at_next_black_peak P r part ac bc cc qa qb qc ra sq none
    different pb tc first second uHeight vHeight wBlack wLayer gh (toW.mpr rfl)
  have gSide := wSide g vgb
  have aSide : s a = !s r := by simpa only [shapes.1] using pSide
  have live := cut.added_edge_load_one P r new (.inr (.inl eMem))
  have live' := cut.added_edge_load_one P r new' (.inr (.inl fMem))
  have bSide := cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
    (show a ∈ sides e by simp [side]) aSide b (by simp [side])
  have dSide := cut.bond.nonroot_faces_of_live_edge P r (by rw [live']; norm_num)
    (show g ∈ sides f by simp [side']) gSide d (by simp [side'])
  have bPair := color_on_walk_edge P r cut.walkB eMem (show b ∈ sides e by simp [side])
  have dPair := color_on_walk_edge P r cut.walkB fMem (show d ∈ sides f by simp [side'])
  have gPair := color_on_walk_edge P r cut.walkB fMem (show g ∈ sides f by simp [side'])
  have gColor : c g = 2 := gPair.resolve_left (fun h => shapes.2 (h.trans pColor.symm))
  have differentAB : a ≠ b := by intro eq; rw [eq] at ah; omega
  have differentGD : g ≠ d := by intro eq; rw [eq] at gh; omega
  have distinctAB := proper_pair c proper (adjacent_of_pair differentAB side)
  have distinctGD := proper_pair c proper (adjacent_of_pair differentGD side')
  have bColor : c b = 2 := bPair.resolve_left
    (fun h => distinctAB ((congrArg c shapes.1).trans (pColor.trans h.symm)))
  have dColor : c d = 1 := dPair.resolve_right (fun h => distinctGD (gColor.trans h.symm))
  have qb : q ≠ b := fun eq => (by decide : (0 : ZMod 3) ≠ 2) (qColor.symm.trans ((congrArg c eq).trans bColor))
  have qd : q ≠ d := fun eq => (by decide : (0 : ZMod 3) ≠ 1) (qColor.symm.trans ((congrArg c eq).trans dColor))
  have bd : b ≠ d := fun eq => (by decide : (2 : ZMod 3) ≠ 1) (bColor.symm.trans ((congrArg c eq).trans dColor))
  intro x ux
  rcases triangle_faces third.incident ub ud qb qd bd ux with rfl|rfl|rfl
  · exact qSide
  · exact bSide
  · exact dSide

/-- All same-band first-layer omissions at two black third saddles
with an outer source crossing are impossible on the actual candidate. -/
theorem GuardedRelayResidual.no_same_third_first_outer_source_cut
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
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (third : Third P r q u) (other : Third P r z v)
    (uk : level P r u = cut.bond.firstLayer) (vk : level P r v = cut.bond.firstLayer)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  obtain ⟨atU,atV⟩ := cut.same_third_port_values_of_outer_source P r part ac bc cc ra sq different
    source third other uk vk fromSource aOld aCross aLayer
  have bounded := (RelayBond.bounded_or_crosses_next P r cut.bond).resolve_right (by
    rintro ⟨e,cross,old,layer⟩
    exact cut.same_third_no_next_crossing_from_anchors P r part ac bc cc ra pb tc first source record
      startP startT starts third other uk vk atU atV none old cross layer)
  obtain ⟨wBlack,wLayer,wUnique⟩ := cut.same_third_bounded_unique_high_black_peak P r part ac bc cc qa qb qc
    ra sq none sep noThree different pb tc first second source third other uk vk atU atV bounded
  have wPure := (wUnique w).mpr rfl
  have pin := (cut.bounded_same_third_first_width_detail P r part ac bc cc qa qb qc ra sq none different pb tc
    first second source third other uk.symm vk.symm bounded).2
  let high (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  have zero : boundaryLength (G := G) high = 0 := by
    apply pin
    by_cases hit : ∃ e ∈ cut.ab, selected P r e ∧ oldEdgeLayer P r e = k ∧
        s (left G e) ≠ s (right G e)
    · right
      obtain ⟨e,on,old,layer,cross⟩ := hit
      have pSide : s p = !s r := by
        have ne := relay_walk_one_crossing P r cut.walkA
          (cut.walkA.edge_nodup P r _ 0 1 cut.simpleA) s on cross (fun d mem border => by
            have selectedD := (relay_crossing P cut.loads cut.bond.flat d border).mpr (.inl mem)
            have atLeast := cut.bond.first d border selectedD
            have atMost := bounded d border
            have same : oldEdgeLayer P r d = k := by unfold oldEdgeLayer at *; omega
            exact source.onceA d mem selectedD e on old (same.trans layer.symm))
        exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ ne
      have pHigh : height P r (corner p) = 6*(k+1) := by
        obtain ⟨g,gh,strand⟩ := first.integerArm
        have gh' : height P r (corner g) = 6*(k+1) :=
          gh.trans (congrArg (fun j => 6*(j+1)) uk)
        have hp := (via_symm (strand_above P r strand
          (show 6*(k+1)-1 < height P r (corner g) by omega))).1
        change 6*(k+1)-1 < height P r (corner p) at hp
        have mod := height_mod P r (corner p)
        simp only [phase] at mod
        apply Nat.le_antisymm ?_ (by omega)
        apply Nat.le_of_not_gt
        intro counter
        have deep : 6*(k+2) ≤ height P r (corner p) := by omega
        exact cut.no_deep_bounded_same_third_first_cut P r part ac bc cc qa qb qc ra sq none noThree different
          pb tc first second source third other uk.symm vk.symm bounded first.integer deep pSide
      refine ⟨u,third.black,uk,?_ ,?_⟩
      · exact cut.strict_first_third_of_outer_and_common P r part ac bc cc qa qb qc ra sq none different pb tc
          first second source third other uk vk wBlack wLayer pHigh pSide wPure.2
      · intro g ug
        exact (third.flat g ug).trans ((Third.corner_height_eq_layer P r third).trans
          (congrArg (fun j => 6*j) uk))
    · left
      intro e on old layer
      apply Classical.byContradiction
      intro cross
      exact hit ⟨e,on,old,layer,cross⟩
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have out : high x = false := by
    apply decide_eq_false
    intro pure
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (pure.2 r xr)
  have positive := at_least_three_crossings (G := G) high ⟨w,decide_eq_true wPure⟩ ⟨x,out⟩
  omega

#print axioms GuardedRelayResidual.same_third_middle_boundary_port
#print axioms GuardedRelayResidual.no_same_third_first_outer_source_cut

end HeZhang.FacialMap.Sphere.Branch222
