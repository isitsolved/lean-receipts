import HeZhangSphere.RelayNight222MiddleWaypoints
import HeZhangSphere.RelayNight222MiddleFloorWidth

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private proper_pair from HeZhangSphere.FourClassification
open private third_outer_corner_neighbor from HeZhangSphere.RelayNight222MiddleCaps
open private relay_walk_crosses_face_tag third_known_low_face_of_port
  from HeZhangSphere.RelayNight222MiddleWaypoints
open private cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace
open private recorded_step_above from HeZhangSphere.RelayNight222MiddleTrace
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Crossing an original high-component boundary along the middle
walk exposes the actual local third port on that boundary. With
the first low corners included, the crossing uses the common arm. -/
private theorem GuardedRelayResidual.first_third_middle_boundary_port
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) {k : ℕ} (uk : level P r u = k)
    (later : k < level P r v ∨ level P r v = k ∧ P.part v = true)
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
  have layerOrder : level P r u ≤ level P r v :=
    uk.trans_le (later.elim Nat.le_of_lt (fun h => h.1.symm.le))
  have wBound : k < level P r w := uk.symm.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different layerOrder).1)
  have wAboveU : level P r u < level P r w := uk.trans_lt wBound
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    unfold level at uk
    omega
  have vHigh : 6*k+2 < height P r (center v) := by
    rcases later with order|⟨same,white⟩
    · unfold level at order
      omega
    · have md := height_mod P r (center v)
      simp [phase,white] at md
      unfold level at same
      omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uHeight.trans_le vHigh.le) uHeight.le
  have pHigh : D (corner p) := by
    obtain ⟨_,_,exit,_⟩ := first.arms
    simpa [D,uHeight] using (via_symm exit.2).1
  have tHigh : D (corner t) := by
    obtain ⟨_,_,exit,_⟩ := second.arms
    exact vHigh.trans (via_symm exit.2).1
  have start : tag p = true := decide_eq_true (.inl ⟨pHigh,.refl⟩)
  have finish : tag t = false := by
    apply decide_eq_false
    rintro (route|⟨_,_,ht⟩)
    · exact pt (via_symm route)
    · change 6*k+2 < height P r (corner t) at tHigh
      omega
  have mismatch : tag p ≠ tag t := by rw [start,finish]; decide
  obtain ⟨e,mem,cross⟩ := relay_walk_crosses_face_tag P r cut.walkB mismatch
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
  obtain ⟨seedP,_,mP,_,_,_,_,bands⟩ := source.ports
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
  · have lateSide : ∀ g ∈ sides e, 6*(k+1) ≤ height P r (corner g) := by
      intro g on
      have order : k ≤ level P r v := later.elim Nat.le_of_lt (fun h => h.1.symm.le)
      rcases late with port|arm|arm
      · cases port with
        | @third a b x side _ _ _ _ black _ _ base tip _ =>
          have vLater : k < level P r v :=
            later.resolve_right (fun h => Bool.noConfusion (black.symm.trans h.2))
          have heightA : 6*level P r v ≤ height P r (corner a) :=
            tip.elim (fun h => h.ge) (fun h => by omega)
          rw [side,Finset.mem_insert,Finset.mem_singleton] at on
          rcases on with rfl|rfl <;> omega
        | @twoThirds a b x side _ _ _ _ _ _ _ ah bh =>
          rw [side,Finset.mem_insert,Finset.mem_singleton] at on
          rcases on with rfl|rfl <;> omega
        | selectedAtBase _ black _ base =>
          have vLater : k < level P r v :=
            later.resolve_right (fun h => Bool.noConfusion (black.symm.trans h.2))
          have h := base g on
          omega
      · have h := arm.height_bound P r on
        omega
      · have h := arm.height_bound P r on
        omega
    exact (noBothHigh lateSide).elim
  · apply False.elim
    apply noBothHigh
    intro g on
    by_cases old : selected P r e
    · have layer := bridge_old_layer P r first.fractional old bridge.1
      have eq := selected_at_height P r old on
      change height P r (corner g) = 6*oldEdgeLayer P r e at eq
      omega
    · have wg := endpoints_on_face (bridge.2 old) on
      have rad := height_of_radius P r wg
      have mod := height_mod P r (center w)
      unfold level at wBound
      cases col : P.part w <;> simp [phase,col] at rad mod <;> omega

/-- The two actual early local additions join the outer and common
port corners to the two different low corners at the early third. -/
theorem GuardedRelayResidual.strict_first_third_with_upper_shore
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) {k : ℕ} (uk : level P r u = k)
    (later : k < level P r v ∨ level P r v = k ∧ P.part v = true)
    (highSide : ∀ g : Face G, 6*k < height P r (corner g) → cut.bond.shore g = !cut.bond.shore r) :
    Strict cut.bond.shore (!cut.bond.shore r) u := by
  let s := cut.bond.shore
  let D (x : Site G) := 6*k+2 < height P r x
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have root : c r = 0 := by simp [c,classColor,ra]
  have qColor : c q = 0 := (third_base_color P r third c proper).trans root
  obtain ⟨seedP,_,portP,_,entryP,_,_,_⟩ := source.ports
  have seedHeight := portP.seed_height P r proper (fun eq => (by decide : (1 : ZMod 3) ≠ 0)
    (pColor.symm.trans (eq.trans root))) none
  have seedOpp : s seedP = !s r := highSide _ (by omega)
  obtain ⟨b₀,e₀,e₀Mem,e₀Sides,e₀New,_,slot,_⟩ := entryP
  have qEq := Option.some.inj (slot.symm.trans (source.terminalA q third))
  have qSide : s q = !s r := by
    have live := cut.added_edge_load_one P r e₀New (.inl e₀Mem)
    have ea : sides e₀ = {q,seedP} := by simpa [qEq] using e₀Sides
    exact cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
      (show seedP ∈ sides e₀ by simp [ea]) seedOpp q (by simp [ea])
  have layerOrder : level P r u ≤ level P r v :=
    uk.trans_le (later.elim Nat.le_of_lt (fun h => h.1.symm.le))
  have wBound : k < level P r w := uk.symm.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different layerOrder).1)
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    unfold level at uk
    omega
  have ordered : height P r (center u) ≤ height P r (center v) := by
    rcases later with order|⟨same,white⟩
    · unfold level at uk order
      omega
    · have mod := height_mod P r (center v)
      simp [phase,white] at mod
      unfold level at same
      omega
  obtain ⟨_,_,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered uHeight.le
  obtain ⟨e,eMem,a,b,x,side,new,ah,bh,ub,xa,adj,xk,toP,_⟩ :=
    cut.first_third_middle_boundary_port P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source third uk later false
  obtain ⟨f,fMem,g,d,y,side',new',gh,dh,ud,yg,adj',yk,noP,toW⟩ :=
    cut.first_third_middle_boundary_port P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source third uk later true
  have notU {a : Face G} (h : height P r (corner a) = 6*(k+1)) : u ∉ a.val := fun on => by
    have flat := (third.flat a on).trans (Third.corner_height_eq_layer P r third)
    omega
  have shapes : c a = c p ∧ c g ≠ c p := by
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
      have sp : c seedP = c p := (path.endpoint P r c proper).1.symm
      refine ⟨(congrArg c aData.1).trans sp,?_⟩
      intro eq
      exact neq (gColor.symm.trans (eq.trans (sp.symm.trans seedColor)))
    | twoThirds two _ _ _ _ _ _ _ =>
      have uw := P.cross _ _ two.across
      simp [third.black,two.fan.1] at uw
  have gSide : s g = !s r := highSide _ (by omega)
  have aSide : s a = !s r := highSide _ (by omega)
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
    (fun h => distinctAB (shapes.1.trans (pColor.trans h.symm)))
  have dColor : c d = 1 := dPair.resolve_right (fun h => distinctGD (gColor.trans h.symm))
  have qb : q ≠ b := fun eq => (by decide : (0 : ZMod 3) ≠ 2) (qColor.symm.trans ((congrArg c eq).trans bColor))
  have qd : q ≠ d := fun eq => (by decide : (0 : ZMod 3) ≠ 1) (qColor.symm.trans ((congrArg c eq).trans dColor))
  have bd : b ≠ d := fun eq => (by decide : (2 : ZMod 3) ≠ 1) (bColor.symm.trans ((congrArg c eq).trans dColor))
  intro x ux
  rcases triangle_faces third.incident ub ud qb qd bd ux with rfl|rfl|rfl
  · exact qSide
  · exact bSide
  · exact dSide

#print axioms GuardedRelayResidual.first_third_middle_boundary_port
#print axioms GuardedRelayResidual.strict_first_third_with_upper_shore

end HeZhang.FacialMap.Sphere.Branch222
