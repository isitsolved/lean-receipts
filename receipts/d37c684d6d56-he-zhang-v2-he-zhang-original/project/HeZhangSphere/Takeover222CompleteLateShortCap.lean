import HeZhangSphere.Takeover222CompleteLateCapCut

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private StrandSlots.corner_height cap_rim_only_one_white isolated_high_corner from HeZhangSphere.Takeover222CompleteOuterTerminal
open private radial_corner_at_other_side from HeZhangSphere.RelayNight222MiddlePortRim
open private peak_corner_levels from HeZhangSphere.Branch330FractionalBondsRollback
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem ordinary_addition_at_late_cap {L : ℕ} {dest : Site G} {e : Edge G}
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

private theorem named_start_has_edge
    {c : Face G → ZMod 3} {i j : ZMod 3} {a b : Face G} {vs es}
    (path : RelayWalk P r c i j a b vs es) (ne : a ≠ b) :
    ∃ e ∈ es, a ∈ sides e := by
  cases path with
  | nil => exact (ne rfl).elim
  | @cons a y b vs es e ends _ _ => exact ⟨e,List.mem_cons_self,by simp [ends]⟩

/-- At an adjacent late third cap, the actual source and middle
walks enter through the same white rim vertex. -/
theorem GuardedRelayResidual.late_third_cap_rim
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (second : MixedExit P r v t w) (black : P.part v = false) (wOff : w ∉ t.val)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (tSide : cut.bond.shore t = !cut.bond.shore r)
    (heightT : height P r (corner t) = 6*(cut.bond.firstLayer+1)) :
    ∃ x ∈ t.val, P.part x = true ∧ x ∈ G.neighbors v ∧ cut.F x = cut.F v ∧
      (∀ y ∈ t.val, y ≠ x → cut.F y = cut.F x+1) ∧
      ∃ g : Face G, v ∈ g.val ∧ x ∈ g.val ∧ cut.bond.shore g = !cut.bond.shore r ∧ classColor A B g = 1 := by
  let c := classColor (G := G) A B
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  have tColor : c t = 2 := (main_class_C_iff part).mpr tc
  have pColor : c p = 1 := (main_class_B_iff part).mpr pb
  have tp : t ≠ p := fun eq => (by decide : (2 : ZMod 3) ≠ 1) (tColor.symm.trans ((congrArg c eq).trans pColor))
  have diff : c t ≠ c r := by rw [tColor,root]; decide
  have tr : t ≠ r := fun eq => diff (congrArg c eq)
  have centerLevel (x : Fin n) (xt : x ∈ t.val) : level P r x = k := by
    have eq := peak_corner_levels P r tr second.integer x xt
    omega
  have fresh {e : Edge G} (ts : t ∈ sides e) : ¬selected P r e := by
    obtain ⟨a,b⟩ := side_contains ts
    simp [selected,centerLevel _ a,centerLevel _ b]
  obtain ⟨seedP,seedT,_,port,_,_,caps⟩ := source.ports
  obtain ⟨_,_,_,_,_,plan,_,_,_,_,_,_,_,tag⟩ := caps.1.traced
  have seedHeight := port.seed_height P r proper diff none
  have seedEq := (StrandSlots.corner_height P r plan).2 (by omega : height P r (corner seedT) = height P r (corner t))
  subst seedT
  cases port with
  | @third v w t seed L i a d ia id ad third xOn vOff route shared =>
    let x := L.nbr a
    have xWhite : P.part x = true := by simp [x,P.cross _ _ (L.adjacent a),third.black]
    have vx : x ∈ G.neighbors v := L.adjacent a
    have xValue := cut.third_root_spoke_flat P r part ac bc cc ra third vx ((centerLevel x xOn).trans late)
    have xSame {y : Fin n} (vy : y ∈ G.neighbors v) (yt : y ∈ t.val) : y = x := by
      obtain ⟨j,jy⟩ := L.neighbors y vy
      have co := (tip_color L c proper (jy.symm ▸ yt) vOff).symm.trans (tip_color L c proper xOn vOff)
      have eq := L.faces (around_distinct G c proper (L.incident j) (L.incident a) co)
      exact jy.symm.trans (congrArg L.nbr eq)
    have middleAt {e : Edge G} (ts : t ∈ sides e) (eB : e ∈ cut.bt) :
        atVertex x e ∧ ∃ g, sides e = {t,g} ∧ v ∈ g.val ∧ c g = 1 := by
      have new := fresh ts
      rcases (tag e eB).2 with (earlyPort|latePort)|⟨outer,_⟩|⟨_,terminal⟩|inner|⟨bridge,_⟩
      · have le := earlyPort.height_bound P r t ts
        omega
      · cases latePort with
        | @third a₀ b₀ y ends _ on vy _ _ _ _ base hi _ =>
          have ta : t = a₀ := by
            rw [ends,Finset.mem_insert,Finset.mem_singleton] at ts
            exact ts.resolve_right (fun eq => by rw [←eq] at base; omega)
          have yOn := endpoints_on_face on ts
          have same := xSame vy yOn
          have atX : atVertex x e := same ▸ on
          have lowY : x ∈ b₀.val := endpoints_on_face atX (by simp [ends])
          have tb : t ≠ b₀ := fun eq => by rw [←eq] at base; omega
          have bv := other_corners_shared (G.symmetric _ _ vx) xOn vOff lowY tb.symm
          have bc : c b₀ = 1 := by
            rcases color_on_walk_edge P r cut.walkB eB (show b₀ ∈ sides e by simp [ends]) with one|two
            · exact one
            · have lr := side_contains (show b₀ ∈ sides e by simp [ends])
              have lt := side_contains ts
              exact (tb (around_distinct G c proper lt.1 lr.1 (tColor.trans two.symm))).elim
          exact ⟨atX,b₀,by simpa [ta] using ends,bv,bc⟩
        | twoThirds _ _ _ _ _ _ vWhite _ _ _ => simp [third.black] at vWhite
        | selectedAtBase _ _ old _ => exact (new old).elim
      · have dest := (ordinary_addition_at_late_cap P r outer new ts tr second.integer).1
        exact (tp (Site.corner.inj dest.symm)).elim
      · obtain ⟨_,_,path⟩ := terminal new ts
        exact (lt_irrefl _ (path.rise P r)).elim
      · have bad := (ordinary_addition_at_late_cap P r inner new ts tr second.integer).1
        contradiction
      · exact (wOff (endpoints_on_face (bridge.2 new) ts)).elim
    have allAt {e : Edge G} (ts : t ∈ sides e) (member : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) :
        atVertex x e := by
      have new := fresh ts
      rcases member with eA|eB|eC
      · rcases color_on_walk_edge P r cut.walkA eA ts with zero|one
        · exact ((by decide : (2 : ZMod 3) ≠ 0) (tColor.symm.trans zero)).elim
        · exact ((by decide : (2 : ZMod 3) ≠ 1) (tColor.symm.trans one)).elim
      · exact (middleAt ts eB).1
      · rcases source.outerC e eC with low|⟨_,vWhite|⟨y,vy,on⟩,_⟩|arm
        · have le := low t ts
          omega
        · simp [third.black] at vWhite
        · exact (xSame vy (endpoints_on_face on ts)) ▸ on
        · have bound := (ordinary_addition_at_late_cap P r arm new ts tr second.integer).2
          omega
    have only (e : Edge G) (ts : t ∈ sides e) (off : ¬atVertex x e) : load P cut.F e = 0 := by
      have none : ¬(e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) := fun member => off (allAt ts member)
      have loadEq := cut.loads e
      unfold initial at loadEq
      rw [height_load,if_neg (fresh ts)] at loadEq
      exact (by
        push_neg at none
        simpa [toggle,none.1,none.2.1,none.2.2] using loadEq)
    have rim := cap_rim_only_one_white P xOn xWhite only (cut.unit t)
    refine ⟨x,xOn,xWhite,vx,xValue.symm,rim,?_⟩
    obtain ⟨e,eRev,ts⟩ := named_start_has_edge P r (cut.walkB.reverse P r) tp
    have eB := List.mem_reverse.mp eRev
    obtain ⟨atX,g,ends,vg,gColor⟩ := middleAt ts eB
    have one := cut.added_edge_load_one P r (fresh ts) (.inr (.inl eB))
    have shore := cut.bond.nonroot_faces_of_live_edge P r (by rw [one]; norm_num) ts tSide
    exact ⟨g,vg,endpoints_on_face atX (by simp [ends]),shore g (by simp [ends]),gColor⟩
  | twoThirds h _ _ _ _ _ _ _ =>
    have col : P.part v = true := by simp [P.cross _ _ h.across,h.fan.1]
    simp [black] at col

/-- The final short cap is entered at a single white vertex.
If the short white peak were strict, the actual middle entrance
would also make the neighboring late saddle strict. -/
theorem GuardedRelayResidual.short_late_cap_rim
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (tSide : cut.bond.shore t = !cut.bond.shore r)
    (heightT : height P r (corner t) = 6*(cut.bond.firstLayer+1)) :
    ∃ x ∈ t.val, P.part x = true ∧ cut.F x = cut.F v ∧
      (∀ y ∈ t.val, y ≠ x → cut.F y = cut.F x+1) ∧
      (Strict cut.bond.shore (!cut.bond.shore r) w → Strict cut.bond.shore (!cut.bond.shore r) v) := by
  let c := classColor (G := G) A B
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨q,third,touch⟩ := short
  have vw := touch_adj (List.mem_toFinset.mp q.property) touch
  have wOff : w ∉ t.val := by
    intro wt
    have high := second.fractional.1 t wt
    have value := (short_arm_floor P r ⟨q,third,touch⟩).2
    have rem := height_mod P r (center v)
    simp [phase,third.black] at rem
    unfold level at late
    omega
  obtain ⟨x,xt,xWhite,vx,xValue,rim,g,vg,xg,gSide,gColor⟩ :=
    cut.late_third_cap_rim P r part ac bc cc ra none pb tc second third.black wOff source early late tSide heightT
  refine ⟨x,xt,xWhite,xValue,rim,?_⟩
  have wNotG : w ∉ g.val := by
    intro wg
    have tColor : c t = 2 := (main_class_C_iff part).mpr tc
    have tRoot : t ≠ r := fun eq => (by decide : (2 : ZMod 3) ≠ 0) (tColor.symm.trans ((congrArg c eq).trans root))
    have xLev := peak_corner_levels P r tRoot second.integer x xt
    have xSame : level P r x = level P r v := by omega
    have xq := Third.same_level_neighbor_on_corner P r third vx xSame
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨i,iq⟩ := L.corners q third.incident
    obtain ⟨j,jg⟩ := L.corners g vg
    obtain ⟨a,ax⟩ := L.neighbors x vx
    obtain ⟨b,bw⟩ := L.neighbors w vw
    have ab : a ≠ b := fun eq => wOff ((bw.symm.trans ((congrArg L.nbr eq).symm.trans ax)) ▸ xt)
    have ia : i ≠ a := (neighbor_on_corner L i a).mp (iq.symm ▸ ax.symm ▸ xq)
    have ib : i ≠ b := (neighbor_on_corner L i b).mp (iq.symm ▸ bw.symm ▸ (touch_ends touch).2)
    have ja : j ≠ a := (neighbor_on_corner L j a).mp (jg.symm ▸ ax.symm ▸ xg)
    have jb : j ≠ b := (neighbor_on_corner L j b).mp (jg.symm ▸ bw.symm ▸ wg)
    have eq : j = i := (by decide : ∀ j i a b : Fin 3, a ≠ b → i ≠ a → i ≠ b →
      j ≠ a → j ≠ b → j = i) _ _ _ _ ab ia ib ja jb
    have g0 := (congrArg c (jg.symm.trans ((congrArg L.face eq).trans iq))).trans
      ((third_base_color P r third c proper).trans root)
    exact (by decide : (1 : ZMod 3) ≠ 0) (gColor.symm.trans g0)
  intro wp h vh
  by_cases eq : h = g
  · exact eq.symm ▸ gSide
  · exact wp h (other_corners_shared vw vg wNotG vh eq)

/-- A matched omission cannot have its first crossing at the last
original source level of a short late saddle's mother component. -/
theorem GuardedRelayResidual.no_short_late_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  let E (a : Site G) := K < height P r a
  obtain ⟨tSide,_⟩ := cut.short_late_outer_nonroot P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second short source record startT early late past near mother
  have heightT := cut.short_late_outer_adjacent P r part ac bc cc qa qb qc ra sq none noThree
    uv pb tc first second short source record startT early late past near mother
  obtain ⟨x,xt,xWhite,xValue,rim,ifPure⟩ :=
    cut.short_late_cap_rim P r part ac bc cc ra none pb tc second short source early late tSide heightT
  have vValue := cut.short_late_center_eq_band P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second short source record startT early late past near mother
  have peak := (short_arm_floor P r short).1
  obtain ⟨g,third,touch⟩ := short
  have white : P.part w = true := by
    have adj := touch_adj (List.mem_toFinset.mp g.property) touch
    simp [P.cross _ _ adj,third.black]
  have wHeight : height P r (center w) = K := by
    have mod := height_mod P r (center w)
    simp [phase,white] at mod
    dsimp [K]
    unfold level at peak late
    omega
  have wOff : w ∉ t.val := fun h => by have := second.fractional.1 t h; omega
  have vOff : v ∉ t.val := fun h => by
    have h := (third.flat t h).trans (Third.corner_height_eq_layer P r third)
    omega
  have tr : t ≠ r := by
    intro eq
    have h : height P r (corner t) = 0 := eq.symm ▸ root_height P r
    omega
  have points (a : Fin n) (atT : a ∈ t.val) : height P r (center a) ≤ K := by
    have small := zero_arity_centers P r tr second.integer a atT
    have rad := height_of_radius P r atT
    dsimp [K]
    cases col : P.part a <;> simp [phase,col] at rad <;> omega
  have hU : height P r (center u) ≤ K := by dsimp [K]; omega
  have hV : height P r (center v) ≤ K := by
    have mod := height_mod P r (center v)
    simp [phase,third.black] at mod
    unfold level at late
    dsimp [K]
    omega
  obtain ⟨off,_⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hU hV
  have lo : H ≤ K := by dsimp [K]; omega
  have highFace {q : Face G} (gn : s q = !s r) (high : 6*k < height P r (corner q)) : q = t := by
    have rem := height_mod P r (corner q)
    simp [phase] at rem
    have qHigh : E (corner q) := by dsimp [E,K]; omega
    rcases cover _ qHigh with atP|atT|atW
    · exact (off q gn ⟨lo.trans_lt atP.1,atP.2.mono (fun _ _ step =>
        ⟨step.1,lo.trans_lt step.2.1,lo.trans_lt step.2.2⟩)⟩).elim
    · exact isolated_high_corner P r points atT
    · have above := (via_symm atW).1
      change K < height P r (center w) at above
      omega
  have only (y : Fin n) (col : P.part y = true) (pure : Strict s (!s r) y) : y = w ∨ y ∈ t.val := by
    by_cases eq : y = w
    · exact .inl eq
    right
    have base := cut.late_floor_no_low_strict P r sq first source early late pure
    have someHigh : ∃ q, y ∈ q.val ∧ 6*k < height P r (corner q) := by
      by_contra! notHigh
      obtain ⟨L⟩ := link_exists (G := G) y
      have corner := lower_relay_corner_height_ge_layer P r (rfl : level P r y = level P r y) (L.incident 0)
      have layer : level P r y = k := by have := notHigh _ (L.incident 0); omega
      have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
      exact eq (unique y (flat_white_is_peak P r col layer notHigh))
    obtain ⟨q,yq,high⟩ := someHigh
    exact (highFace (pure q yq) high) ▸ yq
  exact RelayBond.no_one_white_cap_with_short_peak P r cut.bond cut.binary cut.unit tSide xt
    (fun y hy neq => by simpa [xValue,vValue] using rim y hy neq) third.black white vValue vOff wOff ifPure only

#print axioms GuardedRelayResidual.late_third_cap_rim
#print axioms GuardedRelayResidual.short_late_cap_rim
#print axioms GuardedRelayResidual.no_short_late_mother_cut

end HeZhang.FacialMap.Sphere.Branch222
