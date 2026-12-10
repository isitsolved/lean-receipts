import HeZhangSphere.Split330MixedAnchorGap

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private inward_nat_mono plateauBlacks from HeZhangSphere.Branch330FractionalBondsUpper
open private ordinary_data from HeZhangSphere.Branch330FractionalBondsShrink

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem gap_black_junction_moved_port {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {x z : Fin n} {a t c : Face G} (geometry : TwoThirds P r a x z t)
    (cm : c.val ∈ C) (cx : x ∈ c.val)
    {F : Fin n → ℚ} (bin : Binary P F)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0))
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (small : ∀ d : Face G, height P r (corner d) ≤ 6*k → d ≠ a → s d = s r)
    (neighbors : ∀ y ∈ G.neighbors x, F y = (k : ℚ))
    (white : ∀ y ∈ G.neighbors x, y ∈ a.val → Strict s (!s r) y)
    (ear : (Branch411.ordinaryEars P r (Branch411.restoreRoot r s a) k).card = 1) :
    ∃ (g d : Face G) (y b : Fin n),
      g ≠ c ∧ x ∈ g.val ∧ z ∈ g.val ∧ z ∈ c.val ∧
      Touch a.val x y ∧ Touch g.val x y ∧ Touch g.val y b ∧ Touch d.val y b ∧
      b ≠ x ∧ b ∉ a.val ∧ x ∉ d.val ∧ d ≠ a ∧
      6*k < height P r (corner g) ∧ 6*k < height P r (corner c) ∧
      6*k < height P r (corner d) ∧ Strict s (!s r) y ∧
      P.part b = false ∧ level P r b = k+1 ∧ F b = (k : ℚ) := by
  classical
  have cA : c.val ∉ A := (main_C_not_AB part cm).1
  have aa : a.val ∈ A := (main_class_A_iff (B := B)).mp
    ((fan_root_color P r (classColor A B) (classColor_proper part ac bc cc) geometry.fan).trans
      (by simp [classColor,ra]))
  have ca : c ≠ a := fun e => cA (e.symm ▸ aa)
  obtain ⟨i,j,ij,xi,zi,xj,zj⟩ := edge_faces geometry.across
  have ai : a ≠ i := fun eq => geometry.outside (eq.symm ▸ zi)
  have aj : a ≠ j := fun eq => geometry.outside (eq.symm ▸ zj)
  obtain ⟨g,gc,gx,gz,cz⟩ : ∃ g : Face G, g ≠ c ∧ x ∈ g.val ∧ z ∈ g.val ∧ z ∈ c.val := by
    rcases triangle_faces geometry.fan.2.1 xi xj ai aj ij cx with bad|eq|eq
    · exact False.elim (ca bad)
    · exact ⟨j,fun e => ij (eq.symm.trans e.symm),xj,zj,eq.symm ▸ zi⟩
    · exact ⟨i,fun e => ij (e.trans eq),xi,zi,eq.symm ▸ zj⟩
  have ga : g ≠ a := fun eq => geometry.outside (eq ▸ gz)
  have aLevel : height P r (corner a) = 6*k := by
    have hr := height_of_radius P r geometry.fan.2.1
    have high := fan_black_high P r geometry.fan x geometry.fan.2.1 geometry.fan.1
    have band := height_mod P r (corner a)
    simp [phase,geometry.fan.1] at hr band
    unfold level at junction
    omega
  have gHigh : 6*k < height P r (corner g) := by rw [geometry.fan.2.2 g gx ga,aLevel]; omega
  have cHigh : 6*k < height P r (corner c) := by rw [geometry.fan.2.2 c cx ca,aLevel]; omega
  obtain ⟨y,b,d,xyA,xyG,bx,ybG,ybD,ba,xd,da,dg⟩ := anchor_neighbor_ports geometry.fan.2.1 gx ga.symm
  have xy := touch_adj (List.mem_toFinset.mp a.property) xyA
  have by' := touch_adj (List.mem_toFinset.mp g.property) ybG
  have ya := (touch_ends xyA).2
  have yd := (touch_ends ybD).1
  have bg := (touch_ends ybG).2
  have bd := (touch_ends ybD).2
  have yx : y ≠ x := fun eq => (G.simple x).2 (eq ▸ xy)
  have yb : y ≠ b := fun eq => (G.simple y).2 (eq.symm ▸ by')
  have yp := white y xy ya
  have yw : P.part y = true := by simp [P.cross _ _ xy,geometry.fan.1]
  have bb : P.part b = false := by simp [P.cross _ _ by',yw]
  have dHigh : 6*k < height P r (corner d) := by
    by_contra! lo
    have clash := (small d lo da).symm.trans (yp d yd)
    cases h : s r <;> simp [h] at clash
  have pY := neighbors y xy
  have oldY : level P r y = k := by
    have high := fan_neighbor_high P r geometry.fan ya xy
    have radius := height_of_radius P r ya
    simp [phase,yw,aLevel] at radius
    unfold level
    omega
  let before (v : Fin n) := F v - if v = x then 1 else 0
  have restore : anchorPotential P before x = F := by
    funext v
    by_cases eq : v = x
    · subst v
      simp [anchorPotential,before,signed,geometry.fan.1]
    · simp [anchorPotential,before,eq]
  have beforeBin : Binary P before := by
    intro e
    have add := anchor_load P before x e
    rw [restore] at add
    by_cases has : atVertex x e
    · have known := full e has
      rw [known,if_pos has] at add
      exact .inl (by linarith)
    · rw [if_neg has,add_zero] at add
      exact add ▸ bin e
  have hole : occupancyQ P before g = 0 := by
    have h := Branch222.anchor_occupancy P before x g
    rw [restore,occ g,if_neg gc,if_pos gx] at h
    linarith
  let e := undirected (dartOf G by')
  have pair : e.val.val = edge y b := edge_pair _
  have side : g ∈ sides e := by
    apply Disk.touch_has_side
    unfold src dst
    rw [pair]
    unfold edge
    split
    · exact ybG
    · exact ybG.symm
  have on : left G e = g ∨ right G e = g := by simpa [sides,eq_comm] using side
  have noLoad := Branch222.empty_at_hole P before beforeBin hole on
  have beforeEq : before y = before b := by
    unfold load src dst at noLoad
    rw [pair] at noLoad
    unfold edge at noLoad
    split at noLoad <;> simp [yw,bb] at noLoad <;> linarith
  have pB : F b = (k : ℚ) := by
    have eq : F y = F b := by simpa [before,yx,bx] using beforeEq
    exact eq.symm.trans pY
  have oldB : level P r b = k+1 := by
    rcases level_step r (G.symmetric _ _ by') bb with atK|high
    · change level P r b = level P r y at atK
      rw [oldY] at atK
      obtain ⟨f,bf,lo⟩ := black_has_low_corner P r bb
      have fLow : height P r (corner f) = 6*k := by
        have rem := height_mod P r (corner f)
        simp [phase] at rem
        unfold level at atK
        omega
      have fa : f ≠ a := fun eq => ba (eq ▸ bf)
      have fg : f ≠ g := fun eq => by rw [eq] at fLow; omega
      have fd : f ≠ d := fun eq => by rw [eq] at fLow; omega
      have yOff : y ∉ f.val := fun yf => by
        have clash := (small f fLow.le fa).symm.trans (yp f yf)
        cases h : s r <;> simp [h] at clash
      have grade {u : Face G} (hu : 6*k < height P r (corner u)) (bu : b ∈ u.val) :
          height P r (corner u) = 6*k+6 := by
        have rad := height_of_radius P r bu
        simp [phase,bb] at rad
        unfold level at atK
        omega
      have newFan : Fan P r f b := by
        refine ⟨bb,bf,?_⟩
        intro u bu uf
        rcases triangle_faces bf bg bd fg fd dg.symm bu with bad|rfl|rfl
        · exact False.elim (uf bad)
        · rw [fLow,grade gHigh bg]
        · rw [fLow,grade dHigh bd]
      have za := geometry.outside
      have zLow : ∃ f : Face G, z ∈ f.val ∧ height P r (corner f) ≤ 6*k :=
        ⟨t,geometry.opposite,(geometry.low.trans aLevel).le⟩
      have empty := two_fans_with_low_exit_no_ordinary_ears P r sq geometry.fan newFan bx.symm
        aLevel fLow geometry.across za (G.symmetric _ _ by') yOff zLow ⟨a,ya,aLevel.le⟩
        (Branch411.restoreRoot r s a)
      rw [empty,Finset.card_empty] at ear
      omega
    · simpa [oldY] using high
  exact ⟨g,d,y,b,gc,gx,gz,cz,xyA,xyG,ybG,ybD,bx,ba,xd,da,gHigh,cHigh,dHigh,yp,bb,oldB,pB⟩


private theorem gap_black_junction_excess {x : Fin n} {F : Fin n → ℚ}
    {s : Face G → Bool} {k : ℕ} (bound : MixedLevelCut F s (k : ℚ))
    (full : ∀ e, atVertex x e → load P F e = 1)
    (black : P.part x = false) (px : F x = (k : ℚ)+1) (far : Strict s (!s r) x)
    (low : ∀ v, v ≠ x → F v < (k : ℚ) → Strict s (s r) v)
    {c : Face G} (cx : x ∈ c.val) (two : occupancyQ P F c = 2) :
    ∃ v ∈ c.val, ((k : ℚ) < F v ∧ Strict s (!s r) v) ∧ v ≠ x := by
  classical
  let f (v : Fin n) := F v - if v = x then 1 else 0
  have splice : anchorPotential P f x = F := by
    funext v
    by_cases eq : v = x
    · subst v
      simp [anchorPotential,f,signed,black]
    · simp [anchorPotential,f,eq]
  have cut : MixedLevelCut f s (k : ℚ) := by
    intro e cross
    obtain ⟨srcEq,dstEq⟩ := bound e cross
    have off : ¬atVertex x e := by
      intro hit
      have edge := full e hit
      simp [load,srcEq,dstEq] at edge
    have ns : src G e ≠ x := fun eq => off (.inl eq)
    have nd : dst G e ≠ x := fun eq => off (.inr eq)
    exact ⟨by simp [f,ns,srcEq],by simp [f,nd,dstEq]⟩
  have occupied : 0 < occupancyQ P f c := by
    have occ := Branch222.anchor_occupancy P f x c
    rw [splice,two,if_pos cx] at occ
    linarith
  obtain ⟨v,vc,pure,off⟩ := occupied_strict P cut c occupied
  have vx : v ≠ x := by
    intro eq
    subst v
    exact off (by simp [f,px])
  have neq : F v ≠ (k : ℚ) := by simpa [f,vx] using off
  have hi : (k : ℚ) < F v := by
    apply lt_of_le_of_ne _ neq.symm
    apply le_of_not_gt
    intro small
    have clash := (low v vx small c vc).symm.trans (far c cx)
    cases sr : s r <;> simp [sr] at clash
  exact ⟨v,vc,⟨hi,far c cx ▸ pure⟩,vx⟩


private theorem gap_negative_six_has_ear {a : Face G} {x : Fin n} {h : Fin n → ℚ}
    (bands : InwardBands P r h) (hBin : Binary P h)
    (fixedZero : ∀ v, level P r v = 0 → h v = 0)
    {s : Face G → Bool} {k : ℕ} {q : Fin n → ℕ}
    (val : ∀ v, (q v : ℚ) = h v) (sq : r.val.length = 4) (stop : EndedRay P r k)
    (bandA : height P r (corner a)/6 = k)
    (first : ∀ {e d : Face G} {b w : Fin n}, Inward P r e d b w →
      level P r b = k+1 → h b ≠ initial P r b → x ∈ e.val)
    (far : Strict s (!s r) x)
    (cut : MixedLevelCut h (Branch411.restoreRoot r s a) (k : ℚ))
    (negative : charge P (Branch411.restoreRoot r s a) (!Branch411.restoreRoot r s a r) = -1)
    (wide : boundaryLength (G := G) (highPart q (Branch411.restoreRoot r s a)
      (!Branch411.restoreRoot r s a r) k) = 6) :
    (Branch411.ordinaryEars P r (Branch411.restoreRoot r s a) k).card = 1 := by
  classical
  let S := Branch411.restoreRoot r s a
  let E := Branch411.ordinaryEars P r S k
  let W := plateauWhites P q S (!S r) k
  let K := inwardPlateauBlacks P r q S k
  have cap := stop.ordinary_ear_count_at_or_above P r sq S (k := k) le_rfl
  change E.card ≤ 1 at cap
  change E.card = 1
  by_contra other
  have empty : E = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨q',val',div,width,flatWidth,wBound,origin⟩ :=
    bands.width_of_charge P r hBin fixedZero cut
  have eq : q' = q := funext fun v => Nat.cast_injective (R := ℚ) ((val' v).trans (val v).symm)
  subst q'
  have balance := inward_plateau_mass P r bands hBin val cut
  change 3*((W.card : ℤ) - K.card - charge P S (!S r)) =
    (boundaryLength (G := G) (highPart q S (!S r) k) : ℤ) at balance
  rw [negative,wide] at balance
  have many : 1 ≤ W.card := by omega
  obtain ⟨u,uW⟩ := Finset.card_pos.mp many
  have must (v : Fin n) (vW : v ∈ W) :
      level P r v = k+1 ∧ h v ≠ initial P r v := by
    rcases origin v vW with ear|via
    · have item : v ∈ E := ear
      rw [empty] at item
      simp at item
    · exact via
  rcases bands (k+1) with flat|⟨e,d,b,w,move,lb,lw,values⟩
  · exact (must u uW).2 (flat u (must u uW).1)
  have eqW (v : Fin n) (vW : v ∈ W) : v = w := by
    have white : P.part v = true := (Finset.mem_filter.mp vW).2.1
    have vb : v ≠ b := fun eq => by simp [eq,move.start.black] at white
    by_cases vw : v = w
    · exact vw
    · obtain ⟨lv,diff⟩ := must v vW
      exact False.elim (diff (by simpa [vb,vw] using values v lv))
  have wW : w ∈ W := (eqW u uW) ▸ uW
  have wp : Strict S (!S r) w := (Finset.mem_filter.mp wW).2.2.2
  have few : W.card ≤ 1 := (Finset.card_le_card (t := {w}) (fun v vm => Finset.mem_singleton.mpr
    (eqW v vm))).trans (by simp)
  have bw : b ≠ w := unequal G (dartOf G move.across)
  have changed : h b ≠ initial P r b := by
    intro eq
    have value := values b lb
    simp [eq,bw] at value
    linarith
  have xe := first move lb changed
  have ea : e ≠ a := by
    intro eq
    have lev := (move.band P r).1
    rw [eq,bandA,lb] at lev
    omega
  have eFar : S e = !S r := by simpa [S,Branch411.restoreRoot,ea] using far e xe
  have bp : Strict S (!S r) b := by
    intro j bj
    by_cases wj : w ∈ j.val
    · exact wp j wj
    · exact (((move.tips P r j).1.mp ⟨bj,wj⟩).symm) ▸ eFar
  have bK : q b = k := by
    have num := (val b).trans (values b lb)
    have eq : (q b : ℚ) = (k : ℚ) := by simpa [initial,lb,bw] using num
    exact_mod_cast eq
  have mem : b ∈ K := by simp [K,inwardPlateauBlacks,plateauBlacks,move.start.black,bK,bp]
  have black := Finset.card_pos.mpr ⟨b,mem⟩
  omega



set_option maxHeartbeats 1800000 in
/-- A real missed mixed cut at a black fractional splice cannot have its
integer saddle two or more bands above the splice. -/
theorem no_mixed_anchor_gap_two_thirds {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) (sep : ¬Disk.AdjacentSquares G)
    {t a d₀ c : Face G} {x z : Fin n} {f g h F : Fin n → ℚ}
    (rep : MixedRepairs P r t a f g h)
    (geometry : TwoThirds P r a x z d₀)
    (integer : 2 ≤ arity P r t)
    (bandA : level P r x = height P r (corner a)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6)
    (ended : EndedRay P r (level P r x)) (pos : 0 < level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (cm : c.val ∈ C) (cx : x ∈ c.val) (hex : c.val.length = 6)
    (bin : Binary P F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ b, occupancyQ P F b = 1 + (if b = c then 1 else 0))
    {s : Face G → Bool} (bound : MixedLevelCut F s (level P r x : ℚ))
    (yes : ∃ b, s b = true) (no : ∃ b, s b = false)
    (M : Perfect G) (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0) : False := by
  classical
  let k := level P r x
  let S := Branch411.restoreRoot r s a
  let upstairs (v : Site G) := height P r (center z) < height P r v
  have fractional : Critical P r (center z) := .inr ⟨a,x,d₀,geometry⟩
  have covered (b : Face G) : 1 ≤ occupancyQ P F b := by rw [occ]; split_ifs <;> norm_num
  have positive (b : Face G) : 0 < occupancyQ P F b := by linarith [covered b]
  have far := rep.anchor_cut_far_of_gap integer fractional bandA ended gap pos join
    full covered sq sep yes no bound zero noThree
  have many := (regular_matched_shore_sizes P part ac bc cc M matched bound yes no c cm hex occ).2
  rw [far c cx] at many
  obtain ⟨q,val,cut,negative,wide,white,small,coverage,shape⟩ :=
    rep.anchor_gap_black_six part ac sq sep noThree geometry integer fractional bandA ended gap pos
      join full covered bound far M matched zero many
  have hBin := rep.bBands.binary P r
  have bands := rep.bBands
  have hLow (v : Fin n) (hv : level P r v ≤ k) : h v = initial P r v := rep.bLow v (by omega)
  have fixedZero (v : Fin n) (lv : level P r v = 0) : h v = 0 := by
    rw [hLow v (by omega),initial,lv]
    rfl
  have first {e d : Face G} {b w : Fin n} (mv : Inward P r e d b w)
      (lb : level P r b = k+1) (ch : h b ≠ initial P r b) : x ∈ e.val :=
    rep.anchor_gap_first_tip integer fractional sq bandA gap join covered mv lb ch
  have one := gap_negative_six_has_ear P r bands hBin fixedZero val sq ended bandA.symm first far cut negative wide
  obtain ⟨_,_,_,_,flowRoot,_,_⟩ := rep.anchor_restore_low_face geometry.fan.2.1 bandA gap
    pos join full positive bound far
  obtain ⟨_,ray⟩ := rep.source
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (ray.invariants P r).2.1 v (by omega)
  have low (v : Fin n) (vx : v ≠ x) (hv : F v < (k : ℚ)) : Strict s (s r) v := by
    have lv : level P r v ≤ k := by
      apply Nat.le_of_not_gt
      intro hi
      have lb : (k : ℚ)+1 ≤ level P r v := by
        exact_mod_cast (show k+1 ≤ level P r v by omega)
      rw [join] at hv
      rcases rep.inwardDisjoint v with fixed|fixed
      · rcases bands.range P r v with eq|eq <;>
          simp [anchorPotential,Branch222.combine,vx,fHigh hi.le,fixed,eq,initial] at hv <;> linarith
      · rcases rep.aBands.range P r v with eq|eq <;>
          simp [anchorPotential,Branch222.combine,vx,fHigh hi.le,fixed,eq,initial] at hv <;> linarith
    have same : F v = f v := by
      simp [join,anchorPotential,Branch222.combine,vx,hLow v lv,rep.aLow v (by omega)]
    exact flowRoot v (same ▸ hv)
  have near {v : Fin n} (lv : level P r v = k+1) : F v = h v := by
    have vx : v ≠ x := by intro eq; rw [eq] at lv; omega
    simp [join,anchorPotential,Branch222.combine,vx,fHigh (by omega : k ≤ level P r v),
      rep.aLow v (by omega)]
  have px : F x = (k : ℚ)+1 := by
    simp [join,anchorPotential,Branch222.combine,geometry.fan.1,signed,
      fHigh (show k ≤ level P r x from le_rfl),rep.aLow x (by omega),hLow x le_rfl,initial,k]
  have neighbors (v : Fin n) (xv : v ∈ G.neighbors x) : F v = (k : ℚ) := by
    let e := undirected (dartOf G xv)
    have whiteV : P.part v = true := by simp [P.cross _ _ xv,geometry.fan.1]
    have pair : e.val.val = edge x v := edge_pair _
    have inc : atVertex x e := by
      unfold atVertex src dst
      rw [pair]
      unfold edge
      split <;> simp
    have value := full e inc
    have eq : load P F e = F x-F v := by
      unfold load src dst
      rw [pair]
      unfold edge
      split <;> simp [geometry.fan.1,whiteV]
    rw [eq,px] at value
    linarith
  obtain ⟨g,d,y,b,gc,gx,gz,cz,xy,xyG,yb,ybd,bx,ba,xd,da,gHigh,cHigh,dHigh,yp,bb,lb,pb⟩ :=
    gap_black_junction_moved_port P r part ac bc cc ra sq geometry cm cx bin full occ rfl
      small neighbors white one
  let R := highPart q S (!S r) k
  change boundaryLength (G := G) R = 6 at wide
  have root : S r = s r := by simp [S,Branch411.restoreRoot]
  have split {v : Fin n} (va : v ∉ a.val) : Strict S (!S r) v ↔ Strict s (!s r) v := by
    rw [root]
    have other (f : Face G) (vf : v ∈ f.val) : f ≠ a := fun e => va (e ▸ vf)
    constructor <;> intro pr f vf <;> simpa [S,Branch411.restoreRoot,other f vf] using pr f vf
  have bd : BoundaryAt S q k := fun e cross =>
    ⟨by exact_mod_cast ((val _).trans (cut e cross).1),by exact_mod_cast ((val _).trans (cut e cross).2)⟩
  have highQ {v : Fin n} (hv : R v = true) : k+1 ≤ q v := (of_decide_eq_true hv).1
  have inR {v : Fin n} (hv : k+1 ≤ q v) (pr : Strict S (!S r) v) : R v = true :=
    decide_eq_true ⟨hv,pr⟩
  have viaStep {u v : Site G} (uv : Spoke u v) (uh : upstairs u) (vh : upstairs v) :
      Via upstairs u v := ⟨uh,Relation.ReflTransGen.single ⟨uv,uh,vh⟩⟩
  have viaJoin {u v w : Site G} (uv : Via upstairs u v) (vw : Via upstairs v w) :
      Via upstairs u w := ⟨uv.1,uv.2.trans vw.2⟩
  have aLevel : height P r (corner a) = 6*k := by
    have modA := height_mod P r (corner a)
    simp [phase] at modA
    omega
  have zLevel : height P r (center z) = 6*k+4 := by
    obtain ⟨_,j,_,ha,hz⟩ := two_thirds_trace P r geometry
    omega
  have oldCenter {v} (lv : k < level P r v) : upstairs (center v) := by
    change height P r (center z) < height P r (center v)
    rw [zLevel]
    unfold level at lv
    omega
  have oldHigh {v} (vr : R v = true) : k < level P r v := by
    apply Nat.lt_of_not_ge
    intro lo
    have vq := highQ vr
    have hv := (val v).trans (hLow v lo)
    rw [initial] at hv
    have eql : q v = level P r v := Nat.cast_injective (R := ℚ) hv
    omega
  have close (u v) (ur : R u = true) (uv : v ∈ G.neighbors u) (vh : k+1 ≤ q v) : R v = true := by
    obtain ⟨f,_,_,uf,vf,_,_⟩ := edge_faces uv
    have tag := (of_decide_eq_true ur).2 f uf
    exact inR vh (tag ▸ strict_off_level bd (show q v ≠ k by omega) vf)
  have ch : upstairs (corner c) := by
    have rem := height_mod P r (corner c)
    simp [phase] at rem
    change height P r (center z) < height P r (corner c)
    omega
  have gh : upstairs (corner g) := by
    have rem := height_mod P r (corner g)
    simp [phase] at rem
    change height P r (center z) < height P r (corner g)
    omega
  have dh : upstairs (corner d) := by
    have rem := height_mod P r (corner d)
    simp [phase] at rem
    change height P r (center z) < height P r (corner d)
    omega
  have disjoint : ¬Via upstairs (corner c) (corner g) := by
    have sep := two_thirds_split P r geometry
    dsimp only at sep
    rcases two_thirds_sides P r geometry gc.symm cx cz gx gz with ⟨l,r'⟩|⟨l,r'⟩
    · rwa [l,r'] at sep
    · rw [l,r'] at sep
      exact fun walk => sep (via_symm walk)
  have gb : b ∈ g.val := (touch_ends yb).2
  have db : b ∈ d.val := (touch_ends ybd).2
  have gd : Via upstairs (corner g) (corner d) :=
    viaJoin (viaStep (.out gb) gh (oldCenter (by omega)))
      (viaStep (.back db) (oldCenter (by omega)) dh)
  have xdHigh := coverage d (yp d (touch_ends ybd).1) xd
  have two : occupancyQ P F c = 2 := by norm_num [occ]
  obtain ⟨v,vc,vHigh⟩ := gap_black_junction_excess P r bound full geometry.fan.1 px far low cx two
  have vR := (shape v).mpr vHigh
  obtain ⟨u,ud,uR⟩ := xdHigh
  have cv : Via upstairs (corner c) (center v) := viaStep (.out vc) ch (oldCenter (oldHigh vR))
  have gu : Via upstairs (corner g) (center u) :=
    viaJoin gd (viaStep (.out ud) dh (oldCenter (oldHigh uR)))
  let region (v : Fin n) := decide (Via upstairs (corner c) (center v))
  have inV : region v = true := decide_eq_true cv
  have outU : region u = false := decide_eq_false fun path => disjoint (viaJoin path (via_symm gu))
  have sameRegion {i j : Fin n} (p : Via upstairs (center i) (center j)) : region i = region j := by
    apply Bool.eq_iff_iff.mpr
    simp only [region,decide_eq_true_eq]
    exact ⟨fun ci => viaJoin ci p,fun cj => viaJoin cj (via_symm p)⟩
  have noEdge (i j) (ir : R i = true) (jr : R j = true) (ij : j ∈ G.neighbors i) : region i = region j :=
    sameRegion (viaStep (.across ij) (oldCenter (oldHigh ir)) (oldCenter (oldHigh jr)))
  obtain ⟨o,oroot⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have oOff : R o = false := by
    cases ho : R o
    · rfl
    · have bad := (of_decide_eq_true ho).2 r oroot
      cases sr : S r <;> simp [sr] at bad
  have noPair {i j : Fin n} (ir : R i = true) (jr : R j = true) (ij : i ≠ j)
      (path : Via upstairs (center i) (center j)) : False := by
    have same := sameRegion path
    have order := inward_nat_mono P val hBin
    by_cases hi : region i = true
    · have hj : region j = true := same.symm.trans hi
      have atLeast := high_shore_two_regions_width P q (k+1) order R region (fun _ => highQ)
        close noEdge ⟨i,j,by simp [ir,hi],by simp [jr,hj],ij⟩ ⟨u,uR,outU⟩ ⟨o,oOff⟩ noThree
      omega
    · have hi' : region i = false := Bool.eq_false_iff.mpr hi
      have hj : region j = false := same.symm.trans hi'
      have noEdge' (i j) (ir : R i = true) (jr : R j = true) (ij : j ∈ G.neighbors i) :
          (!region i) = (!region j) := congrArg Bool.not (noEdge i j ir jr ij)
      have atLeast := high_shore_two_regions_width P q (k+1) order R (fun v => !region v)
        (fun _ => highQ) close noEdge' ⟨i,j,by simp [ir,hi'],by simp [jr,hj],ij⟩
        ⟨v,vR,by simp [inV]⟩ ⟨o,oOff⟩ noThree
      omega
  have hB : h b = (k : ℚ) := (near lb).symm.trans pb
  have changed : h b ≠ initial P r b := by
    rw [hB,initial,lb,Nat.cast_add,Nat.cast_one]
    linarith
  rcases bands (k+1) with flat|⟨e,f,b',w,move,lb',lw,values⟩
  · exact changed (flat _ lb)
  have bW : b ≠ w := fun eq => by simp [eq,move.white] at bb
  have sameB : b = b' := by
    by_cases eq : b = b'
    · exact eq
    · exact False.elim (changed (by simpa [eq,bW] using values b lb))
  subst b'
  have kept {u : Fin n} (ul : level P r u = k+1) (ub : u ≠ b) (uw : u ≠ w) :
      q u = k+1 := by
    have eq := (val u).trans (values u ul)
    rw [if_neg ub,if_neg uw,sub_zero,sub_zero,initial,ul] at eq
    exact Nat.cast_injective (R := ℚ) eq
  have fromPure {u v : Fin n} (uv : v ∈ G.neighbors u) (up : Strict S (!S r) u)
      (vh : k+1 ≤ q v) : R v = true := by
    obtain ⟨f,_,_,uf,vf,_,_⟩ := edge_faces uv
    exact inR vh ((up f uf) ▸ strict_off_level bd (show q v ≠ k by omega) vf)
  have noWhite : ¬Strict S (!S r) w := by
    intro pureW
    obtain ⟨i,j,wi,wj,ij,ib,jb⟩ := two_other_primal_neighbors (G.symmetric _ _ move.across)
    have iw : i ≠ w := fun eq => (G.simple w).2 (eq ▸ wi)
    have jw : j ≠ w := fun eq => (G.simple w).2 (eq ▸ wj)
    have ili := (move.whiteLegs i wi ib).trans lw
    have jli := (move.whiteLegs j wj jb).trans lw
    have iR := fromPure wi pureW (by rw [kept ili ib iw])
    have jR := fromPure wj pureW (by rw [kept jli jb jw])
    have join := viaJoin (viaStep (.across (G.symmetric _ _ wi)) (oldCenter (by omega)) (oldCenter (by omega)))
      (viaStep (.across wj) (oldCenter (by omega)) (oldCenter (by omega)))
    exact noPair iR jR ij join
  let E := Branch411.ordinaryEars P r S k
  let W := plateauWhites P q S (!S r) k
  let B := inwardPlateauBlacks P r q S k
  have origin (u : Fin n) (uW : u ∈ W) :
      u ∈ E ∨ level P r u = k+1 ∧ h u ≠ initial P r u := by
    have init (v : Fin n) (vz : level P r v = 0) : h v = 0 := by
      rw [hLow v (by omega),initial,vz]; rfl
    obtain ⟨p',val',_,_,_,_,loc⟩ := bands.width_of_charge P r hBin init cut
    have eq : p' = q := funext fun v => Nat.cast_injective (R := ℚ) ((val' v).trans (val v).symm)
    subst p'
    exact loc u uW
  have sub : W ⊆ E := by
    intro u uW
    rcases origin u uW with ear|⟨ul,moved⟩
    · exact ear
    have uv : P.part u = true := (Finset.mem_filter.mp uW).2.1
    have ub : u ≠ b := fun eq => by simp [eq,bb] at uv
    by_cases uw : u = w
    · exact False.elim (noWhite (uw ▸ (Finset.mem_filter.mp uW).2.2.2))
    · exact False.elim (moved (by simpa [ub,uw] using values u ul))
  have mass := inward_plateau_mass P r bands hBin val cut
  change 3*((W.card : ℤ) - B.card - charge P S (!S r)) = (boundaryLength (G := G) R : ℤ) at mass
  rw [negative,wide] at mass
  have eOne : E.card = 1 := one
  have wCap := Finset.card_le_card sub
  have blackEmpty : B.card = 0 := by omega
  have bQ : q b = k := by
    have eq := (val b).trans hB
    exact Nat.cast_injective (R := ℚ) eq
  have bOff : ¬Strict s (!s r) b := by
    intro pr
    have item : b ∈ B := by simp [B,inwardPlateauBlacks,plateauBlacks,bb,bQ,(split ba).mpr pr]
    have count := Finset.card_pos.mpr ⟨b,item⟩
    omega
  obtain ⟨v,ev⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  obtain ⟨whiteV,vLevel,vPure,vCorners⟩ := ordinary_data P r ev
  have vaOff : v ∉ a.val := by
    intro ha
    have clash := (vPure a ha : S a = !S r)
    rw [root] at clash
    have eq : S a = s r := by simp [S,Branch411.restoreRoot]
    rw [eq] at clash
    cases sr : s r <;> simp [sr] at clash
  have vy : v ≠ y := fun e => vaOff (e.symm ▸ (touch_ends xy).2)
  have vbOff : b ∉ G.neighbors v := by
    intro vb
    exact bOff (strict_of_two_neighbors (G.symmetric _ _ (touch_adj (List.mem_toFinset.mp g.property) yb))
      (G.symmetric _ _ vb) vy.symm yp ((split vaOff).mp vPure))
  obtain ⟨a₀,b₀,fan₀,vb₀,b₀Level,near⟩ := ordinary_ear_other_neighbor_next_band P r sq ended ev
  obtain ⟨i,j,vi,vj,ij,ib,jb⟩ := two_other_primal_neighbors (G.symmetric _ _ vb₀)
  have iw : i ≠ w := fun eq => by
    have color := P.cross _ _ vi
    simp [whiteV,eq,move.white] at color
  have jw : j ≠ w := fun eq => by
    have color := P.cross _ _ vj
    simp [whiteV,eq,move.white] at color
  have iBand := near i vi ib
  have jBand := near j vj jb
  have iR := fromPure vi vPure (by rw [kept iBand (fun eq => vbOff (eq ▸ vi)) iw])
  have jR := fromPure vj vPure (by rw [kept jBand (fun eq => vbOff (eq ▸ vj)) jw])
  obtain ⟨g',vg',ig',jg'⟩ := neighbors_share_incident_face vi vj ij
  have hi : upstairs (corner g') := by
    change height P r (center z) < height P r (corner g')
    rw [vCorners g' vg',zLevel]
    omega
  exact noPair iR jR ij (viaJoin (viaStep (.back ig') (oldCenter (by omega)) hi)
    (viaStep (.out jg') hi (oldCenter (by omega))))


/-- The two-band gap excludes an actual anchor-band cut for either
of the two local splice geometries. -/
theorem no_mixed_anchor_gap {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) (sep : ¬Disk.AdjacentSquares G)
    {t a c : Face G} {x v : Fin n} {f g h F : Fin n → ℚ}
    (rep : MixedRepairs P r t a f g h) (xu : x ∈ a.val)
    (geometry : (P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r a x z d)
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (anchor : level P r x = height P r (corner a)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6)
    (ended : EndedRay P r (level P r x)) (pos : 0 < level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (cm : c.val ∈ C) (cx : x ∈ c.val) (hex : c.val.length = 6)
    (bin : Binary P F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ b, occupancyQ P F b = 1 + (if b = c then 1 else 0))
    {s : Face G → Bool} (bound : MixedLevelCut F s (level P r x : ℚ))
    (yes : ∃ b, s b = true) (no : ∃ b, s b = false)
    (M : Perfect G) (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0) : False := by
  classical
  rcases geometry with ⟨white,pair⟩|⟨z,d,black⟩
  · have covered (b : Face G) : 1 ≤ occupancyQ P F b := by rw [occ]; split_ifs <;> norm_num
    have far := rep.anchor_cut_far_of_gap integer fractional anchor ended gap pos join
      full covered sq sep yes no bound zero noThree
    obtain ⟨_,_,_,small,_,_,_⟩ := rep.anchor_restore_low_face xu anchor gap pos join full
      (fun b => by linarith [covered b]) bound far
    obtain ⟨b,d,bd,xb,xd,hb,hd⟩ := pair white
    have only (q : Face G) (xq : x ∈ q.val) (hq : height P r (corner q) ≤ 6*level P r x) : q = a := by
      apply Classical.byContradiction
      intro ne
      have bad := (far q xq).symm.trans (small q hq ne)
      cases root : s r <;> simp [root] at bad
    exact bd ((only b xb hb).trans (only d xd hd).symm)
  · exact no_mixed_anchor_gap_two_thirds P r part ac bc cc ra sq noThree sep rep black integer
      anchor gap ended pos join cm cx hex bin full occ bound yes no M matched zero

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_anchor_gap_two_thirds

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_anchor_gap
