import HeZhangSphere.Takeover330MixedOnlyBlackAnchor

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Both white neighbors on the low face of a negative black
anchor remain strict on the original far shore. -/
theorem negative_black_anchor_low_neighbors
    {u : Face G} {x v : Fin n} {d : Face G → Bool}
    (black : P.part x = false) (far : Strict d (!d r) x)
    (vu : v ∈ u.val) (vw : P.part v = true)
    (vRoot : ∀ g : Face G, v ∈ g.val → g ≠ u → d g = d r)
    (two : (Branch411.doubleCut_removed P r d u true).card = 2) :
    ∀ y ∈ G.neighbors x, y ∈ u.val → Strict d (!d r) y := by
  classical
  have no (g : Face G) (vg : v ∈ g.val) (gu : g ≠ u) : d g ≠ !d r := by
    rw [vRoot g vg gu]
    cases co : d r <;> simp [co]
  let W := Branch411.doubleCut_removed P r d u true
  let L := (u.val.filter P.part).toFinset
  have spec (i : Fin n) : i ∈ W ↔ i ∈ u.val ∧ P.part i = true ∧ Strict d (!d r) i := by
    simp [W,Branch411.doubleCut_removed,and_assoc]
  have vOff : v ∉ W := by
    intro hit
    obtain ⟨K⟩ := link_exists (G := G) v
    obtain ⟨i,ui⟩ := K.corners u vu
    let j : Fin 3 := i+1
    have ju : K.face j ≠ u := fun eq => by have h := K.faces (eq.trans ui.symm); omega
    exact no _ (K.incident j) ju ((spec v).mp hit |>.2.2 _ (K.incident j))
  intro y xy yu
  have yw : P.part y = true := by simp [P.cross _ _ xy,black]
  have yv : y ≠ v := by
    intro eq
    obtain ⟨a,b,ab,xa,va,xb,vb⟩ := edge_faces (eq ▸ xy)
    by_cases au : a = u
    · exact no b vb (fun bu => ab (au.trans bu.symm)) (far b xb)
    · exact no a va au (far a xa)
  by_contra yOff
  have notW : y ∉ W := fun mem => yOff ((spec y).mp mem).2.2
  have sub : insert y (insert v W) ⊆ L := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨by simp [L,yu,yw],Finset.insert_subset_iff.mpr ⟨by simp [L,vu,vw],?_⟩⟩
    intro p mem
    obtain ⟨pu,pw,_⟩ := (spec p).mp mem
    simp [L,pu,pw]
  have size := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem (by simp [yv,notW]),Finset.card_insert_of_not_mem vOff] at size
  change W.card + 1 + 1 ≤ L.card at size
  have max : L.card ≤ 3 := by
    rw [show L.card = (u.val.filter P.part).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp u.property)).1.filter _)]
    have h := face_whites P u
    have len := (G.facial _ (List.mem_toFinset.mp u.property)).2
    omega
  change W.card = 2 at two
  omega

/-- The port facing away from the excess face must use the next
original band because a second fan there would give a second fractional saddle. -/
theorem black_anchor_moved_port {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A)
    {x z : Fin n} {a t c : Face G} (geometry : TwoThirds P r a x z t)
    (cm : c.val ∈ C) (cx : x ∈ c.val)
    {F : Fin n → ℚ} (bin : Binary P F)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0))
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (small : ∀ d : Face G, height P r (corner d) ≤ 6*k → d ≠ a → s d = s r)
    (neighbors : ∀ y ∈ G.neighbors x, F y = (k : ℚ))
    (white : ∀ y ∈ G.neighbors x, y ∈ a.val → Strict s (!s r) y)
    (unique : ∀ v : Fin n, Critical P r (center v) → v = z) :
    ∃ (g d : Face G) (y b : Fin n),
      g ≠ c ∧ x ∈ g.val ∧ z ∈ g.val ∧ z ∈ c.val ∧
      Touch a.val x y ∧ Touch g.val x y ∧ Touch g.val y b ∧ Touch d.val y b ∧
      b ≠ x ∧ b ∉ a.val ∧ x ∉ d.val ∧ d ≠ a ∧
      6*k < height P r (corner g) ∧ 6*k < height P r (corner c) ∧
      6*k < height P r (corner d) ∧ Strict s (!s r) y ∧
      level P r y = k ∧ P.part b = false ∧ level P r b = k+1 ∧ F b = (k : ℚ) := by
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
      have two : TwoThirds P r f b y a :=
        ⟨newFan,G.symmetric _ _ by',yOff,ya,ba,aLevel.trans fLow.symm⟩
      exact False.elim (geometry.outside ((unique y (.inr ⟨f,b,a,two⟩)) ▸ ya))
    · simpa [oldY] using high
  exact ⟨g,d,y,b,gc,gx,gz,cz,xyA,xyG,ybG,ybD,bx,ba,xd,da,gHigh,cHigh,dHigh,yp,oldY,bb,oldB,pB⟩


/-- The excess face incident to the anchor has a high witness
other than the anchor itself. -/
theorem black_anchor_excess_high {x : Fin n} {F : Fin n → ℚ}
    {s : Face G → Bool} {k : ℕ} (bound : MixedLevelCut F s (k : ℚ))
    (full : ∀ e, atVertex x e → load P F e = 1)
    (black : P.part x = false) (px : F x = (k : ℚ)+1) (far : Strict s (!s r) x)
    {c : Face G} (cx : x ∈ c.val)
    (low : ∀ v ∈ c.val, v ≠ x → F v < (k : ℚ) → s c = s r) (two : occupancyQ P F c = 2) :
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
    have clash := (low v vc vx small).symm.trans (far c cx)
    cases sr : s r <;> simp [sr] at clash
  exact ⟨v,vc,⟨hi,far c cx ▸ pure⟩,vx⟩


end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.negative_black_anchor_low_neighbors
#print axioms HeZhang.FacialMap.Sphere.Branch330.black_anchor_moved_port

#print axioms HeZhang.FacialMap.Sphere.Branch330.black_anchor_excess_high
