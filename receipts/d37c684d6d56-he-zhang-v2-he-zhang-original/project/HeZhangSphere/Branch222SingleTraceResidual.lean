import HeZhangSphere.Parallel222SingleFractionUpper
import HeZhangSphere.Branch222WhiteBridge
import HeZhangSphere.Branch600Closure

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A balanced upper cut of one inward strand can only enclose a
singleton strict high region. The sole high vertex is black, belongs
to the first original layer above the cut, and is unchanged. -/
theorem balanced_one_trace_high_singleton
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun z => !R z))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i : Face G} (ir : c i ≠ c r) {f : Fin n → ℚ}
    (bands : InwardBands P r f) (uses : InwardUses P r i f) (fixedZero : ∀ v, level P r v = 0 → f v = 0)
    {s : Face G → Bool} {k l : ℕ} (positive : 0 < k) (stop : EndedRay P r l) (upper : l ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hit : ∃ x, Strict s (!s r) x ∧ (k : ℚ) < f x) :
    ∃ x, Strict s (!s r) x ∧ CenterPeak P r x ∧ P.part x = false ∧ level P r x = k+1 ∧ f x = initial P r x ∧
      (∀ y, Strict s (!s r) y → (k : ℚ) < f y → y = x) ∧
      (∀ y ∈ G.neighbors x, f y = (k : ℚ)) ∧
      ∀ y ∈ G.neighbors x, level P r y = k := by
  classical
  have bin := inward_history_binary P r bands
  obtain ⟨p,cast,div,width,flatWidth⟩ := bands.width P r bin fixedZero cut zero
  let R := highPart p s (!s r) k
  obtain ⟨x,xp,xh⟩ := hit
  have rx : R x = true := decide_eq_true ⟨(by rw [←cast] at xh; exact_mod_cast xh),xp⟩
  have offRoot {z : Fin n} (zr : z ∈ r.val) : R z = false := by
    apply decide_eq_false
    intro h
    have eq := h.2 r zr
    cases side : s r <;> simp [side] at eq
  obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp r.property) vr
  have complement : largeShore (fun z => !R z) :=
    ⟨a,b,by simp [offRoot (touch_ends ta).2],by simp [offRoot (touch_ends tb).2],ab⟩
  have lower := at_least_three_crossings (G := G) R ⟨x,rx⟩ ⟨v,offRoot vr⟩
  obtain ⟨m,per⟩ := div
  change boundaryLength (G := G) R = 3*m at per
  have ears := stop.ordinary_ear_count_at_or_above P r sq s upper
  have notSix : boundaryLength (G := G) R ≠ 6 := by
    intro six
    rcases bands (k+1) with clean|⟨a,d,h,w,mv,lh,lw,values⟩
    · have bound := flatWidth clean
      change boundaryLength (G := G) R ≤ 3*(Branch411.ordinaryEars P r s k).card at bound
      omega
    have hw : h ≠ w := unequal G (dartOf G mv.across)
    have changed : f h ≠ initial P r h := by rw [values h lh]; simp [hw]
    obtain ⟨q,t,b,z,mv',col,where'⟩ := uses c proper h changed
    have col' := (inward_color_unique P r c proper mv mv' (.inl rfl) where').trans col
    exact no_six_inward_of_separation P r bands bin cast cut zero six sq positive stop upper mv lh values
      c proper (fun eq => ir (col'.symm.trans eq)) separated noThree
  have three : boundaryLength (G := G) R = 3 := by
    change boundaryLength (G := G) R ≤ 3*((Branch411.ordinaryEars P r s k).card+1) at width
    exact (show boundaryLength (G := G) R = 3 by omega)
  have single (y : Fin n) (ry : R y = true) : y = x := by
    apply Classical.byContradiction
    intro ne
    exact noThree ⟨R,three,⟨y,x,ry,rx,ne⟩,complement⟩
  have unique (y : Fin n) (yp : Strict s (!s r) y) (yh : (k : ℚ) < f y) : y = x :=
    single _ (decide_eq_true ⟨by rw [←cast] at yh; exact_mod_cast yh,yp⟩)
  let mask (z : Fin n) : ℕ := if f z = (k : ℚ) then 0 else 1
  have bd : BoundaryAt s mask 0 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have adjacentValue (y : Fin n) (xy : y ∈ G.neighbors x) : f y = (k : ℚ) := by
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
    apply le_antisymm
    · apply le_of_not_gt
      intro hh
      have pure := (xp g xg) ▸ strict_off_level bd (show mask y ≠ 0 by simp [mask,hh.ne']) yg
      exact (unequal G (dartOf G xy)) (unique y pure hh).symm
    · apply le_of_not_gt
      intro lo
      have sg := bands.low_shore P r cut y lo g yg
      have bad := sg.symm.trans (xp g xg)
      cases side : s r <;> simp [side] at bad
  obtain ⟨y,xy⟩ : ∃ y, y ∈ G.neighbors x := by
    obtain ⟨L⟩ := link_exists (G := G) x
    exact ⟨L.nbr 0,L.adjacent 0⟩
  have value := adjacentValue y xy
  let e := undirected (dartOf G xy)
  have loadEq : load P f e = if P.part x then f y-f x else f x-f y := by
    have flip := P.cross _ _ xy
    unfold load src dst
    rw [show e.val.val = edge x y from edge_pair _]
    unfold edge
    split <;> cases co : P.part x <;> simp [co,flip]
  have black : P.part x = false := by
    cases co : P.part x
    · rfl
    · have b := bin e
      rw [loadEq,co,value] at b
      rcases b with h|h <;> simp at h <;> linarith
  have xValue : f x = (k : ℚ)+1 := by
    have b := bin e
    rw [loadEq,black,value] at b
    rcases b with h|h <;> simp at h <;> linarith
  have unchanged : f x = initial P r x := by
    apply Classical.byContradiction
    intro changed
    obtain ⟨a,d,b,w,mv,col,position⟩ := uses c proper x changed
    have xb : x = b := position.resolve_right (fun eq => by simp [eq,mv.white] at black)
    subst b
    have lowerX := (bands.range P r x).resolve_left changed
    have xLevel : level P r x = k+2 := by
      have arith : (level P r x : ℚ) = (k : ℚ)+2 := by unfold initial at lowerX; linarith
      exact_mod_cast arith
    have wLevel := mv.flat.symm.trans xLevel
    have tooSmall := adjacentValue w mv.across
    rcases bands.range P r w with a|a <;> rw [initial,wLevel] at a <;> push_cast at a <;> linarith
  have xLevel : level P r x = k+1 := by
    rw [unchanged,initial] at xValue
    exact_mod_cast xValue
  have neighborLevel (y : Fin n) (xy : y ∈ G.neighbors x) : level P r y = k := by
    rcases level_step r xy black with equal|previous
    · have yl : level P r y = k+1 := by omega
      have yVal := adjacentValue y xy
      have white : P.part y = true := by simp [P.cross _ _ xy,black]
      rcases bands (k+1) with clean|⟨a,d,b,w,mv,lb,lw,values⟩
      · have eq := clean y yl
        rw [yVal,initial,yl,Nat.cast_succ] at eq
        linarith
      have yb : y ≠ b := fun eq => by simp [eq,mv.start.black] at white
      have yw : y = w := by
        apply Classical.byContradiction
        intro ne
        have keep := values y yl
        rw [yVal,initial,yl,if_neg yb,if_neg ne,Nat.cast_succ] at keep
        linarith
      subst y
      have xb : x ≠ b := by
        intro eq
        have moved := values x xLevel
        have xw : x ≠ w := fun h => by simp [h,mv.white] at black
        rw [unchanged,if_pos eq,if_neg xw] at moved
        linarith
      have outside := ((mv.tips P r d).2.mpr rfl).2
      have wx := G.symmetric _ _ xy
      have xd := (touch_ends (Branch411.external_touch mv.target (G.symmetric _ _ mv.across) outside wx xb)).2
      obtain ⟨q,t,qt,tq,tt⟩ := two_neighbors (List.mem_toFinset.mp d.property) mv.target
      obtain ⟨z,zd,wz,zx⟩ : ∃ z, z ∈ d.val ∧ z ∈ G.neighbors w ∧ z ≠ x := by
        by_cases eq : q = x
        · exact ⟨t,(touch_ends tt).2,touch_adj (List.mem_toFinset.mp d.property) tt,fun e => qt (eq.trans e.symm)⟩
        · exact ⟨q,(touch_ends tq).2,touch_adj (List.mem_toFinset.mp d.property) tq,eq⟩
      have zb : z ≠ b := fun eq => outside (eq ▸ zd)
      have zw : z ≠ w := (unequal G (dartOf G wz)).symm
      have zl := (mv.whiteLegs z wz zb).trans lw
      have zH : f z = (k : ℚ)+1 := by simp [values z zl,zb,zw,initial,zl]
      have zPure : Strict s (!s r) z := (xp _ xd) ▸ strict_off_level bd (by simp [mask,zH]) zd
      exact False.elim (zx (unique z zPure (by rw [zH]; linarith)))
    · omega
  have xHeight : height P r (center x) = 6*(k+1)+2 := by
    have hm := height_mod P r (center x)
    simp [phase,black] at hm
    unfold level at xLevel
    omega
  have whiteHeight (y : Fin n) (xy : y ∈ G.neighbors x) : height P r (center y) = 6*k+4 := by
    have lev := neighborLevel y xy
    have white : P.part y = true := by simp [P.cross _ _ xy,black]
    have hm := height_mod P r (center y)
    simp [phase,white] at hm
    unfold level at lev
    omega
  have peak : CenterPeak P r x := by
    constructor
    · intro g xg
      obtain ⟨y,_,_,xy,_⟩ := two_neighbors (List.mem_toFinset.mp g.property) xg
      have wh := whiteHeight y (touch_adj (List.mem_toFinset.mp g.property) xy)
      have white : P.part y = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) xy),black]
      have rad := height_of_radius P r (touch_ends xy).2
      simp [phase,white,wh] at rad
      omega
    · intro y hy
      have := whiteHeight y hy
      omega
  exact ⟨x,xp,peak,black,xLevel,unchanged,unique,adjacentValue,neighborLevel⟩

/-- A matched balanced upper cut of one inward strand is impossible.
If its high part is a singleton, matching that peak forces a second
strictly high black vertex through the only lowered rhombus. -/
theorem no_matched_balanced_one_trace_upper
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun z => !R z))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i : Face G} (ir : c i ≠ c r) {f : Fin n → ℚ}
    (bands : InwardBands P r f) (uses : InwardUses P r i f) (fixedZero : ∀ v, level P r v = 0 → f v = 0)
    {s : Face G → Bool} {k l : ℕ} (positive : 0 < k) (stop : EndedRay P r l) (upper : l ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hit : ∃ x, Strict s (!s r) x ∧ (k : ℚ) < f x)
    (M : Perfect G) (keeps : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x)) : False := by
  classical
  obtain ⟨x,xp,peak,bx,lx,_,only,_,oldNeighbor⟩ := balanced_one_trace_high_singleton P r sq separated noThree c proper ir
    bands uses fixedZero positive stop upper cut zero hit
  let y := M.mate x
  have xy : y ∈ G.neighbors x := M.adjacent x
  have yx := G.symmetric _ _ xy
  have yp : Strict s (!s r) y := keeps x xp
  have wy : P.part y = true := by simp [P.cross _ _ xy,bx]
  have xh : height P r (center x) = 6*(k+1)+2 := by
    have mod := height_mod P r (center x)
    simp [phase,bx] at mod
    unfold level at lx
    omega
  have ly := oldNeighbor y xy
  have high (q : Face G) (yq : y ∈ q.val) : 6*k+4 < height P r (corner q) := by
    have mod := height_mod P r (corner q)
    simp only [phase] at mod
    apply lt_of_not_ge
    intro small
    have bound : height P r (corner q) ≤ 6*k := by omega
    have low := inward_low_corner P r bands cut (g := q) bound
    have bad := low.symm.trans (yp q yq)
    cases root : s r <;> simp [root] at bad
  obtain ⟨L⟩ := link_exists (G := G) y
  obtain ⟨j,jx⟩ := L.neighbors x yx
  let q := L.face j
  have yq : y ∈ q.val := L.incident j
  have xq : x ∉ q.val := by
    intro on
    exact ((L.touches j j).mp (Disk.facial_induced (L.adjacent j) yq (jx.symm ▸ on))) rfl
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp q.property) yq
  have ya := touch_adj (List.mem_toFinset.mp q.property) ta
  have yb := touch_adj (List.mem_toFinset.mp q.property) tb
  have ba : P.part a = false := by simp [P.cross _ _ ya,wy]
  have bb : P.part b = false := by simp [P.cross _ _ yb,wy]
  obtain ⟨z,yz,bz,lz,zx⟩ : ∃ z, z ∈ G.neighbors y ∧ P.part z = false ∧ level P r z = k+1 ∧ z ≠ x := by
    have ha := level_step r (G.symmetric _ _ ya) ba
    have hb := level_step r (G.symmetric _ _ yb) bb
    by_cases la : level P r a = k+1
    · exact ⟨a,ya,ba,la,fun eq => xq (eq ▸ (touch_ends ta).2)⟩
    have ka : level P r a = k := by omega
    have lb : level P r b = k+1 := by
      by_cases low : level P r b = k
      · exact False.elim (ab (low_white_unique_black_neighbor P r high ya yb ba bb ka low))
      · omega
    exact ⟨b,yb,bb,lb,fun eq => xq (eq ▸ (touch_ends tb).2)⟩
  let mask (z : Fin n) : ℕ := if f z = (k : ℚ) then 0 else 1
  have bd : BoundaryAt s mask 0 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have zVal : f z = (k : ℚ) := by
    obtain ⟨g,_,_,yg,zg,_,_⟩ := edge_faces yz
    have ge : (k : ℚ) ≤ f z := by
      rcases bands.range P r z with a|a <;> simp [initial,lz] at a <;> linarith
    apply le_antisymm _ ge
    apply le_of_not_gt
    intro gt
    have pure := (yp g yg) ▸ strict_off_level bd (show mask z ≠ 0 by simp [mask,gt.ne']) zg
    exact zx (only z pure gt)
  rcases bands (k+1) with clean|⟨a,d,j,w,mv,lj,lw,values⟩
  · have eq := clean z lz
    rw [zVal,initial,lz,Nat.cast_succ] at eq
    linarith
  have zw : z ≠ w := fun eq => by simp [eq,mv.white] at bz
  have zj : z = j := by
    apply Classical.byContradiction
    intro ne
    have eq := values z lz
    rw [zVal,if_neg ne,if_neg zw,initial,lz,Nat.cast_succ] at eq
    linarith
  subst j
  obtain ⟨g,zg,yg,wg⟩ := neighbours_face (G.symmetric _ _ yz) mv.across
  obtain ⟨v,t,vt,tv,tt⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
  obtain ⟨a,ag,wa,az⟩ : ∃ a, a ∈ g.val ∧ a ∈ G.neighbors w ∧ a ≠ z := by
    by_cases vz : v = z
    · exact ⟨t,(touch_ends tt).2,touch_adj (List.mem_toFinset.mp g.property) tt,fun eq => vt (vz.trans eq.symm)⟩
    · exact ⟨v,(touch_ends tv).2,touch_adj (List.mem_toFinset.mp g.property) tv,vz⟩
  have aw : a ≠ w := (unequal G (dartOf G wa)).symm
  have la := (mv.whiteLegs a wa az).trans lw
  have aVal : f a = (k : ℚ)+1 := by simp [values a la,az,aw,initial,la]
  have ah : (k : ℚ) < f a := by rw [aVal]; linarith
  have ap : Strict s (!s r) a := (yp _ yg) ▸ strict_off_level bd (show mask a ≠ 0 by simp [mask,ah.ne']) ag
  have ax := only a ap ah
  have impossible := peak.2 w (ax ▸ G.symmetric _ _ wa)
  have mod := height_mod P r (center w)
  simp [phase,mv.white] at mod
  unfold level at lw
  omega

/-- Discarding an inward history that is unchanged at all cut endpoints
in the next old band preserves the missed cut and its strictly high
witness, which contradicts the matching exclusion for one strand. -/
theorem no_matched_balanced_pair_cut_one_contact
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun z => !R z))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r)
    {f g : Fin n → ℚ} (fi : InwardBands P r f) (gj : InwardBands P r g)
    (fc : InwardUses P r i f) (gc : InwardUses P r j g)
    {s : Face G → Bool} {k l : ℕ} (positive : 0 < k) (stop : EndedRay P r l) (upper : l ≤ k)
    (fixedZero : ∀ v, level P r v = 0 → combine (initial P r) f g v = 0)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → ∀ v, atVertex v e →
      level P r v = k+1 → g v = initial P r v)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (initial P r) f g (src G e) = (k : ℚ) ∧ combine (initial P r) f g (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0)
    (hit : ∃ x, Strict s (!s r) x ∧ (k : ℚ) < combine (initial P r) f g x)
    (M : Perfect G) (keeps : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x)) : False := by
  have fCut (e : Edge G) (diff : s (left G e) ≠ s (right G e)) :
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ) := by
    have value {v} (on : atVertex v e) (bv : combine (initial P r) f g v = (k : ℚ)) : f v = (k : ℚ) := by
      rcases gj.range P r v with old|new
      · simpa [combine,old] using bv
      have fOld := (PairBands.disjoint P r c proper ij fc gc v).resolve_right (by linarith)
      have eq : (level P r v : ℚ) = (k : ℚ)+1 := by simp [combine,fOld,new,initial] at bv; linarith
      have lev : level P r v = k+1 := by exact_mod_cast eq
      exact False.elim (by linarith [flat e diff v on lev])
    exact ⟨value (.inl rfl) (cut e diff).1,value (.inr rfl) (cut e diff).2⟩
  have initZero (v : Fin n) (lv : level P r v = 0) : f v = 0 := by
    rcases fi.range P r v with keep|changed
    · simpa [initial,lv] using keep
    have gOld := (PairBands.disjoint P r c proper ij fc gc v).resolve_left (by linarith)
    simpa [combine,gOld] using fixedZero v lv
  obtain ⟨x,xp,xh⟩ := hit
  have hf : (k : ℚ) < f x := by
    change (k : ℚ) < f x + g x - initial P r x at xh
    rcases gj.range P r x with a|a <;> linarith
  exact no_matched_balanced_one_trace_upper P r sq separated noThree c proper ir fi fc initZero
    positive stop upper fCut zero ⟨x,xp,hf⟩ M keeps

#print axioms balanced_one_trace_high_singleton
#print axioms no_matched_balanced_one_trace_upper
#print axioms no_matched_balanced_pair_cut_one_contact
end HeZhang.FacialMap.Sphere.Branch222
