import HeZhangSphere.Branch330InwardCut
import HeZhangSphere.Branch600Bands

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In the band just below one inward move, the lowered white vertex is
strict on the side of the upper corner. The other corners at the
lowered black vertex, apart from the lower corner, lie on that side. -/
theorem inward_belt_side {q p : Face G} {b w : Fin n} (mv : Inward P r q p b w)
    {f : Fin n → ℚ} {s : Face G → Bool} {k : ℕ} (lb : level P r b = k+1)
    (values : ∀ x, level P r x = k+1 →
      f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) :
    Strict s (s p) w ∧ ∀ g : Face G, b ∈ g.val → g ≠ q → s g = s p := by
  classical
  let mask (v : Fin n) : ℕ := if f v = (k : ℚ) then 1 else 0
  have bd : BoundaryAt s mask 1 := fun e diff => by
    simp [mask,(cut e diff).1,(cut e diff).2]
  have lw : level P r w = k+1 := mv.flat.symm.trans lb
  have fixed (v : Fin n) (wv : v ∈ G.neighbors w) (vb : v ≠ b) : f v ≠ (k : ℚ) := by
    have lv := (mv.whiteLegs v wv vb).trans lw
    have vw : v ≠ w := (unequal G (dartOf G wv)).symm
    rw [values v lv,initial,lv]
    simp [vb,vw]
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨i,pi⟩ := L.corners p mv.target
  have bp : b ∉ p.val := ((mv.tips P r p).2.mpr rfl).2
  obtain ⟨j,bj⟩ := L.neighbors b (G.symmetric _ _ mv.across)
  have ij : i = j := by
    by_cases same : i = j
    · exact same
    · exact False.elim (bp (pi ▸ bj ▸ (touch_ends ((L.touches i j).mpr same)).2))
  subst j
  have pure : Strict s (s p) w := by
    intro g wg
    obtain ⟨j,rfl⟩ := L.corners g wg
    obtain ⟨h,hi,hj⟩ := (by decide : ∀ i j : Fin 3, ∃ h, i ≠ h ∧ j ≠ h) i j
    let v := L.nbr h
    have vb : v ≠ b := fun eq => hi (L.nbrs (bj.trans eq.symm))
    have vg : v ∈ (L.face j).val := (touch_ends ((L.touches j h).mpr hj)).2
    have vp : v ∈ p.val := pi ▸ (touch_ends ((L.touches i h).mpr hi)).2
    have off : mask v ≠ 1 := by simp [mask,fixed v (L.adjacent h) vb]
    exact (strict_off_level bd off vp _ vg)
  refine ⟨pure,fun g bg gq => pure g ?_⟩
  by_cases hit : w ∈ g.val
  · exact hit
  · exact False.elim (gq ((mv.tips P r g).1.mp ⟨bg,hit⟩))

/-- The constant-level cut just below an inward move is a cut of the
original distance exactly when its two actual same-color corners stay
on the same side. This also applies when higher bands have been moved. -/
theorem inward_belt_original_iff {q p : Face G} {b w : Fin n} (mv : Inward P r q p b w)
    {f : Fin n → ℚ} (bands : InwardBands P r f)
    {s : Face G → Bool} {k : ℕ} (lb : level P r b = k+1)
    (values : ∀ x, level P r x = k+1 →
      f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) :
    BoundaryAt s (level P r) k ↔ s q = s p := by
  classical
  obtain ⟨white,black⟩ := inward_belt_side P r mv lb values cut
  constructor
  · intro old
    obtain ⟨g,h,ne,bg,wg,bh,wh⟩ := edge_faces mv.across
    have gs := white g wg
    exact (strict_off_level old (by omega : level P r b ≠ k) bg q mv.start.onFace).trans gs
  · intro same
    have bp : Strict s (s p) b := by
      intro g bg
      by_cases gq : g = q
      · exact gq.symm ▸ same
      · exact black g bg gq
    have oldLevel {v : Fin n} (fv : f v = (k : ℚ)) (vb : v ≠ b) (vw : v ≠ w) :
        level P r v = k := by
      rcases bands.range P r v with flat | down
      · change f v = (level P r v : ℚ) at flat
        exact_mod_cast flat.symm.trans fv
      · have lev : level P r v = k+1 := by
          change f v = (level P r v : ℚ)-1 at down
          exact_mod_cast (show (level P r v : ℚ) = ((k+1 : ℕ) : ℚ) by push_cast; linarith)
        rw [values v lev,initial,lev] at fv
        simp [vb,vw] at fv
    intro e diff
    have off (v : Fin n) (inc : atVertex v e) (pure : Strict s (s p) v) : False := by
      obtain ⟨xl,yl⟩ := side_contains (e := e) (f := left G e) (by simp [sides])
      obtain ⟨xr,yr⟩ := side_contains (e := e) (f := right G e) (by simp [sides])
      rcases inc with h|h
      · exact diff ((pure _ (h ▸ xl)).trans (pure _ (h ▸ xr)).symm)
      · exact diff ((pure _ (h ▸ yl)).trans (pure _ (h ▸ yr)).symm)
    exact ⟨oldLevel (cut e diff).1 (fun h => off b (Or.inl h) bp)
      (fun h => off w (Or.inl h) white),
      oldLevel (cut e diff).2 (fun h => off b (Or.inr h) bp)
        (fun h => off w (Or.inr h) white)⟩


/-- An ordinary ear at the level immediately before a double terminal
belongs to one of its two arrival wedges. This uses the original heights
and applies even when the cut is measured in a repaired potential. -/
theorem double_integer_belt_ear {q : Face G} (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r q) {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r q x) (wy : LowWedge P r q y)
    {s : Face G → Bool} {k : ℕ} (heightQ : height P r (corner q) = 6*(k+1))
    {z : Fin n} (hit : z ∈ Branch411.ordinaryEars P r s k) :
    z = x ∨ z = y := by
  obtain ⟨a,ar,ab,ea⟩ := saddle_wedge_on_terminal_arm P r saddle wx
  obtain ⟨b,br,bb,eb⟩ := saddle_wedge_on_terminal_arm P r saddle wy
  have ne : a ≠ b := fun eq => xy (terminal_unique P r ea (eq.symm ▸ eb)).2
  obtain ⟨g,v,fan,hg,vz,zg⟩ := Branch411.ordinary_ear_fan P r hit
  obtain ⟨c,j,path,ht⟩ := every_fan_on_arm P r fan
  have base := path.base_fan P r
  have jk : j = k := by omega
  subst j
  let roots := r.val.filter (fun v => !P.part v)
  have len : roots.length = 2 := by
    have tot := (List.filter_append_perm P.part r.val).length_eq
    have wh := face_whites P r
    simp only [List.length_append] at tot
    unfold roots
    omega
  have mem {v : Fin n} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ roots := by
    simp [roots,vr,vb]
  have origin : c = a ∨ c = b := by
    by_contra! no
    have nd : [a,b,c].Nodup := by simp [ne,no.1.symm,no.2.symm]
    have packed := packing_length _ roots nd (by simp [mem ar ab,mem br bb,mem base.2.1 base.1])
    simp [len] at packed
  have identify {d w : Fin n} (end' : ArmEnds P r d q w)
      (same : Arm P r d k g v) : z = w := by
    obtain ⟨j,p,u,arm,arr,_⟩ := end'
    have h := arm_height P r arm
    have rise := arr.unitRise
    have jk : j = k := by omega
    subst j
    obtain ⟨rfl,rfl⟩ := same.deterministic P r arm
    exact next_white_unique fan.2.1 vz arr.across zg arr.leftOld
  rcases origin with rfl|rfl
  · exact Or.inl (identify ea path)
  · exact Or.inr (identify eb path)

/-- Both low white wedges at a double saddle exhaust its low white
centroids, even when the saddle face itself is a square. -/
theorem double_integer_low_white {q : Face G} (sq : r.val.length = 4)
    {x y : Fin n} (xy : x ≠ y) (wx : LowWedge P r q x) (wy : LowWedge P r q y)
    {z : Fin n} (zq : z ∈ q.val) (zw : P.part z = true)
    (lo : height P r (center z) < height P r (corner q)) : z = x ∨ z = y := by
  have qm := List.mem_toFinset.mp q.property
  have none : lows P r q false = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => by
    obtain ⟨bq,black,h⟩ : b ∈ q.val ∧ P.part b = false ∧ height P r (center b) < height P r (corner q) := by
      simpa [lows,below,and_assoc] using hb
    obtain ⟨a,d,ad,ta,td⟩ := two_neighbors qm bq
    have aw : P.part a = true := by simp [P.cross _ _ (touch_adj qm ta),black]
    have dw : P.part d = true := by simp [P.cross _ _ (touch_adj qm td),black]
    have clash {v : Fin n} (touch : Touch q.val b v) {w : Fin n} (wed : LowWedge P r q w) : v ≠ w := by
      rintro rfl
      exact (not_lt_of_ge (wed.2.2.2 _ touch.symm).le) h
    have packed := packing_length [a,d,x,y] (q.val.filter P.part)
      (by simp [xy,ad,clash ta wx,clash td wx,clash ta wy,clash td wy])
      (by simp [(touch_ends ta).2,(touch_ends td).2,aw,dw,wx.1,wy.1,wx.2.1,wy.2.1])
    have whites := face_whites P q
    have len := (G.facial _ qm).2
    simp only [List.length_cons,List.length_nil] at packed
    omega)
  have bound := arity_le_two P r sq q
  simp only [arity,none,List.length_nil,Nat.sub_zero] at bound
  have xm : x ∈ lows P r q true := by simp [lows,below,wx.1,wx.2.1,wx.2.2.1]
  have ym : y ∈ lows P r q true := by simp [lows,below,wy.1,wy.2.1,wy.2.2.1]
  have zm : z ∈ lows P r q true := by simp [lows,below,zq,zw,lo]
  by_contra! nz
  have pack := packing_length [x,y,z] (lows P r q true)
    (by simp [xy,nz.1.symm,nz.2.symm]) (by simp [xm,ym,zm])
  simp only [List.length_cons,List.length_nil] at pack
  omega

/-- If the lower and upper corners are separated in the belt below
the double terminal, both candidate ordinary ears are mixed. -/
theorem double_integer_belt_no_ears_of_split {q p : Face G} {b w : Fin n}
    (mv : Inward P r q p b w) (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r q) {x y : Fin n} (xy : x ≠ y)
    (wx : LowWedge P r q x) (wy : LowWedge P r q y)
    {f : Fin n → ℚ} {s : Face G → Bool} {k : ℕ} (lb : level P r b = k+1)
    (values : ∀ x, level P r x = k+1 →
      f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (split : s q ≠ s p) : Branch411.ordinaryEars P r s k = ∅ := by
  classical
  have heightQ : height P r (corner q) = 6*(k+1) := by
    have band := (mv.band P r).1
    have m := height_mod P r (corner q)
    simp [phase] at m
    omega
  have black := (inward_belt_side P r mv lb values cut).2
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors qm mv.start.onFace
  have identify {z : Fin n} (tz : Touch q.val b z) : z = x ∨ z = y := by
    have zw : P.part z = true := by simp [P.cross _ _ (touch_adj qm tz),mv.start.black]
    exact double_integer_low_white P r sq xy wx wy (touch_ends tz).2 zw (mv.start.low _ tz)
  have mixed {z : Fin n} (tz : Touch q.val b z) : ¬Strict s (!s r) z := by
    intro pure
    obtain ⟨i,j,ij,bi,zi,bj,zj⟩ := edge_faces (touch_adj qm tz)
    obtain ⟨g,gq,bg,zg⟩ : ∃ g : Face G, g ≠ q ∧ b ∈ g.val ∧ z ∈ g.val := by
      by_cases iq : i = q
      · exact ⟨j,fun jq => ij (iq.trans jq.symm),bj,zj⟩
      · exact ⟨i,iq,bi,zi⟩
    exact split ((pure q (touch_ends tz).2).trans ((pure g zg).symm.trans (black g bg gq)))
  have both (z : Fin n) (which : z = x ∨ z = y) : z = u ∨ z = v := by
    rcases identify tu with ux|uy <;> rcases identify tv with vx|vy
    · exact False.elim (uv (ux.trans vx.symm))
    · exact which.imp (fun h => h.trans ux.symm) (fun h => h.trans vy.symm)
    · exact (which.imp (fun h => h.trans vx.symm) (fun h => h.trans uy.symm)).symm
    · exact False.elim (uv (uy.trans vy.symm))
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hit
  have pure := (Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).2.1
  rcases both z (double_integer_belt_ear P r sq saddle xy wx wy heightQ hit) with rfl|rfl
  · exact mixed tu pure
  · exact mixed tv pure


/-- An inward strand lies on one side of any original constant-level
cut below its starting corner. Consecutive corners share an intermediate
face across the two high centroids of the move. -/
theorem inward_strand_same_side {q p : Face G} (strand : Strand P r q (corner p))
    {s : Face G → Bool} {k : ℕ} (old : BoundaryAt s (level P r) k)
    (above : 6*(k+1) ≤ height P r (corner q)) : s q = s p := by
  generalize eq : corner p = dst at strand
  induction strand with
  | peak z =>
    cases eq
    rfl
  | blackEnd | whiteEnd => cases eq
  | @extend a d b w z mv tail ih =>
    have band := mv.band P r
    have rise := mv.rise
    have bne : level P r b ≠ k := by omega
    have wne : level P r w ≠ k := by omega
    obtain ⟨g,h,gh,bg,wg,bh,wh⟩ := edge_faces mv.across
    have start := strict_off_level old bne bg a mv.start.onFace
    have target := strict_off_level old wne wg d mv.target
    have last : s d = s p := by apply ih <;> first | exact eq | omega
    exact (start.trans target.symm).trans last

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_belt_side
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_belt_original_iff

#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_belt_ear
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_low_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_belt_no_ears_of_split

#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_strand_same_side
