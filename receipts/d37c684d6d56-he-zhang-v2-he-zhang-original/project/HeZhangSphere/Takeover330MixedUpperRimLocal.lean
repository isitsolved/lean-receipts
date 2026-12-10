import HeZhangSphere.Takeover330MixedRegularBalance

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private at_load from HeZhangSphere.Branch600Repair
open private onlyBand onlyBand_fixed onlyBand_moved occupancy_at_adjacent_bands source_height
  from HeZhangSphere.Branch330MixedRecordedChain
open private occupancy_congr_on level_at_face from HeZhangSphere.Branch330MixedRecorded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The actual strict ear in the integer arrival band is its low wedge. -/
theorem mixed_integer_rim_ear_is_low_wedge {t : Face G} {w : Fin n}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (frac : Critical P r (center w)) {s : Face G → Bool} {k : ℕ}
    (rim : k+1 = height P r (corner t)/6) (above : level P r w ≤ k)
    {z : Fin n} (hit : z ∈ Branch411.ordinaryEars P r s k) :
    LowWedge P r t z ∧ Strict s (!s r) z := by
  classical
  obtain ⟨d,dr,db,ds,_⟩ := integer_ray_stop P r saddle
  obtain ⟨e,er,eb,es,low⟩ := fractional_ray_stop P r frac
  have de : d ≠ e := by rintro rfl; cases single_stop P r ds es
  obtain ⟨p,b,fan,ph,bz,zp⟩ := Branch411.ordinary_ear_fan P r hit
  obtain ⟨a,j,arm,ah⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j
  have ae : a ≠ e := by
    rintro rfl
    obtain ⟨g,zg,gh⟩ := low k above p b arm z bz zp
    exact (not_lt_of_ge gh) ((Finset.mem_filter.mp hit).2 g zg)
  have ad : a = d := by
    by_contra ne
    let roots := r.val.filter (fun v => !P.part v)
    have len : roots.length = 2 := by
      have total := (List.filter_append_perm P.part r.val).length_eq
      have white := face_whites P r
      simp only [List.length_append] at total
      unfold roots
      omega
    have member {v} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ roots := by
      simp [roots,vr,vb]
    have base := arm.base_fan P r
    have cap := packing_length [a,d,e] roots (by simp [ne,ae,de])
      (by simp [member base.2.1 base.1,member dr db,member er eb])
    simp [len] at cap
  subst a
  obtain ⟨i,q,u,path,stop⟩ := ds
  cases stop with
  | integer arr _ =>
    have rise := arr.unitRise
    have hq := arm_height P r path
    have ik : i = k := by omega
    subst i
    obtain ⟨rfl,rfl⟩ := arm.deterministic P r path
    obtain rfl := next_white_unique fan.2.1 bz arr.across zp arr.leftOld
    exact ⟨arr.wedge, (Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).2.1⟩

/-- A net occupancy loss at a corner forces a move out of it at its
own band, for any actual recorded inward arm. -/
theorem InwardBands.outgoing_of_loss {h : Fin n → ℚ} (arm : InwardBands P r h)
    {s : Face G} {k : ℕ} (height : height P r (corner s) = 6*(k+1))
    (loss : occupancyQ P h s < arity P r s) :
    ∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
      ∀ v, level P r v = k+1 →
        h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0) := by
  classical
  have pieces := occupancy_at_adjacent_bands P r (f := h) height
  have previous : (arity P r s : ℚ) ≤ occupancyQ P (onlyBand P r h k) s := by
    rcases arm k with fixed|⟨u,t,b,y,mv,bk,yk,values⟩
    · rw [onlyBand_fixed P r fixed,initial_occ P r]
    have ne : s ≠ u := by have hh := source_height P r mv bk; intro e; rw [←e,height] at hh; omega
    rw [onlyBand_moved P r bk yk values,mv.transfers P r,initial_occ P r,if_neg ne,sub_zero]
    split_ifs <;> linarith
  rcases arm (k+1) with fixed|⟨u,t,b,y,mv,bk,yk,values⟩
  · rw [onlyBand_fixed P r fixed,initial_occ P r] at pieces
    linarith
  have noTarget : s ≠ t := by
    intro e
    have rise := mv.rise
    have hh := source_height P r mv bk
    rw [←e,height,hh] at rise
    omega
  have same : u = s := by
    apply Classical.byContradiction
    intro ne
    rw [onlyBand_moved P r bk yk values,mv.transfers P r,initial_occ P r,if_neg noTarget,
      if_neg (Ne.symm ne)] at pieces
    linarith
  exact ⟨t,b,y,same ▸ mv,bk,values⟩

/-- With the anchor off the saddle, the occupancy loss identifies
the moving arm whenever the source ray stops before the saddle band. -/
theorem MixedRepairs.rim_has_saddle_move_of_anchor_off {s u : Face G}
    {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    {x : Fin n} (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (saddle : 2 ≤ arity P r s) (unit : occupancyQ P F s = 1)
    {k : ℕ} (above : level P r x ≤ k) (xs : x ∉ s.val) (rim : k+1 = height P r (corner s)/6) :
    (∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
      ∀ v, level P r v = k+1 →
        h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) ∨
    (∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
      ∀ v, level P r v = k+1 →
        z v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) := by
  classical
  have sHeight : height P r (corner s) = 6*(k+1) := by
    have hm := height_mod P r (corner s)
    simp [phase] at hm
    omega
  obtain ⟨_,ray⟩ := rep.source
  have fOcc : occupancyQ P f s = arity P r s := by
    rw [←initial_occ P r s]
    apply occupancy_congr_on P
    intro v mem
    have lo := (level_at_face P r mem sHeight).2
    exact (ray.invariants P r).2.1 v (by omega)
  rw [join,Branch222.anchor_occupancy,if_neg xs,add_zero,
    Branch222.combine_occupancy,Branch222.combine_occupancy,initial_occ, fOcc] at unit
  have mass : (2 : ℚ) ≤ arity P r s := by exact_mod_cast saddle
  by_cases decreased : occupancyQ P h s < arity P r s
  · exact .inl (InwardBands.outgoing_of_loss P r rep.aBands sHeight decreased)
  · exact .inr (InwardBands.outgoing_of_loss P r rep.bBands sHeight (by linarith))

/-- Above the anchor, the saddle's occupancy is reduced by one of
the two recorded inward arms. Its actual first move is determined
at the saddle band by that loss. -/
theorem MixedRepairs.upper_rim_has_saddle_move {s u : Face G}
    {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    {x : Fin n} (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (saddle : 2 ≤ arity P r s) (unit : occupancyQ P F s = 1)
    {k : ℕ} (above : level P r x < k) (rim : k+1 = height P r (corner s)/6) :
    (∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
      ∀ v, level P r v = k+1 →
        h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) ∨
    (∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
      ∀ v, level P r v = k+1 →
        z v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) := by
  classical
  have sHeight : height P r (corner s) = 6*(k+1) := by
    have hm := height_mod P r (corner s)
    simp [phase] at hm
    omega
  have xs : x ∉ s.val := by
    intro mem
    have lo := (level_at_face P r mem sHeight).2
    omega
  exact rep.rim_has_saddle_move_of_anchor_off P r anchor join saddle unit above.le xs rim

/-- A strict terminal white seals one black leg. The paired white
seals the diagonal because a disjoint inward arm cannot lower another
neighbor at that same level. Together these seal the saddle move. -/
theorem upper_rim_rollback_saddle_move
    {h z : Fin n → ℚ} (ah : InwardBands P r h) (az : InwardBands P r z)
    (disjoint : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    {s t : Face G} {b y v w : Fin n} (mv : Inward P r s t b y)
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    {k : ℕ} (rim : k+1 = height P r (corner s)/6)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
        h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool} (ear : v ∈ Branch411.ordinaryEars P r d k)
    (above : level P r w ≤ k)
    (cut : MixedLevelCut (Branch222.combine (initial P r) h z) d (k : ℚ)) :
    MixedLevelCut z d (k : ℚ) := by
  classical
  let H := Branch222.combine (initial P r) h z
  have byNe : b ≠ y := unequal G (dartOf G mv.across)
  have yb := mv.flat.symm.trans bk
  have yMove : h y = initial P r y - 1 := by simp [values y yb,byNe.symm]
  have yFixed : z y = initial P r y := (disjoint y).resolve_left (by linarith)
  have otherFixed {a : Fin n} (ya : a ∈ G.neighbors y) (ab : a ≠ b) :
      z a = initial P r a := by
    have ak := (mv.whiteLegs a ya ab).trans yb
    have ablack : P.part a = false := by simp [P.cross _ _ ya,mv.white]
    rcases az (k+1) with fixed|⟨q,t',b',y',mv',bb,yy,val⟩
    · exact fixed a ak
    have ay : a ≠ y' := fun e => by simp [e,mv'.white] at ablack
    have yn : y ≠ b' := fun eq => by have white := mv.white; simp [eq,mv'.start.black] at white
    have noPair : y ≠ y' := by
      intro same
      have down := val y yb
      simp only [if_neg yn,if_pos same,sub_zero] at down
      linarith
    have noBlack : a ≠ b' := by
      intro same
      have leg := mv'.blackLegs y (same ▸ G.symmetric _ _ ya) noPair
      omega
    simpa [noBlack,ay] using val a ak
  have gate {e : Edge G} (ye : atVertex y e) (cr : BondEdge d e) : atVertex b e := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,adj,ae,_⟩ := at_load P ye
    have ab : a ≠ b := fun eq => no (eq ▸ ae)
    have ay : a ≠ y := fun eq => (G.simple y).2 (eq ▸ adj)
    have ak := (mv.whiteLegs a adj ab).trans yb
    have aFixed : h a = initial P r a := by simpa [ab,ay] using values a ak
    have off : H a = (k : ℚ) := by
      rcases ae with eq|eq
      · exact eq ▸ (cut e cr).1
      · exact eq ▸ (cut e cr).2
    simp [H,Branch222.combine,aFixed,otherFixed adj ab,initial,ak,Nat.cast_add] at off
  have yOff : ∀ e : Edge G, atVertex y e → ¬BondEdge d e := by
    intro e ye cross
    have mem : e ∈ incidentBondEdges d y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross,ye⟩
    have atLeast : 1 < (incidentBondEdges d y).card := by
      have pos := Finset.card_pos.mpr ⟨e,mem⟩
      rcases even_boundary_degree d y with eq|eq <;> omega
    obtain ⟨i,im,j,jm,ij⟩ := Finset.one_lt_card.mp atLeast
    obtain ⟨_,iCut,iy⟩ := Finset.mem_filter.mp im
    obtain ⟨_,jCut,jy⟩ := Finset.mem_filter.mp jm
    exact ij (primal_pair_unique byNe.symm iy (gate iy iCut) jy (gate jy jCut))
  obtain ⟨tip,strict⟩ := mixed_integer_rim_ear_is_low_wedge P r sq saddle frac rim above ear
  have bv := touch_adj (List.mem_toFinset.mp s.property)
    (mixed_integer_terminal_touches_high P r sq saddle frac mv.start tip)
  have vy : v ≠ y := fun eq => (((mv.tips P r s).1.mpr rfl).2) (eq ▸ tip.1)
  have bOff : ∀ e : Edge G, atVertex b e → ¬BondEdge d e := by
    intro e be cross
    have mem : e ∈ incidentBondEdges d b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross,be⟩
    have atLeast : 1 < (incidentBondEdges d b).card := by
      have pos := Finset.card_pos.mpr ⟨e,mem⟩
      rcases even_boundary_degree d b with eq|eq <;> omega
    obtain ⟨i,im,j,jm,ij⟩ := Finset.one_lt_card.mp atLeast
    obtain ⟨_,iCut,ib⟩ := Finset.mem_filter.mp im
    obtain ⟨_,jCut,jb⟩ := Finset.mem_filter.mp jm
    obtain ⟨a,ba,ia,_⟩ := at_load P ib
    obtain ⟨c,bc,jc,_⟩ := at_load P jb
    have noY {e : Edge G} {z : Fin n} (ze : atVertex z e) (cr : BondEdge d e) : z ≠ y :=
      fun eq => yOff _ (eq ▸ ze) cr
    have noV {e : Edge G} {z : Fin n} (ze : atVertex z e) (cr : BondEdge d e) : z ≠ v := by
      intro eq
      have ve := eq ▸ ze
      exact cr ((strict _ (Branch222.endpoints_on_face ve (by simp [sides]))).trans
        (strict _ (Branch222.endpoints_on_face ve (by simp [sides]))).symm)
    have ac : a ≠ c := by
      intro eq
      exact ij (primal_pair_unique (unequal G (dartOf G ba)) ib ia jb (eq.symm ▸ jc))
    have cap := packing_length [a,c,v,y] (G.neighbors b)
      (by simp [ac,noY ia iCut,noY jc jCut,noV ia iCut,noV jc jCut,vy])
      (by simp [ba,bc,bv,mv.across])
    simp [G.cubic] at cap
  intro e cr
  have cancel (a : Fin n) (ae : atVertex a e) (atK : H a = (k : ℚ)) :
      z a = (k : ℚ) := by
    by_cases fixed : h a = initial P r a
    · simpa [H,Branch222.combine,fixed] using atK
    have down := (ah.range P r a).resolve_left fixed
    have zFix := (disjoint a).resolve_left fixed
    have ak : level P r a = k+1 := by
      unfold H Branch222.combine at atK
      rw [down,zFix,initial] at atK
      exact_mod_cast (show (level P r a : ℚ) = (k : ℚ)+1 by linarith)
    by_cases aB : a = b
    · exact (bOff e (aB ▸ ae) cr).elim
    by_cases aY : a = y
    · exact (yOff e (aY ▸ ae) cr).elim
    exact (fixed (by simpa [aB,aY] using values a ak)).elim
  exact ⟨cancel _ (.inl rfl) (cut e cr).1,cancel _ (.inr rfl) (cut e cr).2⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.upper_rim_has_saddle_move
#print axioms HeZhang.FacialMap.Sphere.Branch330.upper_rim_rollback_saddle_move
