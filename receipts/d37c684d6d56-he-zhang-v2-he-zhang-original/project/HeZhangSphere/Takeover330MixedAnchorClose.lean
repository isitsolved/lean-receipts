import HeZhangSphere.Takeover330MixedAnchorRimBlack

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private level_at_face from HeZhangSphere.Branch330MixedRecorded
open private mixed_inward_value from HeZhangSphere.Parallel330MixedHigh

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 1800000 in
/-- The last negative black-anchor rollback is impossible on the
actual omitted cut. The black port accounts for a lowered white,
and an ordinary ear, when present, accounts for a different black.
The resulting six-edge shore cannot hit both fractional regions
and still contain the two high legs of a strict lowered white. -/
theorem no_mixed_negative_black_anchor
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {s u c : Face G} {v x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) (saddle : 2 ≤ arity P r s)
    (frac : Critical P r (center v))
    (anchor : level P r x = height P r (corner u)/6)
    (ur : u ≠ r) (wBand : level P r v = level P r x)
    (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (cm : c.val ∈ C) (xc : x ∈ c.val)
    (bin : Binary P F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0))
    {d : Face G → Bool} (pos : 0 < level P r x)
    (near : height P r (corner s)/6 ≤ level P r x+1)
    (cut : MixedLevelCut F d (level P r x : ℚ))
    {M : Perfect G} (rollback : BlackAnchorRollback P r u x h z F d M) : False := by
  classical
  let k := level P r x
  let S := Branch411.restoreRoot r d u
  let H := Branch222.combine (initial P r) h z
  obtain ⟨w,t,two,far,_,_,whiteCount,Scut,neg,coverage,shape⟩ := rollback
  have actual : Critical P r (center w) := .inr ⟨u,x,t,two⟩
  have oneFrac := mixed_fractional_saddle_unique P r sq saddle actual
  have wHeight : height P r (center w) = 6*k+4 := by
    obtain ⟨_,j,_,hu,hw⟩ := two_thirds_trace P r two
    change k = _ at anchor
    omega
  have uHeight : height P r (corner u) = 6*k := by
    have mod := height_mod P r (corner u)
    simp [phase] at mod
    change k = _ at anchor
    omega
  let U (q : Site G) := height P r (center w) < height P r q
  have highCenter {i : Fin n} (hi : k < level P r i) : U (center i) := by
    unfold U
    rw [wHeight]
    unfold level at hi
    omega
  have highCorner {g : Face G} (hi : 6*k < height P r (corner g)) : U (corner g) := by
    have hm := height_mod P r (corner g)
    simp [phase] at hm
    unfold U
    rw [wHeight]
    omega
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have uRoot := fan_root_color P r col proper two.fan
  have sRoot := saddle_root_color P r col proper saddle
  have cOff : ∀ q : Face G, col q = col r → q ≠ c := by
    intro q cq eq
    have a : c.val ∈ A := main_class_A_iff.mp ((eq ▸ cq).trans (main_class_A_iff.mpr ra))
    exact (main_C_not_AB part cm).1 a
  have sUnit : occupancyQ P F s = 1 := by rw [occ,if_neg (cOff s sRoot),add_zero]
  have uUnit : occupancyQ P F u = 1 := by rw [occ,if_neg (cOff u uRoot),add_zero]
  have uCap := fan_low_whites P r two.fan
  have uRegular : arity P r u ≤ 1 := by unfold arity; omega
  have fixed := rep.integer_arm_fixes_terminal P r saddle sq ur uRegular uCap anchor two.fan.2.1
    join sUnit uUnit col proper
  obtain ⟨m,ray⟩ := rep.source
  have fHigh {i : Fin n} (ik : k ≤ level P r i) : f i = initial P r i :=
    (ray.invariants P r).2.1 i (by omega)
  have equalHigh {i : Fin n} (ix : i ≠ x) (ik : k ≤ level P r i) : F i = H i := by
    simp [join,anchorPotential,ix,H,Branch222.combine,fHigh ik]
  have px : F x = (k : ℚ)+1 := by
    have zFixed := rep.bLow x anchor.le
    simp [join,anchorPotential,Branch222.combine,two.fan.1,signed,
      fHigh (show k ≤ level P r x from le_rfl),fixed x two.fan.2.1,zFixed,initial,k]
  have neighbors (i : Fin n) (xi : i ∈ G.neighbors x) : F i = (k : ℚ) := by
    let e := undirected (dartOf G xi)
    have white : P.part i = true := by simp [P.cross _ _ xi,two.fan.1]
    have pair : e.val.val = edge x i := edge_pair _
    have inc : atVertex x e := by
      unfold atVertex src dst
      rw [pair]
      unfold edge
      split <;> simp
    have loadEq : load P F e = F x-F i := by
      unfold load src dst
      rw [pair]
      unfold edge
      split <;> simp [two.fan.1,white]
    have one := full e inc
    rw [loadEq,px] at one
    linarith
  obtain ⟨small,i,iu,iw,_,iRoot⟩ := rep.anchor_low_source_profile P r anchor pos join cut
  have white := negative_black_anchor_low_neighbors P r two.fan.1 far iu iw iRoot whiteCount
  obtain ⟨g,j,y,b,gc,xg,wg,wc,xy,yG,yb,yJ,bx,bu,xj,ju,gHigh,cHigh,jHigh,yPure,yk,bb,bk,bValue⟩ :=
    black_anchor_moved_port P r part ac bc cc ra two cm xc bin full occ rfl small neighbors white oneFrac
  have gy := (touch_ends yG).2
  have jy := (touch_ends yJ).1
  have yu := (touch_ends xy).2
  have gb := (touch_ends yb).2
  have jb := (touch_ends yJ).2
  have gu : g ≠ u := fun eq => two.outside (eq ▸ wg)
  have gj : g ≠ j := fun eq => xj (eq ▸ xg)
  have cu : c ≠ u := fun eq => cOff u uRoot eq.symm
  have jFar : S j = !S r := by simpa [S,Branch411.restoreRoot,ju] using yPure j jy
  have gFar : S g = !S r := by simpa [S,Branch411.restoreRoot,gu] using far g xg
  have cFar : S c = !S r := by simpa [S,Branch411.restoreRoot,cu] using far c xc
  have portSide {a p : Face G} {q : Fin n} (step : Inward P r a p b q) : a = g ∨ a = j :=
    moved_port_source_side P r step bk yk
      (touch_adj (List.mem_toFinset.mp g.property) yb) yu gy jy bu gu ju gj
  have portNotS {a p : Face G} {q : Fin n} (step : Inward P r a p b q) : a ≠ s := by
    intro eq
    rcases portSide step with ag|aj
    · exact gu (around_distinct G col proper gy yu ((eq.symm.trans ag) ▸ sRoot.trans uRoot.symm))
    · exact ju (around_distinct G col proper jy yu ((eq.symm.trans aj) ▸ sRoot.trans uRoot.symm))
  have range (v : Fin n) : H v = initial P r v ∨ H v = initial P r v-1 :=
    mixed_inward_value P r rep.aBands rep.bBands rep.inwardDisjoint v
  have factor (v : Fin n) : H v ≤ (level P r v : ℚ) := by
    rcases range v with eq|eq <;> unfold initial at eq <;> linarith
  have asNat (v : Fin n) : ∃ l : ℕ, (l : ℚ) = H v := by
    by_cases zero : level P r v = 0
    · have sPos : 0 < height P r (corner s)/6 := by
        have sr : s ≠ r := by
          intro eq
          have h : arity P r r = 0 := by simp [arity,lows,below,root_height]
          rw [eq,h] at saddle
          omega
        obtain ⟨p,_,hp⟩ := lower_incident_center P r sr
        have hm := height_mod P r (corner s)
        simp [phase] at hm
        omega
      exact ⟨0,by simp [H,Branch222.combine,rep.aLow v (by omega),rep.bLow v (by omega),initial,zero]⟩
    rcases range v with fixed|down
    · exact ⟨_,fixed.symm⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega),Nat.cast_one]; exact down.symm⟩
  choose p cast using asNat
  let R := highPart p S (!S r) k
  have inR {v} (hi : (k : ℚ) < H v ∧ Strict S (!S r) v) : R v = true := by
    have high := hi.1
    rw [←cast] at high
    exact decide_eq_true ⟨by exact_mod_cast high,hi.2⟩
  have onto {v : Fin n} (hi : (k : ℚ) < H v) : U (center v) :=
    highCenter (by exact_mod_cast hi.trans_le (factor v))
  have step {v q : Site G} (e : Spoke v q) (vo : U v) (qo : U q) : Via U v q :=
    ⟨vo,.single ⟨e,vo,qo⟩⟩
  have append {v q t : Site G} (a : Via U v q) (b : Via U q t) : Via U v t :=
    ⟨a.1,a.2.trans b.2⟩
  have CHeight : height P r (corner c) = 6*(k+1) := by
    rw [two.fan.2.2 c xc cu,uHeight]
    omega
  have Ctwo : occupancyQ P F c = 2 := by norm_num [occ]
  have lowC (v : Fin n) (vc : v ∈ c.val) (vx : v ≠ x) (low : F v < (k : ℚ)) : d c = d r := by
    have radius := (level_at_face P r vc CHeight).2
    have vk : k ≤ level P r v := by omega
    have low' : H v < (k : ℚ) := (equalHigh vx vk) ▸ low
    have root := (mixed_inward_low_shore P r rep.aBands rep.bBands rep.inwardDisjoint rfl Scut).1 v low' c vc
    simpa [S,Branch411.restoreRoot,cu] using root
  obtain ⟨l,lc,lv⟩ := black_anchor_excess_high P r cut full two.fan.1 px far xc lowC Ctwo
  have cl := (shape l).mpr lv
  have Cregion : ∃ v, R v = true ∧ Via U (corner c) (center v) :=
    ⟨l,inR cl,step (.out lc) (highCorner cHigh) (onto cl.1)⟩
  obtain ⟨j',j'm,hi,pure⟩ := coverage j jFar xj
  have bUp := highCenter (by omega : k < level P r b)
  have Gregion : ∃ v, R v = true ∧ Via U (corner g) (center v) :=
    ⟨j',inR ⟨hi,pure⟩,append (step (.out gb) (highCorner gHigh) bUp)
      (append (step (.back jb) bUp (highCorner jHigh)) (step (.out j'm) (highCorner jHigh) (onto hi)))⟩
  have portV : H b = (k : ℚ) := (equalHigh bx (by omega)).symm ▸ bValue
  have chang : h b ≠ initial P r b ∨ z b ≠ initial P r b := by
    apply Classical.byContradiction
    intro both
    push_neg at both
    simp [H,Branch222.combine,both.1,both.2,initial,bk,Nat.cast_add,k] at portV
  have earCap := ended.ordinary_ear_count_at_or_above P r sq S (k := k) le_rfl
  have swapped : Branch222.combine (initial P r) z h = H := by
    funext v
    simp only [H,Branch222.combine]
    ring
  have earBlack (v : Fin n) (mem : v ∈ Branch411.ordinaryEars P r S k) :
      ∃ i, i ≠ b ∧ i ∈ inwardPlateauBlacks P r p S k := by
    have rim : k+1 = height P r (corner s)/6 := by
      apply le_antisymm _ near
      apply le_of_not_gt
      intro lt
      have empty := mixed_ordinary_ears_empty P r sq saddle frac S (k := k) (by omega) wBand.le
      rw [empty] at mem
      exact Finset.not_mem_empty _ mem
    have xs : x ∉ s.val := by
      intro hit
      have same := around_distinct G col proper hit two.fan.2.1 (sRoot.trans uRoot.symm)
      rw [same,←anchor] at rim
      omega
    have other {q : Face G} {i w : Fin n} (mv : Inward P r s q i w) : i ≠ b := by
      intro eq
      subst i
      exact portNotS mv rfl
    rcases rep.rim_has_saddle_move_of_anchor_off P r anchor join saddle sUnit le_rfl xs rim with
      ⟨q,i,w,mv,ik,vals⟩|⟨q,i,w,mv,ik,vals⟩
    · exact ⟨i,other mv,mixed_rim_saddle_black_plateau P r rep.aBands rep.bBands
        rep.inwardDisjoint mv sq saddle frac rim ik vals mem wBand.le Scut cast⟩
    · exact ⟨i,other mv,mixed_rim_saddle_black_plateau P r rep.bBands rep.aBands
        (fun v => (rep.inwardDisjoint v).symm) mv sq saddle frac rim ik vals mem wBand.le
        (swapped.symm ▸ Scut) (swapped.symm ▸ cast)⟩
  have stats : 3 ∣ boundaryLength (G := G) R ∧ boundaryLength (G := G) R ≤ 6 ∧
      (6 ≤ boundaryLength (G := G) R →
        ∃ v, level P r v = k+1 ∧ p v = k ∧ P.part v = true ∧ Strict S (!S r) v) := by
    have aFar {a t : Face G} {v : Fin n} (mv : Inward P r a t b v) : S a = !S r :=
      (portSide mv).elim (fun e => e.symm ▸ gFar) (fun e => e.symm ▸ jFar)
    rcases chang with hMove|zMove
    · obtain ⟨a,t,w,port,vals⟩ := inward_bands_at_moved_black P r rep.aBands bk bb hMove
      exact mixed_negative_plateau_of_port P r rep.aBands rep.bBands rep.inwardDisjoint
        cast rep.twoInward Scut neg port bk vals (aFar port) earCap earBlack
    · obtain ⟨a,t,w,port,vals⟩ := inward_bands_at_moved_black P r rep.bBands bk bb zMove
      exact mixed_negative_plateau_of_port P r rep.bBands rep.aBands
        (fun v => (rep.inwardDisjoint v).symm) (swapped.symm ▸ cast) (swapped.symm ▸ rep.twoInward)
        (swapped.symm ▸ Scut) neg port bk vals (aFar port) earCap earBlack
  obtain ⟨div,upper,hasWhite⟩ := stats
  have noThree : ¬∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun v => !T v) := by
    rintro ⟨T,len,inside,outside⟩
    exact no_three_seam part ac bc cc qa qb qc T len ⟨inside,outside⟩
  obtain ⟨⟨min,notThree⟩,noPair⟩ := black_anchor_regions_no_upper_pair P r two gc xc xg wc wg
    cast rep.twoInward Scut factor noThree upper Cregion Gregion
  have lo : 6 ≤ boundaryLength (G := G) R := by
    change 3 ≤ boundaryLength (G := G) R at min
    change boundaryLength (G := G) R ≠ 3 at notThree
    obtain ⟨q,qEq⟩ := div
    omega
  obtain ⟨whiteTip,wk,wVal,pale,strictWhite⟩ := hasWhite lo
  have fixedValue : H whiteTip = (k : ℚ) := (cast whiteTip).symm.trans (by rw [wVal])
  have shift : h whiteTip ≠ initial P r whiteTip ∨ z whiteTip ≠ initial P r whiteTip := by
    apply Classical.byContradiction
    intro same
    push_neg at same
    simp [H,Branch222.combine,same.1,same.2,initial,wk,Nat.cast_add] at fixedValue
  have witness {h z : Fin n → ℚ} (ah : InwardBands P r h) (az : InwardBands P r z)
      (disj : ∀ v, h v = initial P r v ∨ z v = initial P r v)
      (form : Branch222.combine (initial P r) h z = H)
      (changed : h whiteTip ≠ initial P r whiteTip) : False := by
    rcases ah (k+1) with flat|⟨a,t,b',w',mv,bb,ww,values⟩
    · exact changed (flat whiteTip wk)
    have off : whiteTip ≠ b' := fun e => by simp [e,mv.start.black] at pale
    have same : whiteTip = w' := by
      apply Classical.byContradiction
      intro notSame
      exact changed (by simp [values whiteTip wk,off,notSame])
    obtain ⟨i,j,ij,wi,wj,iHigh,jHigh⟩ := moved_white_two_high_neighbors P r az disj
      (form.symm ▸ Scut) mv bb values (same ▸ strictWhite)
    have hi : (k : ℚ) < H i ∧ Strict S (!S r) i := form ▸ iHigh
    have hj : (k : ℚ) < H j ∧ Strict S (!S r) j := form ▸ jHigh
    have wUp : U (center w') := highCenter (by omega)
    exact noPair i j (inR hi) (inR hj) ij (append
      (step (.across (G.symmetric _ _ wi)) (onto hi.1) wUp)
      (step (.across wj) wUp (onto hj.1)))
  exact shift.elim (witness rep.aBands rep.bBands rep.inwardDisjoint rfl)
    (witness rep.bBands rep.aBands (fun v => (rep.inwardDisjoint v).symm) swapped)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_negative_black_anchor
