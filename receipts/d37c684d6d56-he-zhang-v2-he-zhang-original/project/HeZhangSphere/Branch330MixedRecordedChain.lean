import HeZhangSphere.Branch330MixedRecordedShore
import HeZhangSphere.Branch600Tracks

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222
open private occupancy_congr_on level_at_face proper_color_eq_iff repaired_color
  from HeZhangSphere.Branch330MixedRecorded

open private mixed_a_peak_unique from HeZhangSphere.Branch330MixedPeakAbove
open private over_step from HeZhangSphere.Branch222IntegerSplit

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private noncomputable def onlyBand (f : Fin n → ℚ) (j : ℕ) (v : Fin n) : ℚ :=
  if level P r v = j then f v else initial P r v

private theorem onlyBand_fixed {f : Fin n → ℚ} {j : ℕ}
    (fixed : ∀ v, level P r v = j → f v = initial P r v) :
    onlyBand P r f j = initial P r := by
  funext v
  by_cases h : level P r v = j
  · simp [onlyBand,h,fixed v h]
  · simp [onlyBand,h]

private theorem onlyBand_moved {f : Fin n → ℚ} {j : ℕ} {b w : Fin n}
    (bj : level P r b = j) (wj : level P r w = j)
    (values : ∀ v, level P r v = j → f v = initial P r v -
      (if v = b then 1 else 0) - (if v = w then 1 else 0)) :
    onlyBand P r f j = inwardPotential (initial P r) b w := by
  classical
  funext v
  by_cases h : level P r v = j
  · simpa [onlyBand,h,inwardPotential] using values v h
  · have vb : v ≠ b := fun e => h (e.symm ▸ bj)
    have vw : v ≠ w := fun e => h (e.symm ▸ wj)
    simp [onlyBand,h,inwardPotential,vb,vw]

private theorem occupancy_at_adjacent_bands {f : Fin n → ℚ} {q : Face G} {j : ℕ}
    (qH : height P r (corner q) = 6*(j+1)) :
    occupancyQ P f q =
      occupancyQ P (onlyBand P r f j) q + occupancyQ P (onlyBand P r f (j+1)) q -
      (arity P r q : ℚ) := by
  rw [←initial_occ P r, ←combine_occupancy P]
  apply occupancy_congr_on P
  intro v hv
  have bounds := level_at_face P r hv qH
  obtain e|e : level P r v = j ∨ level P r v = j+1 := by omega
  · simp [Branch222.combine,onlyBand,e]
  · have different : level P r v ≠ j := by omega
    simp [Branch222.combine,onlyBand,e,different]

private theorem source_height {q t : Face G} {b w : Fin n} {j : ℕ}
    (mv : Inward P r q t b w) (bj : level P r b = j) :
    height P r (corner q) = 6*j := by
  have band := (mv.band P r).1
  have residue := height_mod P r (corner q)
  simp only [phase] at residue
  omega

/-- An actual inward move into a regular corner with unchanged occupancy
has a next move from that very corner. -/
private theorem inward_next_of_unchanged {f : Fin n → ℚ}
    (bands : InwardBands P r f) {q t : Face G} {b w : Fin n} {j : ℕ}
    (mv : Inward P r q t b w) (bj : level P r b = j)
    (values : ∀ v, level P r v = j → f v = initial P r v -
      (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (occ : occupancyQ P f t = arity P r t) :
    ∃ (p : Face G) (a y : Fin n), Inward P r t p a y ∧ level P r a = j+1 ∧
      ∀ v, level P r v = j+1 → f v = initial P r v -
        (if v = a then 1 else 0) - (if v = y then 1 else 0) := by
  classical
  have qH := source_height P r mv bj
  have tH : height P r (corner t) = 6*(j+1) := by have := mv.rise; omega
  have tq : t ≠ q := fun e => by rw [e,qH] at tH; omega
  have pieces := occupancy_at_adjacent_bands P r (f := f) tH
  rw [occ,onlyBand_moved P r bj (mv.flat.symm.trans bj) values,
    mv.transfers P r,initial_occ P r,if_pos rfl,if_neg tq] at pieces
  rcases bands (j+1) with fixed | ⟨a,p,b',w',next,bj',wj',vals⟩
  · rw [onlyBand_fixed P r fixed,initial_occ P r] at pieces
    linarith
  · have aH := source_height P r next bj'
    have tp : t ≠ p := fun e => by have rise := next.rise; rw [←e,tH,aH] at rise; omega
    rw [onlyBand_moved P r bj' wj' vals,next.transfers P r,initial_occ P r,if_neg tp] at pieces
    have ta : t = a := by by_contra ne; rw [if_neg ne] at pieces; linarith
    subst a
    exact ⟨p,b',w',next,bj',vals⟩

/-- A full inward arm can be read from its actual first move. If every
regular corner of that color has unchanged occupancy, transfers keep
following the same color up to an integral peak. -/
theorem InwardBands.strand_after_move {f : Fin n → ℚ} (bands : InwardBands P r f)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (l : ZMod 3) (unchanged : ∀ q, c q = l → arity P r q = 1 → occupancyQ P f q = 1)
    {q t : Face G} {b w : Fin n} {j : ℕ} (mv : Inward P r q t b w)
    (bj : level P r b = j) (col : c q = l)
    (values : ∀ v, level P r v = j → f v = initial P r v -
      (if v = b then 1 else 0) - (if v = w then 1 else 0)) :
    ∃ p : Face G, Strand P r t (corner p) := by
  classical
  let H := Finset.univ.sup (fun p : Face G => height P r (corner p))
  have bounded (p : Face G) : height P r (corner p) ≤ H :=
    Finset.le_sup (f := fun p : Face G => height P r (corner p)) (Finset.mem_univ p)
  generalize eq : H - height P r (corner t) = k
  induction k using Nat.strong_induction_on generalizing q t b w j with
  | h k ih =>
    have reg := mv.regular_target P r
    by_cases tz : arity P r t = 0
    · exact ⟨t,.peak tz⟩
    have tOne : arity P r t = 1 := by omega
    have tc : c t = l := (mv.same_color P r c proper).symm.trans col
    have occ : occupancyQ P f t = arity P r t := by
      rw [tOne,Nat.cast_one]
      exact unchanged t tc tOne
    obtain ⟨p,a,y,next,ak,vals⟩ := inward_next_of_unchanged P r bands mv bj values occ
    have rise := next.rise
    have bound := bounded p
    obtain ⟨l,tail⟩ := ih _ (show H - height P r (corner p) < k by omega)
      next ak tc vals rfl
    exact ⟨l,.extend next tail⟩

/-- An inward arm has no effect on a regular corner of a different
color. Both adjacent bands can be checked through their actual moves. -/
private theorem inward_occupancy_of_other_color {f : Fin n → ℚ}
    (bands : InwardBands P r f) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (l : ZMod 3) (moves : ∀ v, f v ≠ initial P r v → UsedColor P r c l v)
    {q : Face G} (different : c q ≠ l) (reg : arity P r q = 1) :
    occupancyQ P f q = 1 := by
  classical
  have unchanged (j : ℕ) : occupancyQ P (onlyBand P r f j) q = arity P r q := by
    rcases bands j with fixed | ⟨a,t,b,y,mv,bj,yj,vals⟩
    · rw [onlyBand_fixed P r fixed,initial_occ P r]
    have byNe : b ≠ y := unequal G (dartOf G mv.across)
    have changed : f b ≠ initial P r b := by
      have atB := vals b bj
      simp [byNe] at atB
      intro eq
      linarith
    have ac : c a = l := color_exclusive P r c proper
      ⟨a,t,b,y,mv,rfl,.inl rfl⟩ (moves b changed)
    have tc := (mv.same_color P r c proper).symm.trans ac
    have qa : q ≠ a := fun e => different (e ▸ ac)
    have qt : q ≠ t := fun e => different (e ▸ tc)
    rw [onlyBand_moved P r bj yj vals,mv.transfers P r,initial_occ P r,if_neg qa,if_neg qt]
    ring
  have qMod := height_mod P r (corner q)
  simp only [phase] at qMod
  have qPos : 0 < height P r (corner q)/6 := by
    by_contra! h
    have z : height P r (corner q) = 0 := by omega
    simp [arity,lows,below,z] at reg
  let j := height P r (corner q)/6-1
  have qH : height P r (corner q) = 6*(j+1) := by dsimp [j]; omega
  rw [occupancy_at_adjacent_bands P r qH,unchanged,unchanged,reg]
  norm_num

/-- The lowered black tip in the first integer band belongs to an
actual inward strand that reaches a nonroot integral peak. The fractional
repair and the anchor cancel at regular corners of the root color. -/
theorem MixedRepairs.integer_strand_after_move {s u extra t : Face G}
    {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (extraDifferent : c extra ≠ c r) {x b w : Fin n}
    (xu : x ∈ u.val) (saddle : 2 ≤ arity P r s)
    (mv : Inward P r s t b w) {j : ℕ} (bj : level P r b = j)
    (values : ∀ v, level P r v = j → h v = initial P r v -
      (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0)) :
    ∃ p : Face G, Strand P r t (corner p) := by
  classical
  have sRoot := saddle_root_color P r c proper saddle
  obtain ⟨d,a,l,pd,al,aUses,bUses⟩ := rep.armColors
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have changed : h b ≠ initial P r b := by
    have atB := values b bj
    simp [bw] at atB
    intro eq
    linarith
  have ds : d s = a := color_exclusive P r d pd
    ⟨s,t,b,w,mv,rfl,.inl rfl⟩ (aUses b changed)
  have ref := undirected (dartOf G mv.across)
  obtain ⟨_,ray⟩ := rep.source
  have uRoot := repaired_color P r c proper ray
  apply InwardBands.strand_after_move P r rep.aBands c proper (c r) _ mv bj sRoot values
  intro q cq reg
  have qr : q ≠ r := fun e => by simp [e,arity,lows,below,root_height] at reg
  have qExtra : q ≠ extra := fun e => extraDifferent (e ▸ cq)
  have atX : x ∈ q.val ↔ q = u := by
    constructor
    · intro xq
      exact around_distinct G c proper xq xu (cq.trans uRoot.symm)
    · rintro rfl
      exact xu
  have dq : d q ≠ l := by
    have eq := (proper_color_eq_iff P c d proper pd ref q s).mp (cq.trans sRoot.symm)
    exact fun e => al (ds.symm.trans (eq.symm.trans e))
  have zOcc := inward_occupancy_of_other_color P r rep.bBands d pd l bUses dq reg
  have fOcc := repaired_occupancy P r ray q
  have FOcc := occ q
  rw [join,anchor_occupancy,Branch222.combine_occupancy,Branch222.combine_occupancy,
    initial_occ P r,if_neg qExtra,zOcc,fOcc,reg,if_neg qr] at FOcc
  simp only [atX] at FOcc
  split_ifs at FOcc <;> norm_num at FOcc <;> linarith

/-- At the band just before the integer saddle, the unique fractional
peak belongs to the saddle's shore under the projected potential. -/
theorem mixed_integer_previous_band_fractional_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {s t u extra : Face G} {b y w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (extraDifferent : classColor A B extra ≠ classColor A B r)
    (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0))
    (mv : Inward P r s t b y) {k : ℕ} (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool}
    (cut : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ)) :
    ∀ v, CenterPeak P r v → Strict d (d s) v := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨p,trail⟩ := MixedRepairs.integer_strand_after_move P r rep c proper
    extraDifferent xu saddle mv bk values join occ
  have tHigh : height P r (corner s) < height P r (corner t) := by
    have hh := mv.rise
    omega
  have pAbove := strand_above P r trail tHigh
  have first := over_step P r mv (Nat.le_refl _) ⟨mv.start.high,.refl⟩
  have fromB : Via (fun v => height P r (corner s) < height P r v)
      (center b) (corner p) := ⟨first.1,first.2.trans pAbove.2⟩
  have twin : ∃ b' : Fin n, b' ≠ b ∧ HighWedge P r s b' := by
    rcases saddle_wedges P r saddle with ⟨i,j,ij,hi,hj⟩|⟨i,j,ij,li,lj⟩
    · by_cases ib : i = b
      · exact ⟨j,fun e => ij (ib.trans e.symm),hj⟩
      · exact ⟨i,ib,hi⟩
    · cases double_wedge_exhausts P r sq saddle li lj ij frac
  obtain ⟨b',other,high⟩ := twin
  obtain ⟨e,land⟩ := Track.lands P r (Track.start saddle high)
  have one := mixed_fractional_peak_above_saddle P r part ac bc cc qa qb qc ra sq saddle frac
  obtain ⟨v₀,_,_,unique⟩ := one
  intro v vp
  obtain ⟨_,ray⟩ := rep.source
  cases e with
  | fractional v' =>
    have eq : v' = v := (unique v' (land.peak P r)).trans (unique v vp).symm
    exact eq ▸ mixed_integer_previous_band_other_landing P r mv high other land ray rep.aBands bk values cut
  | integer q y' =>
    have pInfo := (Strand.extend mv trail).endpoint P r c proper
    have qInfo := (land.integer_strand P r).endpoint P r c proper
    have sr : c s = 0 := (saddle_root_color P r c proper saddle).trans (by simp [c,classColor,ra])
    have memA (g : Face G) (cl : c g = 0) : g.val ∈ A := by
      by_cases inA : g.val ∈ A
      · exact inA
      by_cases inB : g.val ∈ B
      · have no : (1 : ZMod 3) ≠ 0 := by decide
        change classColor A B g = 0 at cl
        rw [classColor,if_neg inA,if_pos inB] at cl
        exact (no cl).elim
      · have no : (2 : ZMod 3) ≠ 0 := by decide
        change classColor A B g = 0 at cl
        rw [classColor,if_neg inA,if_neg inB] at cl
        exact (no cl).elim
    have pRoot : p ≠ r := fun eq => by
      have hi := (via_symm pAbove).1
      rw [eq,root_height] at hi
      omega
    have qRoot : q ≠ r := fun eq => by
      have hi := (via_symm (landing_above P r land)).1
      change height P r (corner s) < height P r (corner q) at hi
      rw [eq,root_height] at hi
      omega
    have pq := mixed_a_peak_unique P r part ac bc cc qa qb qc ra sq saddle frac
      (memA p (pInfo.1.trans sr)) (memA q (qInfo.1.trans sr)) pRoot qRoot pInfo.2 qInfo.2
    have towardP := landing_above P r land
    change Via (fun v => height P r (corner s) < height P r v) (center b') (corner q) at towardP
    rw [←pq] at towardP
    exact (integer_split P r high mv.start other
      ⟨towardP.1,towardP.2.trans (via_symm fromB).2⟩).elim

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.InwardBands.strand_after_move

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.integer_strand_after_move
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_previous_band_fractional_peak
