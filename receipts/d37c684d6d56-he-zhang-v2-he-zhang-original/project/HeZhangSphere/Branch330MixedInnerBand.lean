import HeZhangSphere.Parallel330MixedCut
import HeZhangSphere.Branch330FractionalBondsShrink

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The exact local black and white legs of the recorded adjacent
pairs ensure binary loads, regardless of the number of recorded bands. -/
theorem InwardBands.binary {f : Fin n → ℚ} (bands : InwardBands P r f) :
    Binary P f := by
  classical
  have moved {v : Fin n} (hv : f v ≠ initial P r v) :
      ∃ a d : Face G, ∃ b w : Fin n, Inward P r a d b w ∧ (v = b ∨ v = w) ∧
        f b = initial P r b - 1 ∧ f w = initial P r w - 1 := by
    rcases bands (level P r v) with fixed|⟨a,d,b,w,mv,lb,lw,val⟩
    · exact (hv (fixed v rfl)).elim
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have part : v = b ∨ v = w := by
      by_contra! neither
      exact hv (by simp [val v rfl,neither.1,neither.2])
    exact ⟨a,d,b,w,mv,part,by simp [val b lb,bw],by simp [val w lw,bw.symm]⟩
  have jump {b w : Fin n} (adj : w ∈ G.neighbors b) (black : P.part b = false) :
      f b - f w = 0 ∨ f b - f w = 1 := by
    have white : P.part w = true := by simp [P.cross _ _ adj,black]
    have old := level_step r adj black
    rcases bands.range P r b with stayB|moveB <;> rcases bands.range P r w with stayW|moveW
    · rcases old with e|e
      · exact .inl (by simp [stayB,stayW,initial,e])
      · exact .inr (by simp [stayB,stayW,initial,e])
    · have changeWhite : f w ≠ initial P r w := fun eq => by linarith
      obtain ⟨a,d,x,y,mv,eq|eq,xF,_⟩ := moved changeWhite
      · rw [eq,mv.start.black] at white
        contradiction
      subst y
      have bx : b ≠ x := fun eq => by rw [eq,xF] at stayB; linarith
      have same := mv.whiteLegs b (G.symmetric _ _ adj) bx
      exact .inr (by simp [stayB,moveW,initial,same])
    · have changeBlack : f b ≠ initial P r b := fun eq => by linarith
      obtain ⟨a,d,x,y,mv,eq|eq,_,yF⟩ := moved changeBlack
      · subst x
        have wy : w ≠ y := fun eq => by rw [eq,yF] at stayW; linarith
        have decrease := mv.blackLegs w adj wy
        exact .inl (by simp [moveB,stayW,initial,decrease])
      · rw [eq,mv.white] at black
        contradiction
    · rcases old with e|e
      · exact .inl (by simp [moveB,moveW,initial,e])
      · exact .inr (by rw [moveB,moveW,initial,initial,e,Nat.cast_add,Nat.cast_one]; ring)
  intro e
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases col : P.part (src G e)
  · simpa [load,col] using jump adj col
  · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,col]
    simpa [load,col] using jump (G.symmetric _ _ adj) black

/-- An omission above the splice and at least two bands below the
integer saddle forces the next inward move to have the root color. -/
theorem mixed_inner_band_forces_root_color {t u : Face G} {f g p F : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g p) {x : Fin n}
    (anchor : level P r x = height P r (corner u)/6)
    (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ}
    (belowT : k+1 < height P r (corner t)/6) (aboveU : level P r x < k)
    (bound : MixedLevelCut F s (k : ℚ)) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    ∃ a d : Face G, ∃ b w : Fin n, Inward P r a d b w ∧ level P r b = k+1 ∧
      p b = initial P r b - 1 ∧
      ∀ c : Face G → ZMod 3, (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c a = c r := by
  classical
  have high : ((height P r (corner u)/6 : ℕ) : ℚ) < k := by
    rw [←anchor]; exact_mod_cast aboveU
  have low : (k : ℚ)+1 < (height P r (corner t)/6 : ℕ) := by exact_mod_cast belowT
  have cut : MixedLevelCut p s (k : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ bound)).2.2.2 low high
  have fixedZero (v : Fin n) (lv : level P r v = 0) : p v = 0 := by
    rw [rep.bLow v (by omega),initial,lv]; norm_num
  have bin := rep.bBands.binary P r
  obtain ⟨n,cast,div,width,flatWidth,_,_⟩ := rep.bBands.width_of_charge P r bin fixedZero cut
  let R := highPart n s (!s r) k
  let E := Branch411.ordinaryEars P r s k
  have ears : E.card ≤ 1 := ended.ordinary_ear_count_at_or_above P r sq s aboveU.le
  have face_coverage (a : Face G) : s a = !s r ↔ ∃ w ∈ a.val, R w = true := by
    constructor
    · intro far
      obtain ⟨w,wa,pure,off⟩ := occupied_strict P bound a (occ a)
      have pure' : Strict s (!s r) w := far ▸ pure
      have lower : ¬p w < (k : ℚ) := by
        intro h
        have eq := (rep.bBands.low_shore P r cut w h a wa).symm.trans far
        cases co : s r <;> simp [co] at eq
      have notEqual : p w ≠ (k : ℚ) := by
        intro h
        have lev : level P r w = k ∨ level P r w = k+1 := by
          rcases rep.bBands.range P r w with same|move
          · left
            rw [initial,h] at same
            exact_mod_cast same.symm
          · right
            unfold initial at move
            exact_mod_cast (show (level P r w : ℚ) = (k : ℚ)+1 by linarith)
        have gFix := rep.aLow w (by omega)
        obtain ⟨m,source⟩ := rep.source
        have fFix := (source.invariants P r).2.1 w (by omega)
        have wx : w ≠ x := fun eq => by rw [eq] at lev; omega
        exact off (by simp [join,anchorPotential,Branch222.combine,wx,gFix,fFix,
          Branch411.initial,initial,h])
      have ration : (k : ℚ) < (n w : ℚ) := by rw [cast]; exact lt_of_le_of_ne (le_of_not_gt lower) notEqual.symm
      have gt : k < n w := by exact_mod_cast ration
      exact ⟨w,wa,decide_eq_true ⟨gt,pure'⟩⟩
    · rintro ⟨w,wa,hit⟩
      exact (of_decide_eq_true hit).2 a wa
  obtain ⟨inside,outside,min⟩ := Branch222.high_shores P r sq yes no zero face_coverage
  have notThree : boundaryLength (G := G) R ≠ 3 :=
    fun small => noThree ⟨R,small,inside,outside⟩
  have six : boundaryLength (G := G) R = 6 := by
    rw [zero] at width
    obtain ⟨m,hm⟩ := div
    change boundaryLength (G := G) R = 3*m at hm
    change (boundaryLength (G := G) R : ℤ) ≤ -3*0+3*((E.card : ℤ)+1) at width
    change 3 ≤ boundaryLength (G := G) R at min
    omega
  rcases rep.bBands (k+1) with fixed|⟨a,d,b,w,mv,lb,lw,values⟩
  · have small := flatWidth fixed
    rw [zero,six] at small
    change (6 : ℤ) ≤ -3*0+3*(E.card : ℤ) at small
    omega
  refine ⟨a,d,b,w,mv,lb,?_,fun c proper => ?_⟩
  · have bw : b ≠ w := unequal G (dartOf G mv.across)
    simpa [bw] using values b lb
  · apply Classical.byContradiction
    intro col
    exact no_six_inward_of_separation P r rep.bBands bin cast cut zero six
      sq (by omega) ended aboveU.le mv lb values c proper col sep noThree

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.InwardBands.binary
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_inner_band_forces_root_color
