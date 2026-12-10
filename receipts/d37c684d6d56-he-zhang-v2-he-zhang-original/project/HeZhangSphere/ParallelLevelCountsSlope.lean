import HeZhangSphere.Branch330MainPathRise
import HeZhangSphere.ParallelLevelCountsCoarea
import HeZhangSphere.ParallelLevelCountsShort
import HeZhangSphere.ParallelLevelCountsFirst
import HeZhangSphere.WedgeProfile

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
  (bc : CoversOnce B) (cc : CoversOnce C) (qa : squares A = 3)
  (qb : squares B = 3) (qc : squares C = 0) (ra : r.val ∈ A)
  (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)

include part ac bc cc qa qb qc ra sq free in
private theorem flat_black_B_wedge {h : ℕ} {b : Fin n}
    (black : P.part b = false)
    (flat : ∀ q : Face G, b ∈ q.val → height P r (corner q) = 6*h) :
    ∃ q : Face G, q.val ∈ B ∧ height P r (corner q) = 6*h ∧ HighWedge P r q b := by
  obtain ⟨l,lb,bl⟩ := List.mem_flatten.mp (bc.mem_iff.mpr (List.mem_finRange b))
  let q : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lb]))⟩
  have bq : b ∈ q.val := bl
  have hq := flat q bq
  refine ⟨q,lb,hq,black,bq,?_,?_⟩
  · obtain ⟨f,bf,bh⟩ := black_has_low_corner P r black
    have fh := flat f bf
    omega
  · intro w touch
    have adj := touch_adj (List.mem_toFinset.mp q.property) touch
    have white : P.part w = true := by simp [P.cross _ _ adj,black]
    have wq := (touch_ends touch).2
    obtain ⟨f,g,fg,bf,wf,bg,wg⟩ := edge_faces adj
    have other : ∃ t : Face G, t ≠ q ∧ b ∈ t.val ∧ w ∈ t.val := by
      by_cases fq : f = q
      · exact ⟨g,fun e => fg (fq.trans e.symm),bg,wg⟩
      · exact ⟨f,fq,bf,wf⟩
    obtain ⟨t,tq,bt,wt⟩ := other
    have blocked := saddle_free_B_no_equal_high P r part ac bc cc qa qb qc ra sq free
      tq lb wt wq white
    have th := flat t bt
    have rad := height_of_radius P r wq
    simp [phase,white] at rad
    by_contra! low
    exact blocked (by omega) (th.trans hq.symm)

include part ac bc cc qa qb qc ra sq free in
/-- The flat black triangles in a positive band are in bijection with
the actual narrow high wedges at its lower integer height. -/
theorem saddle_free_flat_black_card {h : ℕ} (positive : 0 < h) :
    (flatBlackTriangles P r h).card = (levelHighWedges P r h).card := by
  classical
  obtain ⟨peak,_,_,destination⟩ :=
    saddle_free_destination P r part ac bc cc qa qb qc ra sq free
  let X := ↥(levelHighWedges P r h)
  let Y := ↥(flatBlackTriangles P r h)
  let project (x : X) : Y := ⟨x.val.2, by
    obtain ⟨ht,wedge⟩ := (mem_levelHighWedges P r).mp x.property
    refine (mem_flatBlackTriangles P r).2 ⟨wedge.black,?_⟩
    intro q hq
    exact (wedge_corners P r wedge hq).trans ht⟩
  have onto : Function.Surjective project := by
    intro y
    obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp y.property
    obtain ⟨q,_,ht,wedge⟩ := flat_black_B_wedge P r part ac bc cc qa qb qc ra sq free black flat
    exact ⟨⟨(q,y.val),(mem_levelHighWedges P r).2 ⟨ht,wedge⟩⟩, Subtype.ext rfl⟩
  have oneToOne : Function.Injective project := by
    intro x y same
    have eq : x.val.2 = y.val.2 := congrArg Subtype.val same
    obtain ⟨hx,wx⟩ := (mem_levelHighWedges P r).mp x.property
    obtain ⟨hy,wy⟩ := (mem_levelHighWedges P r).mp y.property
    obtain ⟨c,proper⟩ := face_three_color G
    have ne {q : Face G} (ht : height P r (corner q) = 6*h) : q ≠ r := by
      intro e
      rw [e,root_height] at ht
      omega
    have xc := ((destination _ _ (ne hx) wx).endpoint P r c proper).1
    have yc := ((destination _ _ (ne hy) wy).endpoint P r c proper).1
    have face := around_distinct G c proper wx.onFace (eq.symm ▸ wy.onFace) (xc.symm.trans yc)
    exact Subtype.ext (Prod.ext face eq)
  have forward := Fintype.card_le_of_surjective project onto
  have backward := Fintype.card_le_of_injective project oneToOne
  simpa only [X,Y,Fintype.card_coe] using Nat.le_antisymm forward backward

include part ac bc cc qa qb qc ra sq free in
theorem saddle_free_flat_black_nondecreasing {h : ℕ} (pos : 0 < h)
    (regular : ∀ q : Face G, height P r (corner q) = 6*(h+1) → arity P r q ≠ 0) :
    (flatBlackTriangles P r h).card ≤ (flatBlackTriangles P r (h+1)).card := by
  rw [saddle_free_flat_black_card P r part ac bc cc qa qb qc ra sq free pos,
    saddle_free_flat_black_card P r part ac bc cc qa qb qc ra sq free (show 0 < h+1 by omega)]
  exact high_wedges_nondecreasing P r
    (saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free) regular

/-- The signed count of all strict high triangles above the original
corner threshold, including the low ears. -/
noncomputable def originalLevelDifference (h : ℕ) : ℤ :=
  -charge P (fun q => decide (6*h ≤ height P r (corner q))) true

include part ac bc cc qa qb qc ra sq free in
/-- The second original level has strict difference two when the
square source is separated from the other squares. -/
theorem saddle_free_original_difference_two
    (sep : ¬Disk.AdjacentSquares G) :
    originalLevelDifference P r 2 = 2 := by
  classical
  obtain ⟨p,k,_,_,kpos,ph,_,slots⟩ := saddle_free_top_level P r part ac bc cc qa qb qc ra sq free
  have zero : flatBlackTriangles P r 1 = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro b bm
    obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp bm
    obtain ⟨q,qB,atOne,wedge⟩ :=
      flat_black_B_wedge P r part ac bc cc qa qb qc ra sq free black flat
    have qr : q ≠ r := by intro eq; rw [eq,root_height] at atOne; omega
    have qp : q ≠ p := by intro eq; rw [eq,ph] at atOne; omega
    have unit : arity P r q = 1 := by simp [slots,qr,qp]
    have colq := main_class_B part qB
    have colr := (main_class_A_iff (B := B)).mpr ra
    have different : classColor A B q ≠ classColor A B r := by rw [colq,colr]; decide
    obtain ⟨qSquare,x,xr,xq⟩ := first_high_wedge_adjacent_square P r (classColor A B)
      (classColor_proper part ac bc cc) atOne different unit wedge
    exact sep ⟨q,r,x,qr,qSquare,sq,xq,xr⟩
  have rec := full_level_mass_step P r 1
    (saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free)
  rw [zero,Finset.card_empty] at rec
  change originalLevelDifference P r 2 - originalLevelDifference P r 1 = _ at rec
  have first : originalLevelDifference P r 1 = 0 :=
    neg_eq_zero.mpr (full_level_first_charge_zero P r)
  have ears := ParallelLevelCounts.fullEars_card_one P r sq
  omega

include part ac bc cc qa qb qc ra sq free in
/-- Consecutive integer charge differences are nonincreasing up to the
non-root hole. This uses the actual face arities and both cardinality
monotonicities, so no length or coarea certificate is needed. -/
theorem saddle_free_original_difference_concave {p : Face G}
    (notRoot : p ≠ r) (hole : arity P r p = 0)
    {peak : ℕ} (hp : height P r (corner p) = 6*peak) :
    ∀ i j, 1 ≤ i → i ≤ j → j < peak →
      originalLevelDifference P r (j+1) - originalLevelDifference P r j ≤
        originalLevelDifference P r (i+1) - originalLevelDifference P r i := by
  classical
  have none (g : Face G) : arity P r g < 2 := Nat.lt_of_not_ge (free (corner g))
  obtain ⟨p',_,_,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq none
  have peq : p = p' := by
    have atp := slots p
    by_contra ne
    simp [notRoot,ne,hole] at atp
  subst p'
  have noPeak := saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free
  have next (k : ℕ) (pos : 1 ≤ k) (before : k+1 < peak) :
      originalLevelDifference P r (k+2) - originalLevelDifference P r (k+1) ≤
        originalLevelDifference P r (k+1) - originalLevelDifference P r k := by
    have regular (q : Face G) (qk : height P r (corner q) = 6*(k+1)) : arity P r q ≠ 0 := by
      have qr : q ≠ r := by intro eq; rw [eq,root_height] at qk; omega
      have qp : q ≠ p := by intro eq; rw [eq,hp] at qk; omega
      simp [slots,qr,qp]
    have b := saddle_free_flat_black_nondecreasing P r part ac bc cc qa qb qc ra sq free (show 0 < k by omega) regular
    have a := full_ears_nonincreasing P r (show 0 < k by omega)
    have s := full_level_mass_step P r k noPeak
    have t := full_level_mass_step P r (k+1) noPeak
    change originalLevelDifference P r (k+1) - originalLevelDifference P r k = _ at s
    change originalLevelDifference P r (k+2) - originalLevelDifference P r (k+1) = _ at t
    omega
  intro i j pos ij before
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ k ik ih =>
    exact (next k (pos.trans ik) before).trans (ih (by omega))

include part ac bc cc qa qb qc ra sq free in
/-- In a separated map, all the full high levels strictly above level one
and strictly below the peak have positive charge difference. -/
theorem saddle_free_original_difference_pos {p : Face G} {peak : ℕ}
    (notRoot : p ≠ r) (hole : arity P r p = 0)
    (hp : height P r (corner p) = 6*peak)
    (topOnly : ∀ q : Face G, 6*peak ≤ height P r (corner q) → q = p)
    (sep : ¬Disk.AdjacentSquares G) {h : ℕ} (h2 : 2 ≤ h) (before : h < peak) :
    0 < originalLevelDifference P r h := by
  classical
  let D := originalLevelDifference P r
  have first : D 1 = 0 := neg_eq_zero.mpr (full_level_first_charge_zero P r)
  have last : D peak = 0 := by
    have zero := full_level_charge_zero_of_unique_corner P r topOnly
    unfold D originalLevelDifference
    omega
  have slopes := saddle_free_original_difference_concave P r part ac bc cc qa qb qc ra sq free
    notRoot hole hp
  have nonzero : D h ≠ 0 := by
    have ne := full_level_charge_ne_zero P r p part ac bc cc qa qb qc sq sep h2 (by omega)
    intro hz
    apply ne
    unfold D originalLevelDifference at hz
    omega
  change 0 < D h
  by_contra! notPos
  have drop : ∃ i, 1 ≤ i ∧ i < h ∧ D (i+1) < D i := by
    by_contra noDrop
    have never (i : ℕ) (hi : 1 ≤ i) (ih : i < h) : D i ≤ D (i+1) :=
      le_of_not_gt (fun drop => noDrop ⟨i,hi,ih,drop⟩)
    have mono : ∀ j, 1 ≤ j → j ≤ h → D 1 ≤ D j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro; exact le_rfl
      | succ j hj ih =>
        intro hjh
        exact (ih (by omega)).trans (never j hj (by omega))
    have bound := mono h (by omega) le_rfl
    omega
  obtain ⟨i,hi,ih,desc⟩ := drop
  have upper : ∀ j, h ≤ j → j ≤ peak → D j ≤ D h := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j hj ihj =>
      intro jtop
      have step := slopes i j hi (by omega) (by omega)
      change D (j+1) - D j ≤ D (i+1) - D i at step
      exact (show D (j+1) ≤ D j by omega).trans (ihj (by omega))
  have bound := upper peak before.le le_rfl
  omega

include part ac bc cc qa qb qc ra sq free in
/-- In a separated map an interior level with difference one lies
immediately below the peak. Both the low-ear count and the narrow
high-wedge count agree on the last two layers. -/
theorem saddle_free_original_narrow_terminal {p : Face G} {peak : ℕ}
    (notRoot : p ≠ r) (hole : arity P r p = 0)
    (hp : height P r (corner p) = 6*peak)
    (topOnly : ∀ q : Face G, 6*peak ≤ height P r (corner q) → q = p)
    (sep : ¬Disk.AdjacentSquares G)
    {h : ℕ} (h2 : 2 ≤ h) (before : h < peak)
    (one : originalLevelDifference P r h = 1) :
    h+1 = peak ∧ 4 ≤ peak ∧ originalLevelDifference P r (peak-2) = 2 ∧
      (fullEars P r (peak-2)).card = (fullEars P r h).card ∧
      (levelHighWedges P r (peak-2)).card = (levelHighWedges P r h).card := by
  let D := originalLevelDifference P r
  have finish : D peak = 0 := by
    have zero := full_level_charge_zero_of_unique_corner P r topOnly
    unfold D originalLevelDifference
    omega
  have slopes := saddle_free_original_difference_concave P r part ac bc cc qa qb qc ra sq free
    notRoot hole hp
  have start := saddle_free_original_difference_two P r part ac bc cc qa qb qc ra sq free sep
  obtain ⟨last,four,prev⟩ := concave_level_one D start finish
    (fun i hi ip => saddle_free_original_difference_pos P r part ac bc cc qa qb qc ra sq free
      notRoot hole hp topOnly sep hi ip)
    (fun i j hi ij jp => slopes i j (by omega) ij jp) h2 before one
  have prevStep : peak-2+1 = h := by omega
  have none (q : Face G) : arity P r q < 2 := Nat.lt_of_not_ge (free (corner q))
  obtain ⟨p',_,_,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq none
  have peq : p = p' := by
    have atp := slots p
    by_contra ne
    simp [notRoot,ne,hole] at atp
  subst p'
  have regular (q : Face G) (qh : height P r (corner q) = 6*(peak-2+1)) : arity P r q ≠ 0 := by
    have qr : q ≠ r := by intro eq; rw [eq,root_height] at qh; omega
    have qp : q ≠ p := by intro eq; rw [eq,hp] at qh; omega
    simp [slots,qr,qp]
  have pos : 0 < peak-2 := by omega
  have noPeak := saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free
  have b := saddle_free_flat_black_nondecreasing P r part ac bc cc qa qb qc ra sq free pos regular
  have a := full_ears_nonincreasing P r pos
  have ds := full_level_mass_step P r (peak-2) noPeak
  have dt := full_level_mass_step P r h noPeak
  rw [prevStep] at a b
  change D (peak-2+1) - D (peak-2) = _ at ds
  change D (h+1) - D h = _ at dt
  change D h = 1 at one
  rw [prevStep,one,prev] at ds
  rw [last,finish,one] at dt
  have ⟨asame,bsame⟩ := equal_level_counts a b (by omega)
  exact ⟨last,four,prev,asame,by
    rw [←saddle_free_flat_black_card P r part ac bc cc qa qb qc ra sq free pos,
      ←saddle_free_flat_black_card P r part ac bc cc qa qb qc ra sq free (show 0 < h by omega)]
    exact bsame⟩

include part ac bc cc qa qb qc ra sq free in
/-- For a cutoff below the last two open layers, both full levels
straddling the cutoff have enough charge to absorb a loss of one. -/
theorem saddle_free_original_interior_gap {p : Face G} {peak : ℕ}
    (notRoot : p ≠ r) (hole : arity P r p = 0)
    (hp : height P r (corner p) = 6*peak)
    (topOnly : ∀ q : Face G, 6*peak ≤ height P r (corner q) → q = p)
    (sep : ¬Disk.AdjacentSquares G) {h : ℕ} (h2 : 2 ≤ h) (away : h+2 < peak) :
    2 ≤ originalLevelDifference P r h ∧ 2 ≤ originalLevelDifference P r (h+1) := by
  have bound (i : ℕ) (hi : 2 ≤ i) (before : i+1 < peak) : 2 ≤ originalLevelDifference P r i := by
    have pos := saddle_free_original_difference_pos P r part ac bc cc qa qb qc ra sq free
      notRoot hole hp topOnly sep hi (by omega)
    by_contra! small
    have one : originalLevelDifference P r i = 1 := by omega
    have last := (saddle_free_original_narrow_terminal P r part ac bc cc qa qb qc ra sq free
      notRoot hole hp topOnly sep hi (by omega) one).1
    omega
  exact ⟨bound h h2 (by omega),bound (h+1) (by omega) (by omega)⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_flat_black_card
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_flat_black_nondecreasing
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_original_difference_two
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_original_difference_concave
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_original_difference_pos
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_original_narrow_terminal
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_original_interior_gap
