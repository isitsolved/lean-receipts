import HeZhangSphere.Branch330IntegerFirstCharge
import HeZhangSphere.Branch330IntegerComponentLayers

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600 Seam
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
open private Branch222.along_rim from HeZhangSphere.Branch222RimPath

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem height_level_high_iff (h : ℕ) (x : Fin n) :
    6*h < height P r (center x) ↔ h ≤ level P r x := by
  have mod := height_mod P r (center x)
  unfold level
  cases v : P.part x <;> simp [phase,v] at mod <;> omega

private theorem stable_component_rim {h : ℕ} {g : Face G}
    (hi : 6*h < height P r (corner g)) {x : Fin n} (xg : x ∈ g.val) :
    h ≤ level P r x := by
  have mod := height_mod P r (corner g)
  simp [phase] at mod
  apply (height_level_high_iff P r h x).mp
  have rad := height_of_radius P r xg
  cases v : P.part x <;> simp [phase,v] at rad <;> omega

private theorem rim_in_high_component {h : ℕ} {g : Face G}
    (hi : 6*h < height P r (corner g)) {a b : Fin n}
    (ag : a ∈ g.val) (bg : b ∈ g.val) :
    highComponent P r h a b = true :=
  (highComponent_iff P r).mpr ⟨stable_component_rim P r hi bg,
    Branch222.along_rim (fun _ xg => stable_component_rim P r hi xg) ag bg⟩

private theorem boundary_of_high_component {h : ℕ} {a : Fin n} {e : Edge G}
    (mem : e ∈ gateEdges G (highComponent P r h a)) :
    (h ≤ level P r (src G e) ∧ level P r (dst G e) < h) ∨
      (h ≤ level P r (dst G e) ∧ level P r (src G e) < h) := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have hit := (gateEdges_iff e).mp mem
  cases x : highComponent P r h a (src G e) <;> cases y : highComponent P r h a (dst G e)
  · exact (hit (x.trans y.symm)).elim
  · exact .inr ⟨((highComponent_iff P r).mp y).1,
      Nat.lt_of_not_ge (fun ge => Bool.false_ne_true (x.symm.trans
        (highComponent_of_step P r y (G.symmetric _ _ adj) ge)))⟩
  · exact .inl ⟨((highComponent_iff P r).mp x).1,
      Nat.lt_of_not_ge (fun ge => Bool.false_ne_true (y.symm.trans (highComponent_of_step P r x adj ge)))⟩
  · exact (hit (x.trans y.symm)).elim

/-- Each original high component at the split has at least six rim
edges when it contains an actual face above the split. -/
theorem high_component_width_ge_six {h : ℕ} (pos : 0 < h) {g : Face G}
    (hi : 6*h < height P r (corner g)) {a : Fin n} (ag : a ∈ g.val)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    6 ≤ boundaryLength (G := G) (highComponent P r h a) := by
  classical
  let R := highComponent P r h a
  have rim {x} (xg : x ∈ g.val) : R x = true := rim_in_high_component P r hi ag xg
  obtain ⟨x,y,xy,tx,_⟩ := two_neighbors (List.mem_toFinset.mp g.property) ag
  have ax : a ≠ x := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp g.property) tx))
  have large : largeShore R := ⟨a,x,rim ag,rim (touch_ends tx).2,ax⟩
  obtain ⟨z,zr⟩ := List.exists_mem_of_length_pos (l := r.val) (by
    have := (G.facial _ (List.mem_toFinset.mp r.property)).2; omega)
  obtain ⟨w,_,_,tw,_⟩ := two_neighbors (List.mem_toFinset.mp r.property) zr
  have zw : z ≠ w := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp r.property) tw))
  have low {x} (xr : x ∈ r.val) : R x = false := by
    apply Bool.eq_false_iff.mpr
    intro tooHigh
    have up := (height_level_high_iff P r h x).mpr ((highComponent_iff P r).mp tooHigh).1
    have ht := incident_height (P := P) xr
    rcases col : P.part x <;> simp [phase,col] at ht <;> omega
  have outside : largeShore (fun x => !R x) :=
    ⟨z,w,by simp [low zr],by simp [low (touch_ends tw).2],zw⟩
  have widthPositive : 0 < boundaryLength (G := G) R := by
    rw [←gateEdges_card_eq]
    apply Finset.card_pos.mpr
    apply Classical.byContradiction
    intro none
    have flat (e : Edge G) : R (src G e) = R (dst G e) :=
      Classical.not_not.mp (fun hit => none ⟨e,(gateEdges_iff e).mpr hit⟩)
    have same := primal_connected G R flat a z
    rw [rim ag,low zr] at same
    contradiction
  have div := component_mass P r h R (fun _ hx => ((highComponent_iff P r).mp hx).1)
    (fun _ _ hx adj hv => highComponent_of_step P r hx adj hv)
  have notThree : boundaryLength (G := G) R ≠ 3 := fun eq => noThree ⟨R,eq,large,outside⟩
  change 6 ≤ boundaryLength (G := G) R
  omega

/-- The two old high components at a pure integer saddle contribute
disjoint boundary arcs, so their joint strict-side excess is at least two. -/
theorem pure_integer_saddle_difference
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G}
    (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    {h : ℕ} (pos : 0 < h) (lev : height P r (corner t) = 6*h) :
    2 ≤ originalLevelDifference P r h := by
  classical
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq integer none
  have ha : 6*h < height P r (corner peaks.aPeak) := lev ▸ peaks.aAbove
  have hb : 6*h < height P r (corner peaks.bPeak) := lev ▸ peaks.bAbove
  obtain ⟨a,aR⟩ := List.exists_mem_of_length_pos (l := peaks.aPeak.val)
    (by have := (G.facial _ (List.mem_toFinset.mp peaks.aPeak.property)).2; omega)
  obtain ⟨b,bR⟩ := List.exists_mem_of_length_pos (l := peaks.bPeak.val)
    (by have := (G.facial _ (List.mem_toFinset.mp peaks.bPeak.property)).2; omega)
  let L := highComponent P r h a
  let R := highComponent P r h b
  have apart (x : Fin n) (la : L x = true) (rb : R x = true) : False := by
    let D (z : Site G) := 6*h < height P r z
    have aHigh : D (center a) := (height_level_high_iff P r h a).mpr (stable_component_rim P r ha aR)
    have bHigh : D (center b) := (height_level_high_iff P r h b).mpr (stable_component_rim P r hb bR)
    have lift {u v : Fin n} (walk : Branch222.PrimalPath (G := G) (fun x => h ≤ level P r x) u v) :
        Relation.ReflTransGen (fun x y => Spoke x y ∧ D x ∧ D y) (center u) (center v) := by
      induction walk with
      | refl => exact .refl
      | tail _ step ih =>
        exact ih.tail ⟨Spoke.across step.1,(height_level_high_iff P r h _).mpr step.2.1,
          (height_level_high_iff P r h _).mpr step.2.2⟩
    have AL := lift ((highComponent_iff P r).mp la).2
    have BR := lift ((highComponent_iff P r).mp rb).2
    have intoA : Via D (corner peaks.aPeak) (center a) :=
      ⟨ha,Relation.ReflTransGen.single ⟨Spoke.out aR,ha,aHigh⟩⟩
    have toB := via_symm (show Via D (center b) (center x) from ⟨bHigh,BR⟩)
    have bridge : Via D (corner peaks.aPeak) (corner peaks.bPeak) :=
      ⟨ha,((intoA.2.trans AL).trans toB.2).tail ⟨Spoke.back bR,bHigh,hb⟩⟩
    apply peaks.separate
    rw [lev]
    exact bridge
  have disjoint : Disjoint (gateEdges G L) (gateEdges G R) := by
    apply Finset.disjoint_left.mpr
    intro e le re
    have lx := (gateEdges_iff e).mp le
    have rx := (gateEdges_iff e).mp re
    rcases boundary_of_high_component P r le with ⟨ls,ld⟩|⟨ld,ls⟩
    · have lLow : L (dst G e) = false :=
        Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt ld) ((highComponent_iff P r).mp h).1)
      rcases boundary_of_high_component P r re with ⟨rs,rd⟩|⟨rd,rs⟩
      · have rLow : R (dst G e) = false :=
          Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt rd) ((highComponent_iff P r).mp h).1)
        exact apart _ (Bool.eq_true_of_not_eq_false (fun eq => lx (eq.trans lLow.symm)))
          (Bool.eq_true_of_not_eq_false (fun eq => rx (eq.trans rLow.symm)))
      · omega
    · have lLow : L (src G e) = false :=
        Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt ls) ((highComponent_iff P r).mp h).1)
      rcases boundary_of_high_component P r re with ⟨rs,rd⟩|⟨rd,rs⟩
      · omega
      · have rLow : R (src G e) = false :=
          Bool.eq_false_iff.mpr (fun h => (Nat.not_le_of_gt rs) ((highComponent_iff P r).mp h).1)
        exact apart _ (Bool.eq_true_of_not_eq_false (fun eq => lx (lLow.trans eq.symm)))
          (Bool.eq_true_of_not_eq_false (fun eq => rx (rLow.trans eq.symm)))
  let H (x : Fin n) := decide (h ≤ level P r x)
  have subset : gateEdges G L ∪ gateEdges G R ⊆ gateEdges G H := by
    intro e m
    have add {x} (hit : e ∈ gateEdges G (highComponent P r h x)) :
        e ∈ gateEdges G H := (gateEdges_iff e).mpr
      ((boundary_of_high_component P r hit).elim
        (fun ⟨p,q⟩ => by simp [H,p,Nat.not_le_of_gt q])
        (fun ⟨p,q⟩ => by simp [H,p,Nat.not_le_of_gt q]))
    exact (Finset.mem_union.mp m).elim add add
  have width := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint,gateEdges_card_eq,gateEdges_card_eq,gateEdges_card_eq] at width
  have noThree := no_three_of_330 part ac bc cc qa qb qc
  have lw : 6 ≤ boundaryLength (G := G) L := high_component_width_ge_six P r pos ha aR noThree
  have rw' : 6 ≤ boundaryLength (G := G) R := high_component_width_ge_six P r pos hb bR noThree
  have mass := full_level_mass P r h
  change 3 * (originalLevelDifference P r h + ((fullEars P r h).card : ℤ)) =
    (boundaryLength (G := G) H : ℤ) at mass
  have ears := fullEars_card_le_two P r sq pos
  omega

/-- A flat black triangle represents exactly one narrow high wedge
when there are no fractional saddles. Two such wedges at one black
centroid would make the centroid a strict peak. -/
theorem pure_integer_flat_black_card
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ x : Fin n, ¬Critical P r (center x)) (h : ℕ) :
    (flatBlackTriangles P r h).card = (levelHighWedges P r h).card := by
  classical
  let X := ↥(levelHighWedges P r h)
  let Y := ↥(flatBlackTriangles P r h)
  let project (x : X) : Y := ⟨x.val.2, by
    obtain ⟨ht,wedge⟩ := (mem_levelHighWedges P r).mp x.property
    exact (mem_flatBlackTriangles P r).mpr
      ⟨wedge.black,fun g gv => (wedge_corners P r wedge gv).trans ht⟩⟩
  have onto : Function.Surjective project := by
    intro y
    obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp y.property
    obtain ⟨q,qh,high⟩ := high_wedge_of_flat_black P r part ac bc cc qa qb qc ra sq none black flat
    exact ⟨⟨(q,y.val),(mem_levelHighWedges P r).mpr ⟨qh,high⟩⟩,Subtype.ext rfl⟩
  have inj : Function.Injective project := by
    intro x y eq
    have v : x.val.2 = y.val.2 := congrArg Subtype.val eq
    obtain ⟨hx,wx⟩ := (mem_levelHighWedges P r).mp x.property
    obtain ⟨hy,wy'⟩ := (mem_levelHighWedges P r).mp y.property
    have wy : HighWedge P r y.val.1 x.val.2 := v.symm ▸ wy'
    have same : x.val.1 = y.val.1 := by
      apply Classical.byContradiction
      intro apart
      apply no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none x.val.2
      obtain ⟨L⟩ := link_exists (G := G) x.val.2
      obtain ⟨i,ix⟩ := L.corners _ wx.onFace
      obtain ⟨j,jy⟩ := L.corners _ wy.onFace
      have ij : i ≠ j := fun e => apart (ix.symm.trans (e ▸ jy))
      constructor
      · intro g gx
        rw [wedge_corners P r wx gx]
        exact wx.high
      · intro z adj
        obtain ⟨k,rfl⟩ := L.neighbors z adj
        by_cases ik : i = k
        · have jk : j ≠ k := fun e => ij (ik.trans e.symm)
          have touch : Touch y.val.1.val x.val.2 (L.nbr k) := jy ▸ (L.touches _ _).mpr jk
          exact (wy.low _ touch).trans wy.high
        · have touch : Touch x.val.1.val x.val.2 (L.nbr k) := ix ▸ (L.touches _ _).mpr ik
          exact (wx.low _ touch).trans wx.high
    exact Subtype.ext (Prod.ext same v)
  have card := Fintype.card_congr (Equiv.ofBijective project ⟨inj,onto⟩)
  simpa [X,Y] using card.symm

/-- The changes in original full-level charge are nonincreasing
through the levels strictly below the double saddle. -/
theorem pure_integer_low_difference_slopes
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    {T : ℕ} (lev : height P r (corner t) = 6*T) :
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < T →
      originalLevelDifference P r (j+1) - originalLevelDifference P r j ≤
        originalLevelDifference P r (i+1) - originalLevelDifference P r i := by
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq integer none
  have noCenter := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  have pos (g : Face G) (k : ℕ) (hp : 0 < k) (small : k < T)
      (gh : height P r (corner g) = 6*k) : arity P r g ≠ 0 := by
    intro vacant
    have a := peaks.aAbove
    have b := peaks.bAbove
    rcases (peaks.vacancies g).mp vacant with ge|ge|ge
    · rw [ge,root_height] at gh
      omega
    · rw [ge] at gh
      omega
    · rw [ge] at gh
      omega
  have adj (k : ℕ) (positive : 1 ≤ k) (before : k+1 < T) :
      originalLevelDifference P r (k+2) - originalLevelDifference P r (k+1) ≤
        originalLevelDifference P r (k+1) - originalLevelDifference P r k := by
    have black := high_wedges_nondecreasing P r (h := k) noCenter
      (fun q hq => pos q (k+1) (by omega) before hq)
    rw [←pure_integer_flat_black_card P r part ac bc cc qa qb qc ra sq none k,
      ←pure_integer_flat_black_card P r part ac bc cc qa qb qc ra sq none (k+1)] at black
    have ears := full_ears_nonincreasing P r (show 0 < k by omega)
    have lower := full_level_mass_step P r k noCenter
    have upper := full_level_mass_step P r (k+1) noCenter
    change originalLevelDifference P r (k+1) - originalLevelDifference P r k = _ at lower
    change originalLevelDifference P r (k+2) - originalLevelDifference P r (k+1) = _ at upper
    omega
  intro i j positive order top
  induction j, order using Nat.le_induction with
  | base => exact le_rfl
  | succ j order ih =>
    exact (adj j (positive.trans order) top).trans (ih (by omega))

theorem pure_integer_low_difference_ge_two
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    {h : ℕ} (h2 : 2 ≤ h) (before : 6*h ≤ height P r (corner t)) :
    2 ≤ originalLevelDifference P r h := by
  let T := height P r (corner t)/6
  have tm := height_mod P r (corner t)
  simp [phase] at tm
  have lev : height P r (corner t) = 6*T := by dsimp [T]; omega
  let D := originalLevelDifference P r
  have first : D 2 = 2 := pure_integer_first_difference_two P r part ac bc cc qa qb qc ra sq sep integer none
  have last : 2 ≤ D T := pure_integer_saddle_difference P r part ac bc cc qa qb qc ra sq
    integer none (by omega) lev
  have slopes := pure_integer_low_difference_slopes P r part ac bc cc qa qb qc ra sq integer none lev
  change 2 ≤ D h
  apply Classical.byContradiction
  intro shallow
  have drop : ∃ i, 2 ≤ i ∧ i < h ∧ D (i+1) < D i := by
    apply Classical.byContradiction
    intro noneDrop
    have mono (j : ℕ) (hj : 2 ≤ j) : j ≤ h → D 2 ≤ D j := by
      induction j, hj using Nat.le_induction with
      | base => intro; exact le_rfl
      | succ j hj ih =>
        intro jBound
        have step : D j ≤ D (j+1) := le_of_not_gt (fun drop => noneDrop ⟨j,hj,by omega,drop⟩)
        exact (ih (by omega)).trans step
    exact shallow (first ▸ mono h h2 le_rfl)
  obtain ⟨i,hi,ih,desc⟩ := drop
  have upper (j : ℕ) (hj : h ≤ j) : j ≤ T → D j ≤ D h := by
    induction j, hj using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j hj ihj =>
      intro jtop
      have step := slopes i j (by omega) (by omega) (by omega)
      change D (j+1) - D j ≤ D (i+1) - D i at step
      exact (show D (j+1) ≤ D j by omega).trans (ihj (by omega))
  exact shallow (last.trans (upper T (by omega) le_rfl))

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.high_component_width_ge_six
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_saddle_difference
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_flat_black_card
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_low_difference_ge_two
