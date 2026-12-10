import HeZhangSphere.Split222RelayBelowCoarea
import HeZhangSphere.Split222RelayBelow
import HeZhangSphere.ParallelLevelCountsShort
import HeZhangSphere.Branch222WedgeCorners

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem source_rhombus_ear {k : ℕ} {faces : List (Face G)} {edges : List (Edge G)}
    (move : SourceRhombusOnWalk P r k faces edges)
    (atHeight : height P r (corner move.finish) = 6*(k+1)) :
    move.white ∈ fullEars P r (k+1) := by
  have wedge := move.arrival.wedge
  have rad := height_of_radius P r wedge.1
  have low := wedge.2.2.1
  simp [phase,wedge.2.1,atHeight] at rad low
  exact (mem_fullEars P r).mpr ⟨wedge.2.1,by omega,fun g wg =>
    (wedge_level_corners P r wedge wg).trans atHeight⟩

variable {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)

include part ac bc cc qa qb qc ra sq none in
private theorem two_next_ears
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) {k : ℕ}
    (interior : k+1 < min (level P r u) (level P r v)) :
    2 ≤ (fullEars P r (k+1)).card := by
  classical
  obtain ⟨F,ab,bt,ca,_,_,_,_,⟨baseA,va,_,_,_,sa,ta,ma⟩,_,⟨baseC,vc,_,_,_,sc,tt,mc⟩,_,_,_⟩ :=
    traced_mixed_relay_on_rays P r part ac bc cc qa qb qc ra sq none pb tc first second
  obtain ⟨moveA⟩ := ma k (by omega)
  obtain ⟨moveC⟩ := mc k (by omega)
  obtain ⟨pA,bA,slotA,armA⟩ := ta (k+1) (by omega)
  obtain ⟨pC,bC,slotC,armC⟩ := tt (k+1) (by omega)
  have idx : 2*k+2 = 2*(k+1) := by omega
  have eqA := Option.some.inj ((idx ▸ moveA.finishSlot).symm.trans slotA)
  have eqC := Option.some.inj ((idx ▸ moveC.finishSlot).symm.trans slotC)
  have earlierA := source_rhombus_ear P r moveA (eqA ▸ Branch600.arm_height P r armA)
  have earlierC := source_rhombus_ear P r moveC (eqC ▸ Branch600.arm_height P r armC)
  have dif : moveA.finish ≠ moveC.finish := by
    rw [eqA,eqC]
    exact distinct_stopped_source_corners P r diff sa sc (by omega) armA armC
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have colA := Branch411.arrival_color P r c proper moveA.fan moveA.arrival
  have colC := Branch411.arrival_color P r c proper moveC.fan moveC.arrival
  have difWhite : moveA.white ≠ moveC.white := fun eq =>
    dif (around_distinct G c proper moveA.arrival.wedge.1 (eq.symm ▸ moveC.arrival.wedge.1)
      (colA.trans colC.symm))
  exact Finset.one_lt_card.mpr ⟨_,earlierA,_,earlierC,difWhite⟩

include part ac bc cc qa qb qc ra sq none in
private theorem no_lower_white_peak {u w : Fin n} {p : Face G} (first : MixedExit P r u p w)
    {k : ℕ} (early : k < level P r u)
    (x : Fin n) (white : P.part x = true) (lev : level P r x = k) :
    ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
  classical
  by_contra! flat
  have atCorner (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*k :=
    le_antisymm (flat g xg) (lower_relay_corner_height_ge_layer P r lev xg)
  have rem := height_mod P r (center x)
  simp [phase,white] at rem
  have xh : height P r (center x) = 6*k+4 := by unfold level at lev; omega
  have peak : CenterPeak P r x := by
    refine ⟨fun g xg => by rw [atCorner g xg,xh]; omega,?_⟩
    intro y xy
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
    have black : P.part y = false := by simp [P.cross _ _ xy,white]
    have rad := height_of_radius P r yg
    simp [phase,black,atCorner g xg] at rad
    omega
  have cap := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.1
  have same := Finset.card_le_one.mp cap x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,peak⟩) w
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first.fractional⟩)
  obtain ⟨_,_,_,_,path⟩ := first.arms
  have higher : height P r (center u) < height P r (center w) := (via_symm path).1
  rw [←same,xh] at higher
  unfold level at early
  omega

include part ac bc cc qa qb qc ra sq none in
/-- Any interior lower omitted bond has a nine-edge full threshold
above it, with exactly two old ears and old strict charge `-1`. -/
theorem lower_relay_interior_nine_residual
    (sep : ¬ Disk.AdjacentSquares G)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (interior : bond.firstLayer+1 < min (level P r u) (level P r v))
    (above : ∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r)
    (pureLevel : ∀ x, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x) :
    let h := bond.firstLayer+1
    boundaryLength (G := G) (fun x => decide (h ≤ level P r x)) = 9 ∧
    (fullEars P r h).card = 2 ∧
    charge P (fun g : Face G => decide (6*h ≤ height P r (corner g))) true = -1 ∧
    ∀ x ∈ flatBlackTriangles P r bond.firstLayer, ∀ g : Face G, x ∈ g.val →
      bond.shore g = bond.shore r := by
  classical
  dsimp only
  let k := bond.firstLayer
  have early : k < min (level P r u) (level P r v) := by omega
  obtain ⟨a,_,d,_,_,_,_,cross⟩ := bond.lowPair early
  have pos : 0 < k := by
    obtain ⟨_,sel,band⟩ := (cross a).mpr (.inl rfl)
    unfold oldEdgeLayer at band
    change level P r (src G a) ≠ level P r (dst G a) at sel
    omega
  have ears := two_next_ears P r part ac bc cc qa qb qc ra sq none diff pb tc first second interior
  have earsBound := fullEars_card_le_two P r sq (h := k+1) (by omega)
  change 2 ≤ (fullEars P r (k+1)).card at ears
  have exactEars : (fullEars P r (k+1)).card = 2 := by omega
  obtain ⟨hi,tight⟩ := lower_relay_full_width_le_ear_budget P r above pureLevel
    (no_lower_white_peak P r part ac bc cc qa qb qc ra sq none first (by omega))
    bond.matching (bond.paired _) cross
  change boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) ≤
    3*((fullEars P r (k+1)).card+1) at hi
  have lo := ParallelLevelCounts.full_width_at_least_nine_of_two_ears_next P r sq (h := k+1)
    (by omega) ears ⟨u,by omega⟩ sep noThree
  have width : boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) = 9 := by omega
  have mass := full_level_mass P r (k+1)
  change 3 * (-charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true +
      ((fullEars P r (k+1)).card : ℤ)) =
      (boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) : ℤ) at mass
  rw [exactEars,width] at mass
  refine ⟨width,exactEars,?_,?_⟩
  · change charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true = -1
    omega
  · intro x hx g xg
    by_cases on : bond.shore g = !bond.shore r
    · have capped := tight ⟨x,hx,g,xg,on⟩
      change boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) ≤
        3*(fullEars P r (k+1)).card at capped
      omega
    · cases root : bond.shore r <;> cases side : bond.shore g <;> simp_all

include part ac bc cc qa qb qc ra sq none in
/-- In the remaining interior nine-edge case the actual matching must
use a level-`k` white vertex that loses strictness at the upper threshold.
At the same time all black triangles with corners entirely in that
ring have only root-side incident corners. -/
theorem lower_relay_interior_nine_matching_residual
    (sep : ¬ Disk.AdjacentSquares G)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e +
      toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (interior : bond.firstLayer+1 < min (level P r u) (level P r v))
    (unique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
      oldEdgeLayer P r e < min (level P r u) (level P r v) → oldEdgeLayer P r e = bond.firstLayer)
    (above : ∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r)
    (pureLevel : ∀ x, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x) :
    let k := bond.firstLayer
    let s := bond.shore
    let M := bond.matching
    boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) = 9 ∧
    (fullEars P r (k+1)).card = 2 ∧
    charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true = -1 ∧
    (∀ x ∈ flatBlackTriangles P r k, ∀ g : Face G, x ∈ g.val → s g = s r) ∧
    ∃ (x : Fin n) (g : Face G), k < level P r x ∧ P.part (M.mate x) = true ∧
      level P r (M.mate x) = k ∧ Strict s (!s r) (M.mate x) ∧
      M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r := by
  classical
  dsimp only
  let k := bond.firstLayer
  let s := bond.shore
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  obtain ⟨width,ears,chargeOld,blackRoot⟩ :=
    lower_relay_interior_nine_residual P r part ac bc cc qa qb qc ra sq none sep noThree
      diff pb tc first second bond interior above pureLevel
  rcases lower_relay_matching_residual P r sq loads bond (by omega) unique with
    ⟨_,_,_,lostData,atNine⟩ | ⟨next,_⟩
  · have rootEq : S r = s r := by simp [S,root_height]
    have mask : highShore P r S k = fun x => decide (k+1 ≤ level P r x) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      change (decide (k < level P r x ∧ Strict S (!S r) x) = true) ↔
        (decide (k+1 ≤ level P r x) = true)
      simp only [decide_eq_true_eq]
      constructor
      · exact And.left
      · intro high
        refine ⟨high,?_⟩
        intro g xg
        have gh : 6*k < height P r (corner g) := by
          have rad := height_of_radius P r xg
          unfold level at high
          change k+1 ≤ height P r (center x)/6 at high
          cases c : P.part x <;> simp [phase,c] at rad <;> omega
        simp only [S,if_pos gh,rootEq]
        exact above g gh
    have upperNine : boundaryLength (G := G) (highShore P r S k) = 9 := by
      rw [mask]
      exact width
    obtain ⟨x,hx⟩ := (atNine upperNine).1
    obtain ⟨white,lev,pure,g,xg,gh,gs⟩ := lostData x hx
    have port := (Finset.mem_filter.mp hx).1
    have inHigh := (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp port).2).1
    change highShore P r S k x = true at inHigh
    have xHigh := (of_decide_eq_true inHigh : k < level P r x ∧ Strict S (!S r) x).1
    exact ⟨width,ears,chargeOld,blackRoot,x,g,xHigh,white,lev,pure,xg,gh,gs⟩
  · omega


#print axioms lower_relay_interior_nine_residual
#print axioms lower_relay_interior_nine_matching_residual
end HeZhang.FacialMap.Sphere.Branch222
