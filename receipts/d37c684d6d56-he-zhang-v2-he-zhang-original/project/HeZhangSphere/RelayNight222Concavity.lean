import HeZhangSphere.RelayNight222FirstLayer
import HeZhangSphere.ParallelLevelCountsSlope

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private relay_night_mixed_critical relay_night_flat_black_level from HeZhangSphere.RelayNight222FirstLayer
open private mixed_peak_profile to_shared_at_lower from HeZhangSphere.Branch222FractionalCutLayers
open private inward_into_wedge_unique from HeZhangSphere.WedgeProfile
open private no_lower_white_peak source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private old_ear_is_exposed from HeZhangSphere.Branch330FractionalBondsRays
open private relay_shared_floor_lt_peak from HeZhangSphere.Takeover222RelayBuildClosure

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private noncomputable def relay_night_wedge_to_flat {h : ℕ} (x : ↥(levelHighWedges P r h)) :
    ↥(flatBlackTriangles P r h) :=
  ⟨x.val.2,by
    obtain ⟨ht,wedge⟩ := (mem_levelHighWedges P r).mp x.property
    exact (mem_flatBlackTriangles P r).mpr
      ⟨wedge.black,fun q hq => (wedge_corners P r wedge hq).trans ht⟩⟩

private theorem relay_night_wedge_to_flat_injective {h : ℕ}
    (noPeak : ∀ x ∈ flatBlackTriangles P r h, ¬CenterPeak P r x) :
    Function.Injective (relay_night_wedge_to_flat P r (h := h)) := by
  classical
  intro a b equal
  have eq : a.val.2 = b.val.2 := congrArg Subtype.val equal
  obtain ⟨ah,aw⟩ := (mem_levelHighWedges P r).mp a.property
  obtain ⟨bh,bw⟩ := (mem_levelHighWedges P r).mp b.property
  have aFlat : a.val.2 ∈ flatBlackTriangles P r h := (relay_night_wedge_to_flat P r a).property
  have flat := (mem_flatBlackTriangles P r).mp aFlat
  obtain ⟨L⟩ := link_exists (G := G) a.val.2
  obtain ⟨i,hi⟩ := L.corners a.val.1 aw.onFace
  obtain ⟨j,hj⟩ := L.corners b.val.1 (eq.symm ▸ bw.onFace)
  have heightA : height P r (center a.val.2) = 6*h+2 := by
    have rad := height_of_radius P r aw.onFace
    have high := aw.high
    simp [phase,aw.black,ah] at rad high
    omega
  have existsHigh : ∃ x ∈ G.neighbors a.val.2, 6*h < height P r (center x) := by
    by_contra! absent
    apply noPeak _ aFlat
    refine ⟨fun q aq => by rw [flat.2 q aq,heightA]; omega,fun x adj => ?_⟩
    have le := absent x adj
    change height P r (center x) < height P r (center a.val.2)
    omega
  obtain ⟨x,adj,xh⟩ := existsHigh
  obtain ⟨l,hl⟩ := L.neighbors x adj
  have il : i = l := by
    apply Classical.byContradiction
    intro different
    have touch : Touch a.val.1.val a.val.2 x := hi ▸ hl ▸ (L.touches i l).mpr different
    have lo := aw.low x touch
    omega
  have jl : j = l := by
    apply Classical.byContradiction
    intro different
    have touch : Touch b.val.1.val b.val.2 x := hj ▸ hl ▸ eq ▸ (L.touches j l).mpr different
    have lo := bw.low x touch
    omega
  exact Subtype.ext (Prod.ext (hi.symm.trans ((congrArg L.face (il.trans jl.symm)).trans hj)) eq)

/-- A band whose flat black centroids are all noncritical and nonterminal
has exactly one narrow wedge per flat black centroid. -/
theorem relay_night_flat_black_card {h : ℕ}
    (noCritical : ∀ x ∈ flatBlackTriangles P r h, ¬Critical P r (center x))
    (noPeak : ∀ x ∈ flatBlackTriangles P r h, ¬CenterPeak P r x) :
    (flatBlackTriangles P r h).card = (levelHighWedges P r h).card := by
  classical
  let X := ↥(levelHighWedges P r h)
  let Y := ↥(flatBlackTriangles P r h)
  let project : X → Y := relay_night_wedge_to_flat P r
  have onto : Function.Surjective project := by
    intro y
    obtain ⟨q,hq,wedge⟩ := (relay_night_flat_black_wedge_or_critical P r y.property).resolve_left
      (noCritical y.val y.property)
    exact ⟨⟨(q,y.val),(mem_levelHighWedges P r).mpr ⟨hq,wedge⟩⟩, Subtype.ext rfl⟩
  have inj : Function.Injective project := relay_night_wedge_to_flat_injective P r noPeak
  simpa only [X,Y,Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective project ⟨inj,onto⟩)).symm

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
variable (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)

include part ac bc cc qa qb qc ra sq none in
theorem relay_night_flat_black_nondecreasing
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {h : ℕ} (early : h+1 ≤ min (level P r u) (level P r v)) :
    (flatBlackTriangles P r h).card ≤ (flatBlackTriangles P r (h+1)).card := by
  classical
  let floor := min (level P r u) (level P r v)
  have highW : floor < level P r w := relay_shared_floor_lt_peak P r first second diff
  obtain ⟨regular,unique⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have noPeak (x : Fin n) (low : level P r x ≤ h+1) : ¬CenterPeak P r x := by
    intro peak
    have eq := unique x peak
    rw [eq] at low
    omega
  have noCritical (x : Fin n) (low : level P r x ≤ h) : ¬Critical P r (center x) := by
    intro critical
    let D : Finset (Site G) := {center x, center u, center v}
    have cu := relay_night_mixed_critical P r first
    have cv := relay_night_mixed_critical P r second
    have xu : x ≠ u := fun eq => by rw [eq] at low; omega
    have xv : x ≠ v := fun eq => by rw [eq] at low; omega
    have all : ∀ z ∈ D, Critical P r z := by
      intro z hz
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    have bound := joint_budget P r sq all
    simp [D,xu,xv,diff] at bound
  rw [relay_night_flat_black_card P r (fun x hx => noCritical x (relay_night_flat_black_level P r hx).le)
    (fun x hx => noPeak x (by have := relay_night_flat_black_level P r hx; omega))]
  let X := ↥(levelHighWedges P r h)
  let Y := ↥(levelHighWedges P r (h+1))
  have forward (a : X) : ∃ (q : Face G) (b y : Fin n),
      Inward P r a.val.1 q a.val.2 y ∧ height P r (corner q) = 6*(h+1) ∧ HighWedge P r q b := by
    obtain ⟨ah,aw⟩ := (mem_levelHighWedges P r).mp a.property
    have rad := height_of_radius P r aw.onFace
    have high := aw.high
    have xl : level P r a.val.2 = h := by
      simp [phase,aw.black,ah] at rad high
      unfold level
      omega
    rcases first_step P r aw with peak|⟨y,adj,peak|⟨q,move⟩⟩
    · exact (noPeak _ (by omega) peak).elim
    · have edge := level_step r adj aw.black
      exact (noPeak _ (by omega) peak).elim
    · have rise := move.rise
      have qh : height P r (corner q) = 6*(h+1) := by omega
      have centerAbove {x : Fin n} (lower : h+1 ≤ level P r x) :
          6*(h+1) < height P r (center x) := by
        have mod := height_mod P r (center x)
        unfold level at lower
        cases col : P.part x <;> simp [phase,col] at mod <;> omega
      have uHeight := centerAbove (early.trans (min_le_left _ _))
      have vHeight := centerAbove (early.trans (min_le_right _ _))
      have pHigh := (to_shared_at_lower P r first uHeight).1
      have tHigh := (to_shared_at_lower P r second vHeight).1
      have qr : q ≠ r := by intro eq; rw [eq,root_height] at qh; omega
      have qp : q ≠ p := by intro eq; rw [eq] at qh; omega
      have qt : q ≠ t := by intro eq; rw [eq] at qh; omega
      obtain ⟨b,aw'⟩ := (move.continues P r).resolve_left (by rw [regular q qr qp qt]; decide)
      exact ⟨q,b,y,move,qh,aw'⟩
  choose q b y step atHeight wedge using forward
  let f (a : X) : Y := ⟨(q a,b a),(mem_levelHighWedges P r).mpr ⟨atHeight a,wedge a⟩⟩
  have inj : Function.Injective f := by
    intro a d equal
    have eq : (q a,b a) = (q d,b d) := congrArg Subtype.val equal
    have other : Inward P r d.val.1 (q a) d.val.2 (y d) := (Prod.mk.inj eq).1.symm ▸ step d
    obtain ⟨eqFace,eqVert⟩ := inward_into_wedge_unique P r (step a) other (wedge a)
    exact Subtype.ext (Prod.ext eqFace eqVert)
  have lift := relay_night_wedge_to_flat_injective P r (h := h+1)
    (fun x hx => noPeak x (relay_night_flat_black_level P r hx).le)
  exact le_trans (by simpa only [X,Y,Fintype.card_coe] using Fintype.card_le_of_injective f inj)
    (by simpa only [Y,Fintype.card_coe] using Fintype.card_le_of_injective _ lift)

include part ac bc cc qa qb qc ra sq none in
/-- Both traced source walks still reach the first saddle's original
integer ring, so the bound of two old ears is attained up to that ring. -/
theorem relay_night_two_ears_through_first_floor
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {h : ℕ} (pos : 0 < h) (early : h ≤ min (level P r u) (level P r v)) :
    (fullEars P r h).card = 2 := by
  classical
  by_cases one : h = 1
  · subst h
    exact ParallelLevelCounts.fullEars_card_one P r sq
  obtain ⟨_,_,_,_,_,_,_,_,⟨baseA,va,_,_,_,stopA,traceA,stepsA⟩,_,⟨baseC,vc,_,_,_,stopC,traceC,stepsC⟩,_,_,_⟩ :=
    traced_mixed_relay_with_terminal_rhombi P r part ac bc cc qa qb qc ra sq none pb tc first second
  let k := h-1
  obtain ⟨moveA⟩ := stepsA k (by omega)
  obtain ⟨moveC⟩ := stepsC k (by omega)
  obtain ⟨g,a,ag,armA⟩ := traceA k (by omega)
  obtain ⟨q,b,bq,armC⟩ := traceC k (by omega)
  have ga : moveA.start = g := Option.some.inj (moveA.startSlot.symm.trans ag)
  have cq : moveC.start = q := Option.some.inj (moveC.startSlot.symm.trans bq)
  have hg := Branch600.arm_height P r armA
  have hq := Branch600.arm_height P r armC
  have sA : height P r (corner moveA.start) = 6*k := ga ▸ hg
  have sC : height P r (corner moveC.start) = 6*k := cq ▸ hq
  have eA := source_rhombus_ear P r moveA (by have := moveA.arrival.unitRise; omega)
  have eC := source_rhombus_ear P r moveC (by have := moveC.arrival.unitRise; omega)
  have whiteDistinct : moveA.white ≠ moveC.white := by
    intro eq
    have levA := Branch411.arrival_levels P r moveA.fan moveA.arrival
    have levC := Branch411.arrival_levels P r moveC.fan moveC.arrival
    have same : moveA.black = moveC.black := by
      by_contra different
      have adj : moveC.black ∈ G.neighbors moveA.white :=
        eq.symm ▸ G.symmetric _ _ moveC.arrival.across
      have other := levA.2.2.2 _ adj (fun eq => different eq.symm)
      rw [sA] at other
      have atC := levC.1
      rw [sC] at atC
      omega
    have sameSource : moveA.start = moveC.start := by
      by_contra different
      have heightC := moveA.fan.2.2 moveC.start (same.symm ▸ moveC.fan.2.1) (fun eq => different eq.symm)
      omega
    have cornerEq : g = q := ga.symm.trans (sameSource.trans cq)
    exact distinct_stopped_source_corners P r diff stopA stopC (by dsimp [k]; omega) armA armC cornerEq
  have le := fullEars_card_le_two P r sq pos
  have two := Finset.one_lt_card.mpr ⟨moveA.white,eA,moveC.white,eC,whiteDistinct⟩
  change 1 < (fullEars P r (k+1)).card at two
  rw [show k+1 = h by dsimp [k]; omega] at two
  omega

private theorem relay_night_mixed_ended_ray {u w : Fin n} {p : Face G}
    (exit : MixedExit P r u p w) : EndedRay P r (level P r u) := by
  have one {q : Face G} (h : Third P r q u) : EndedRay P r (level P r u) := by
    obtain ⟨g,xg,gh⟩ := black_has_low_corner P r h.black
    rw [h.flat g xg] at gh
    have mod := height_mod P r (corner q)
    simp only [phase] at mod
    have eq : level P r u = height P r (corner q) / 6 := by unfold level; omega
    exact eq.symm ▸ h.ended_ray P r
  have two {q t : Face G} {b : Fin n} (h : TwoThirds P r q b u t) :
      EndedRay P r (level P r u) := by
    obtain ⟨_,_,_,ph,uh⟩ := two_thirds_trace P r h
    have eq : level P r u = height P r (corner q) / 6 := by unfold level; omega
    exact eq.symm ▸ h.ended_ray P r
  cases exit.port with
  | third _ _ _ _ h _ _ _ _ => exact one h
  | twoThirds h _ _ _ _ _ _ => exact two h

private theorem relay_night_full_ear_two_high_neighbors {k : ℕ} {x : Fin n}
    (ear : x ∈ fullEars P r (k+1)) :
    largeShore (fun y : Fin n => decide (k+1 ≤ level P r y)) := by
  obtain ⟨white,xh,full⟩ := (mem_fullEars P r).mp ear
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨c,proper⟩ := face_three_color G
  have aColor : ∃ i : Fin 3, c (L.face i) = c r := by
    have distinct : Function.Injective (fun i => c (L.face i)) :=
      fun i j eq => L.faces (around_distinct G c proper (L.incident i) (L.incident j) eq)
    exact (Finite.surjective_of_injective distinct) (c r)
  obtain ⟨i,ac⟩ := aColor
  have high {j : Fin 3} (ij : i ≠ j) : k+1 ≤ level P r (L.nbr j) := by
    let b := L.nbr j
    by_contra! low
    change level P r b < k+1 at low
    have adj : x ∈ G.neighbors b := G.symmetric _ _ (L.adjacent j)
    have black : P.part b = false := by
      simpa [b,white] using P.cross _ _ (L.adjacent j)
    obtain ⟨g,bg,bh⟩ := black_has_low_corner P r black
    have gh : height P r (corner g) = 6*k := by
      have step := level_step r adj black
      have xl : level P r x = k := by unfold level; omega
      have bl : level P r b = k := by omega
      unfold level at bl
      have mod := height_mod P r (corner g)
      simp [phase] at mod
      omega
    have notOn : x ∉ g.val := fun inc => by have := full g inc; omega
    have f : Fan P r g b := by
      refine ⟨black,bg,fun q bq ne => ?_⟩
      rw [gh]
      exact full q (other_corners_shared adj bg notOn bq ne)
    have xIn := (touch_ends ((L.touches i j).mpr ij)).1
    have bIn := (touch_ends ((L.touches i j).mpr ij)).2
    have same := around_distinct G c proper bg bIn
      ((fan_root_color P r c proper f).trans ac.symm)
    exact notOn (same.symm ▸ xIn)
  obtain ⟨j,l,ij,il,jl⟩ : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l :=
    (by decide : ∀ z : Fin 3, ∃ j l : Fin 3, z ≠ j ∧ z ≠ l ∧ j ≠ l) i
  exact ⟨L.nbr j,L.nbr l,decide_eq_true (high ij),decide_eq_true (high il),fun eq => jl (L.nbrs eq)⟩

private theorem relay_night_difference_positive_after_stop
    (sq : r.val.length = 4)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {k : ℕ} (ended : EndedRay P r k) {w : Fin n} (high : k < level P r w) :
    1 ≤ originalLevelDifference P r (k+1) := by
  classical
  let R (x : Fin n) := decide (k+1 ≤ level P r x)
  let S (g : Face G) := decide (6*(k+1) ≤ height P r (corner g))
  have cut : BoundaryAt S (level P r) k := by
    simpa only [Nat.add_sub_cancel] using full_level_boundary P r (k+1) (by omega)
  have root : S r = false := by simp [S,root_height]
  have ears : (fullEars P r (k+1)).card ≤ 1 := by
    have sub : fullEars P r (k+1) ⊆ lowWhites P r S k := by
      intro x hx
      obtain ⟨white,xh,faces⟩ := (mem_fullEars P r).mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,?_,?_⟩
      · unfold level
        omega
      · rw [root]
        exact fun g xg => decide_eq_true (faces g xg).ge
    exact (Finset.card_le_card sub).trans
      ((Finset.card_le_card (old_ear_is_exposed P r cut)).trans (ended.ordinary_ear_count_at_or_above P r sq S le_rfl))
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨b,d,bd,tb,td⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have off {x : Fin n} (xr : x ∈ r.val) : R x = false := by
    have rad := height_of_radius P r xr
    have xl : level P r x = 0 := by
      unfold level
      cases color : P.part x <;> simp [phase,color,root_height] at rad <;> omega
    exact decide_eq_false (by omega)
  have lower : largeShore (fun x => !R x) :=
    ⟨b,d,by simp [off (touch_ends tb).2],by simp [off (touch_ends td).2],bd⟩
  have width := at_least_three_crossings (G := G) R ⟨w,decide_eq_true high⟩ ⟨a,off ar⟩
  have mass := full_level_mass P r (k+1)
  change 3*(originalLevelDifference P r (k+1) + ((fullEars P r (k+1)).card : ℤ)) =
    (boundaryLength (G := G) R : ℤ) at mass
  by_cases existsEar : (fullEars P r (k+1)).Nonempty
  · obtain ⟨x,hx⟩ := existsEar
    have upper := relay_night_full_ear_two_high_neighbors P r hx
    have ne : boundaryLength (G := G) R ≠ 3 := fun eq => noThree ⟨R,eq,upper,lower⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp existsEar,Finset.card_empty] at mass
    omega

include part ac bc cc qa qb qc ra sq none in
/-- From the second integer level through the first saddle ring, the full original high shore has black excess at least two. -/
theorem relay_night_full_difference_through_first_floor
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {h : ℕ} (pos : 2 ≤ h) (early : h ≤ min (level P r u) (level P r v)) :
    2 ≤ originalLevelDifference P r h := by
  classical
  let floor := min (level P r u) (level P r v)
  let D := originalLevelDifference P r
  change 2 ≤ D h
  have highW : floor < level P r w := relay_shared_floor_lt_peak P r first second diff
  have eqEars (j : ℕ) (jp : 0 < j) (low : j ≤ floor) : (fullEars P r j).card = 2 :=
    relay_night_two_ears_through_first_floor P r part ac bc cc qa qb qc ra sq none diff pb tc first second jp low
  have step (j : ℕ) (jp : 0 < j) (low : j ≤ floor) :
      D (j+1) - D j = 2 - ((flatBlackTriangles P r j).card : ℤ) := by
    have noWhite : whiteBandPeaks P r j = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro x hx
      obtain ⟨_,lev,peak⟩ := (mem_whiteBandPeaks P r).mp hx
      have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2 x peak
      rw [unique] at lev
      omega
    have mass := full_level_mass_step_with_peaks P r j
    rw [noWhite,Finset.card_empty,eqEars j jp low] at mass
    exact by simpa only [Nat.cast_ofNat,Nat.cast_zero,add_zero] using mass
  have firstDiff : D 1 = 0 := by simp [D,originalLevelDifference,full_level_first_charge_zero]
  have noFlat := relay_night_no_first_flat_black P r part ac bc cc qa qb qc ra sq none sep diff pb tc
    first second (by omega)
  have secondDiff : D 2 = 2 := by
    have mass := step 1 (by omega) (by omega)
    change D 2 - D 1 = 2 - ((flatBlackTriangles P r 1).card : ℤ) at mass
    rw [firstDiff,noFlat,Finset.card_empty] at mass
    omega
  have positive (j : ℕ) (jp : 2 ≤ j) (low : j ≤ floor+1) : 1 ≤ D j := by
    by_cases endBand : j = floor+1
    · subst j
      have ended : EndedRay P r floor := by
        rcases le_total (level P r u) (level P r v) with le|le
        · simpa [floor,min_eq_left le] using relay_night_mixed_ended_ray P r first
        · simpa [floor,min_eq_right le] using relay_night_mixed_ended_ray P r second
      exact relay_night_difference_positive_after_stop P r sq noThree ended highW
    have lower : j ≤ floor := by omega
    have width := ParallelLevelCounts.full_width_at_least_nine_of_two_ears_next P r sq jp
      (eqEars j (by omega) lower).ge ⟨w,by omega⟩ sep noThree
    have mass := full_level_mass P r j
    change 3*(D j + ((fullEars P r j).card : ℤ)) =
      (boundaryLength (G := G) (fun x => decide (j ≤ level P r x)) : ℤ) at mass
    rw [eqEars j (by omega) lower] at mass
    omega
  by_contra! small
  have drop : ∃ i : ℕ, 2 ≤ i ∧ i < h ∧ D (i+1) < D i := by
    by_contra absent
    have never (i : ℕ) (i2 : 2 ≤ i) (ih : i < h) : D i ≤ D (i+1) :=
      le_of_not_gt (fun dec => absent ⟨i,i2,ih,dec⟩)
    have mono : ∀ j : ℕ, 2 ≤ j → j ≤ h → D 2 ≤ D j := by
      intro j j2
      induction j, j2 using Nat.le_induction with
      | base => intro; exact le_rfl
      | succ j j2 ih =>
        intro bound
        exact (ih (by omega)).trans (never j j2 (by omega))
    have bound := mono h pos le_rfl
    omega
  obtain ⟨i,i2,ih,dec⟩ := drop
  have monotone : ∀ j : ℕ, i ≤ j → j ≤ h →
      (flatBlackTriangles P r i).card ≤ (flatBlackTriangles P r j).card := by
    intro j ij
    induction j, ij using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j ij ih =>
      intro jh
      exact (ih (by omega)).trans (relay_night_flat_black_nondecreasing P r part ac bc cc qa qb qc ra sq none
        diff pb tc first second (by omega))
  have flat := monotone h (by omega) le_rfl
  have before := step i (by omega) (by omega)
  have after := step h (by omega) (by omega)
  have stillPositive := positive (h+1) (by omega) (by omega)
  omega

include part ac bc cc qa qb qc ra sq none in
/-- No missed bond below the first saddle can be confined to its
first original ring. Any remaining pre-saddle omission must also cross
the saddle ring, in the same integer band as both saddles. -/
theorem GuardedRelayResidual.below_first_floor_must_span
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (early : cut.bond.firstLayer < min (level P r u) (level P r v)) :
    cut.bond.firstLayer+1 = min (level P r u) (level P r v) ∧
    ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v) := by
  classical
  rcases cut.lowerShore early with ⟨_,above,pure⟩|span
  · exfalso
    obtain ⟨a,_,_,_,_,_,_,ports⟩ := cut.bond.lowPair early
    obtain ⟨_,old,layer⟩ := (ports a).mpr (.inl rfl)
    let k := cut.bond.firstLayer
    have pos : 0 < k := by
      change oldEdgeLayer P r a = k at layer
      unfold oldEdgeLayer at layer
      unfold selected at old
      omega
    have next : k+1 ≤ min (level P r u) (level P r v) := early
    have edgeBound := (lower_relay_full_width_le_ear_budget P r above pure
      (no_lower_white_peak P r part ac bc cc qa qb qc ra sq none first (by omega))
      cut.bond.matching (cut.bond.paired _) ports).1
    change boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) ≤
      3*((fullEars P r (k+1)).card+1) at edgeBound
    have mass := full_level_mass P r (k+1)
    change 3*(originalLevelDifference P r (k+1) + ((fullEars P r (k+1)).card : ℤ)) =
      (boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) : ℤ) at mass
    have excess := relay_night_full_difference_through_first_floor P r part ac bc cc qa qb qc ra sq none
      sep noThree diff pb tc first second (by omega : 2 ≤ k+1) next
    omega
  · exact span

include part ac bc cc qa qb qc ra sq none in
/-- A guarded relay omission cannot start strictly more than one
integer layer below the first saddle. -/
theorem GuardedRelayResidual.no_strict_interior_cut
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (interior : cut.bond.firstLayer+1 < min (level P r u) (level P r v)) : False := by
  have span := cut.below_first_floor_must_span P r part ac bc cc qa qb qc ra sq none
    sep noThree diff pb tc first second (by omega)
  omega

#print axioms relay_night_flat_black_card
#print axioms relay_night_flat_black_nondecreasing
#print axioms relay_night_two_ears_through_first_floor
#print axioms relay_night_full_difference_through_first_floor
#print axioms GuardedRelayResidual.below_first_floor_must_span
#print axioms GuardedRelayResidual.no_strict_interior_cut

end HeZhang.FacialMap.Sphere.Branch222
