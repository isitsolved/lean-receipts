import HeZhangSphere.Takeover222CompleteFirstLayer
import HeZhangSphere.RelayNight222Concavity

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private no_center_critical_of_two_saddles from HeZhangSphere.Takeover222CompleteFirstLayer
open private relay_night_flat_black_level from HeZhangSphere.RelayNight222FirstLayer
open private inward_into_wedge_unique from HeZhangSphere.WedgeProfile

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s t : Face G}
    (st : s ≠ t) (ss : 2 ≤ arity P r s) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r s t)

include part ac bc cc qa qb qc ra sq st ss ts

/-- Narrow high wedges at every strictly lower layer inject into the
ones at the next strictly lower layer. -/
theorem square_core_flat_black_nondecreasing {h : ℕ} (early : h+1 < d.layer+1) :
    (flatBlackTriangles P r h).card ≤ (flatBlackTriangles P r (h+1)).card := by
  classical
  have regular := square_core_old_arity P r part ac bc cc qa qb qc ra sq st ss ts d
  have peaks := square_core_center_peaks P r part ac bc cc qa qb qc ra sq st ss ts d
  have sqLevel := ((highComponent_iff P r).mp ((d.sideQ_single d.sideQ).mpr rfl)).1
  have stLevel := ((highComponent_iff P r).mp ((d.sideT_single d.sideT).mpr rfl)).1
  have noPeak (x : Fin n) (low : level P r x ≤ h+1) : ¬CenterPeak P r x := by
    intro peak
    rcases peaks x peak with eq|eq <;> rw [eq] at low <;> omega
  have noCritical := no_center_critical_of_two_saddles P r sq st ss ts
  have flatCard {j : ℕ} (small : j ≤ h+1) :
      (flatBlackTriangles P r j).card = (levelHighWedges P r j).card :=
    relay_night_flat_black_card P r (fun x _ => noCritical x)
      (fun x hx => noPeak x ((relay_night_flat_black_level P r hx).le.trans small))
  rw [flatCard (by omega : h ≤ h+1),flatCard le_rfl]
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
      have qr : q ≠ r := by intro eq; rw [eq,root_height] at qh; omega
      have qQ : q ≠ s := by intro eq; rw [eq,d.heightQ] at qh; omega
      have qT : q ≠ t := by intro eq; rw [eq,d.heightT] at qh; omega
      have qp : q ≠ d.peak := by
        intro eq
        have peak := d.moveQ.rise
        rw [eq] at qh
        rw [qh,d.heightQ] at peak
        omega
      obtain ⟨b,aw'⟩ := (move.continues P r).resolve_left (by rw [regular q qr qp qQ qT]; decide)
      exact ⟨q,b,y,move,qh,aw'⟩
  choose q b y step atHeight wedge using forward
  let f (a : X) : Y := ⟨(q a,b a),(mem_levelHighWedges P r).mpr ⟨atHeight a,wedge a⟩⟩
  have inj : Function.Injective f := by
    intro a d equal
    have eq : (q a,b a) = (q d,b d) := congrArg Subtype.val equal
    have other : Inward P r d.val.1 (q a) d.val.2 (y d) := (Prod.mk.inj eq).1.symm ▸ step d
    obtain ⟨eqFace,eqVert⟩ := inward_into_wedge_unique P r (step a) other (wedge a)
    exact Subtype.ext (Prod.ext eqFace eqVert)
  simpa only [X,Y,Fintype.card_coe] using Fintype.card_le_of_injective f inj

include d in
private theorem square_core_no_white_band_peak (h : ℕ) : whiteBandPeaks P r h = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro x hx
  obtain ⟨white,_,peak⟩ := (mem_whiteBandPeaks P r).mp hx
  rcases square_core_center_peaks P r part ac bc cc qa qb qc ra sq st ss ts d x peak with eq|eq
  · rw [eq,((high_mem P r).mp d.sideQOnSaddle).2.1] at white
    contradiction
  · rw [eq,((high_mem P r).mp d.sideTOnSaddle).2.1] at white
    contradiction

include d in
private theorem square_core_charge_step (h : ℕ) :
    originalLevelDifference P r (h+1) - originalLevelDifference P r h =
      ((fullEars P r h).card : ℤ) - ((flatBlackTriangles P r h).card : ℤ) := by
  have step := full_level_mass_step_with_peaks P r h
  rw [square_core_no_white_band_peak P r part ac bc cc qa qb qc ra sq st ss ts d h,
    Finset.card_empty,Nat.cast_zero,add_zero] at step
  exact step

/-- All original upper thresholds from the second layer through the
double saddle have signed strict difference at least two. -/
theorem square_core_original_difference_ge_two
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {h : ℕ} (low : 2 ≤ h) (hi : h ≤ d.layer+1) :
    2 ≤ originalLevelDifference P r h := by
  classical
  let D := originalLevelDifference P r
  have slopeStep (k : ℕ) (pos : 0 < k) (before : k+1 < d.layer+1) :
      D (k+2) - D (k+1) ≤ D (k+1) - D k := by
    have a := full_ears_nonincreasing P r pos
    have b := square_core_flat_black_nondecreasing P r part ac bc cc qa qb qc ra sq st ss ts d before
    have first := square_core_charge_step P r part ac bc cc qa qb qc ra sq st ss ts d k
    have second := square_core_charge_step P r part ac bc cc qa qb qc ra sq st ss ts d (k+1)
    change D (k+1) - D k = _ at first
    change D (k+2) - D (k+1) = _ at second
    omega
  have slope (i j : ℕ) (pos : 0 < i) (ij : i ≤ j) (before : j < d.layer+1) :
      D (j+1) - D j ≤ D (i+1) - D i := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      exact (slopeStep j (by omega) before).trans (ih (by omega))
  have start : D 2 = 2 := by
    have step := square_core_charge_step P r part ac bc cc qa qb qc ra sq st ss ts d 1
    rw [square_core_no_first_flat_black P r part ac bc cc qa qb qc ra sq st ss ts d sep,
      Finset.card_empty,ParallelLevelCounts.fullEars_card_one P r sq] at step
    change D 2 - D 1 = _ at step
    have first : D 1 = 0 := neg_eq_zero.mpr (full_level_first_charge_zero P r)
    omega
  have finish : 2 ≤ D (d.layer+1) := by
    have mass := full_level_mass P r (d.layer+1)
    have ears := fullEars_card_le_two P r sq (h := d.layer+1) (Nat.succ_pos _)
    have width := square_core_terminal_full_width P r d noThree
    change 3 * (D (d.layer+1) + ((fullEars P r (d.layer+1)).card : ℤ)) = _ at mass
    omega
  change 2 ≤ D h
  apply le_of_not_gt
  intro bad
  have drop : ∃ i, 2 ≤ i ∧ i < h ∧ D (i+1) < D i := by
    apply Classical.byContradiction
    intro noDrop
    have rise (i : ℕ) (a : 2 ≤ i) (b : i < h) : D i ≤ D (i+1) :=
      le_of_not_gt (fun fall => noDrop ⟨i,a,b,fall⟩)
    have mono : ∀ j, 2 ≤ j → j ≤ h → D 2 ≤ D j := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => intro; exact le_rfl
      | succ j hj ih =>
        intro jh
        exact (ih (by omega)).trans (rise j hj (by omega))
    have bound := mono h low le_rfl
    omega
  obtain ⟨i,ipos,ih,fall⟩ := drop
  have after : ∀ j, h ≤ j → j ≤ d.layer+1 → D j ≤ D h := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j hj ihj =>
      intro jh
      have step := slope i j (by omega) (by omega) (by omega)
      exact (show D (j+1) ≤ D j by omega).trans (ihj (by omega))
  have bound := after (d.layer+1) hi le_rfl
  omega

#print axioms square_core_flat_black_nondecreasing
#print axioms square_core_original_difference_ge_two

end HeZhang.FacialMap.Sphere.Branch222
