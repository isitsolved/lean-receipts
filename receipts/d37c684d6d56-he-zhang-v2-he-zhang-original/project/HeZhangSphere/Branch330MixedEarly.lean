import HeZhangSphere.Branch330FractionalBondsMixedBelow
import HeZhangSphere.Branch330FractionalBondsMixedFaces
import HeZhangSphere.Branch330FractionalBondsSix
import HeZhangSphere.Branch330MixedInitial
import HeZhangSphere.Branch330MixedPeak
import HeZhangSphere.Branch330FractionalBondsSweep
import HeZhangSphere.Branch330

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
open private intersect_two from HeZhangSphere.Branch330SmallShore
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Strictly below both repairs, the mixed missed cut rolls back to a
negative original nine-edge boundary with two actual low ears. -/
theorem mixed_far_lower_only_nine {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t u : Face G} {x c0 : Fin n} (integer : 2 ≤ arity P r t)
    (fractional : Critical P r (center c0))
    {f g p F : Fin n → ℚ} (rep : MixedRepairs P r t u f g p)
    (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
      (Branch222.combine (Branch600.initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {j : ℕ} (belowT : j+2 < height P r (corner t)/6)
    (belowU : j+1 < level P r x)
    (bound : MissedLevel (G := G) F j s) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A)
    (tally : shoreCount s (!s r) A = shoreCount s (!s r) B)
    (upper : boundaryLength (G := G) (highShore P r s (j+1)) ≤ 9) :
    ∃ (m : ℕ) (q : Face G),
      Repaired P r m u f ∧ MissedLevel (G := G) f j s ∧
      6*(j+1) < height P r (corner u) ∧ height P r (corner q) = 6*(j+1) ∧ s q = !s r ∧
      let S := restoreRoot r s q
      BoundaryAt S (level P r) (j+1) ∧ charge P S (!S r) = -1 ∧
      boundaryLength (G := G) (highShore P r S (j+1)) = 9 ∧
      (lowWhites P r S (j+1)).card = 2 := by
  classical
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,eq,a,b⟩
    exact no_three_seam part ac bc cc qa qb qc R eq ⟨a,b⟩
  obtain ⟨cut,faces⟩ := mixed_lowest_band_faces P r rep anchor join full occ belowT belowU bound
  obtain ⟨m,source⟩ := rep.source
  have nodrop := no_regular_fractional_below P r part ac bc cc ra sq separate source
    cut faces zero many
  rcases source.low_exception P r j s cut with low|⟨a,q,b,w,fan,arr,qh,_,_,others⟩
  · exact (nodrop low).elim
  have qs : s q = !s r := by
    by_contra notFar
    have qr : s q = s r := by cases qa : s q <;> cases rs : s r <;> simp_all
    apply nodrop
    intro g gh
    by_cases same : g = q
    · exact same ▸ qr
    · exact others g gh same
  let h := j+1
  let S := restoreRoot r s q
  have sr : S r = s r := by simp [S,restoreRoot]
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ) := by
    simpa only [h,Nat.cast_add,Nat.cast_one] using cut e cross
  obtain ⟨samePer,div⟩ := source.perimeter P r s h flat
  obtain ⟨big,outside,atLeast⟩ := Branch222.high_shores P r sq yes no zero faces
  let R := repairedHigh r f s h
  have gt : 3 < boundaryLength (G := G) R :=
    lt_of_le_of_ne atLeast (fun eq => noThree ⟨R,eq.symm,big,outside⟩)
  have lo : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)) := by
    change 3 < boundaryLength (G := G) (repairedHigh r f s h) at gt
    rw [samePer] at gt div
    change 6 ≤ boundaryLength (G := G) (highShore P r s h)
    omega
  obtain ⟨bPeak,aPeak,bB,br,b0,tA,aA,strand,slots⟩ :=
    mixed_initial_profile P r part ac bc cc qa qb qc ra sq integer fractional
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have qA : q.val ∈ A := main_class_A_iff.mp ((arrival_color P r col proper fan arr).trans
    (main_class_A_iff.mpr ra))
  have bq : bPeak ≠ q := fun eq => main_A_not_B part qA (eq ▸ bB)
  obtain ⟨oldCut,sameHigh⟩ := source.rollback_exception P r cut qh.le qs
  have restoredB : S bPeak = !s r := restored_mixed_side_has_b_peak P r part ac bc
    qA tA aA slots oldCut (by omega) strand qs tally
  have restoredB' : S bPeak = !S r := by rwa [sr]
  have bSide : s bPeak = !s r := by simpa [S,restoreRoot,bq] using restoredB
  have inHigh := repaired_peak_above P r source br b0 ((faces bPeak).mp bSide)
  have bFull (v : Fin n) (vb : v ∈ bPeak.val) : highShore P r S h v = true :=
    decide_eq_true ⟨inHigh v vb,restoredB' ▸ strict_off_level oldCut (inHigh v vb).ne' vb⟩
  have negative : charge P S (!S r) = -1 := by
    rcases Branch222.restored_negative_or_balanced_six P r source cut qh qs zero sq lo with neg|⟨bZero,six⟩
    · exact neg
    obtain ⟨cap,capLen,_,inside,cColor⟩ :=
      Disk.cap_of_balanced_six P r sq oldCut bZero (by omega) six separate noThree
    have capA : cap.val ∈ A := main_class_A_iff.mp
      ((cColor col proper).trans (main_class_A_iff.mpr ra))
    have diff : bPeak ≠ cap := fun eq => main_A_not_B part capA (eq ▸ bB)
    have sub : bPeak.val.toFinset ⊆ cap.val.toFinset := by
      intro v vp
      exact List.mem_toFinset.mpr (inside v (bFull v (List.mem_toFinset.mp vp)))
    have intersection := intersect_two bPeak cap diff
    rw [Finset.inter_eq_left.mpr sub,
      List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp bPeak.property)).1] at intersection
    have len := (G.facial _ (List.mem_toFinset.mp bPeak.property)).2
    omega
  have chargeChange := doubleCut_restore_charge P r qs
  change charge P S (!S r) = _ at chargeChange
  rw [negative,zero] at chargeChange
  have gain : (doubleCut_removed P r s q true).card = (doubleCut_removed P r s q false).card + 1 := by
    omega
  have nine : boundaryLength (G := G) (highShore P r s h) = 9 := by
    have cover := mixed_restored_high_faces P r source cut qh.le qs faces
    have noSix := no_negative_six_fractional_below_of_cover P r sq separate noThree source
      cut faces qh qs br bq restoredB' b0 cover gain
    change (boundaryLength (G := G) (highShore P r s h)) ≤ 9 at upper
    change (boundaryLength (G := G) (highShore P r s h)) ≠ 6 at noSix
    rw [samePer] at div
    obtain ⟨d,hd⟩ := div
    change (boundaryLength (G := G) (highShore P r s h) : ℤ) = 3*d at hd
    change 6 ≤ boundaryLength (G := G) (highShore P r s h) at lo
    omega
  have ears := Branch222.original_ear_mass P r oldCut
  rw [negative,sameHigh] at ears
  change (boundaryLength (G := G) (highShore P r s h) : ℤ) =
    3*((lowWhites P r S h).card - (-1 : ℤ)) at ears
  rw [nine] at ears
  have twoEars : (lowWhites P r S h).card = 2 := by omega
  exact ⟨m,q,source,cut,by omega,qh,qs,oldCut,negative,sameHigh.symm ▸ nine,twoEars⟩

/-- The mixed construction has no missed band strictly below the
splice when the integer inward repair is still at least two bands higher. -/
theorem no_mixed_far_lower {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t u : Face G} {x c0 : Fin n} (integer : 2 ≤ arity P r t)
    (fractional : Critical P r (center c0))
    {f g p F : Fin n → ℚ} (rep : MixedRepairs P r t u f g p)
    (anchor : level P r x = height P r (corner u)/6) (fractionBand : level P r c0 = level P r x)
    (join : F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
      (Branch222.combine (Branch600.initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {j : ℕ} (belowT : j+2 < height P r (corner t)/6)
    (belowU : j+1 < level P r x)
    (bound : MissedLevel (G := G) F j s) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A)
    (tally : shoreCount s (!s r) A = shoreCount s (!s r) B) : False := by
  have upper : boundaryLength (G := G) (highShore P r s (j+1)) ≤ 9 := by
    obtain ⟨m,source⟩ := rep.source
    obtain ⟨cut,_⟩ := mixed_lowest_band_faces P r rep anchor join full occ belowT belowU bound
    exact source.width_nine P r j s sq cut zero
  obtain ⟨m,q,source,cut,late,qh,qs,old,negative,nine,ears⟩ :=
    mixed_far_lower_only_nine P r part ac bc cc qa qb qc ra sq separate
      integer fractional rep anchor join full occ belowT belowU bound yes no zero many tally upper
  let S := restoreRoot r s q
  let R := highShore P r S (j+1)
  have outside : ∃ v, R v = false := by
    obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
    have rad := incident_height (P := P) vr
    have vl : level P r v = 0 := by
      unfold level
      cases co : P.part v <;> simp [phase,co] at rad <;> omega
    exact ⟨v,by simp [R,highShore,highPart,vl]⟩
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,eq,a,b⟩
    exact no_three_seam part ac bc cc qa qb qc R eq ⟨a,b⟩
  have connected : (Disk.shoreGraph G R).Preconnected := by
    by_contra no
    obtain ⟨v,peak,low⟩ := disconnected_old_nine_has_first_peak P r old nine outside noThree no
    obtain ⟨a,_,rise,unique⟩ := mixed_fractional_peak_above_saddle P r part ac bc cc
      qa qb qc ra sq integer fractional
    rw [←unique v peak,low] at rise
    have residue := height_mod P r (center c0)
    have before : j+1 < level P r c0 := fractionBand.symm ▸ belowU
    unfold level at before
    cases co : P.part c0 <;> simp [phase,co] at residue <;> omega
  have reg (g : Face G) (gH : height P r (corner g) = 6*(j+1+1)) :
      arity P r g < 2 := by
    apply Nat.lt_of_not_ge
    intro high
    have eq := mixed_unique_integer_saddle P r sq integer fractional g high
    rw [eq] at gH
    omega
  exact fractional_negative_nine_adjacent_at P r part ac bc cc ra sq separate source cut late
    qh qs zero reg nine negative ears connected

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_far_lower_only_nine
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_far_lower
