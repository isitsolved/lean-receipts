import HeZhangSphere.Split330MixedBelowRollback
import HeZhangSphere.Parallel330MixedEars

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
open private intersect_two from HeZhangSphere.Branch330SmallShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

section
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B)
include part ac bc

/-- The B peak stays on the restored far shore whenever the integer saddle lies on the original lower side or its peak stays on the same side. -/
theorem restored_mixed_side_has_b_peak_of_saddle_side {s : Face G → Bool} {h : ℕ} {q p t a : Face G}
    (qa : q.val ∈ A) (ta : t.val ∈ A) (aa : a.val ∈ A)
    (slots : ∀ g : Face G, occupancyQ P (Branch411.initial P r) g =
      1 - (if g = r then 1 else 0) - (if g = p then 1 else 0) +
        (if g = t then 1 else 0) - (if g = a then 1 else 0))
    (cut : BoundaryAt (restoreRoot r s q) (level P r) h)
    (saddleSide : restoreRoot r s q t = !s r → restoreRoot r s q a = !s r)
    (qs : s q = !s r) (tally : shoreCount s (!s r) A = shoreCount s (!s r) B) :
    restoreRoot r s q p = !s r := by
  classical
  let S := restoreRoot r s q
  let b := !s r
  change S t = b → S a = b at saddleSide
  have asym : s r ≠ b := by cases z : s r <;> simp [b,z]
  have sRoot : S r ≠ b := by simpa [S,restoreRoot] using asym
  have sQ : S q ≠ b := by simpa [S,restoreRoot] using asym
  have dis := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).2.2
  have neB (g : Face G) (ga : g.val ∈ A) : g.val ∉ B := fun gb => dis _ ga _ gb rfl
  have restoredA : shoreCount s b A = shoreCount S b A + 1 := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ S g = b)
    have eq : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b) = insert q T := by
      ext g
      by_cases gq : g = q
      · subst g
        simp [T,qa,qs,b]
      · simp [T,S,restoreRoot,gq]
    show (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b)).card = T.card+1
    rw [eq,Finset.card_insert_of_not_mem (by simp [T,sQ])]
  have restoredB : shoreCount s b B = shoreCount S b B := by
    unfold shoreCount
    congr 1
    ext g
    by_cases gq : g = q
    · subst g; simp [neB q qa]
    · simp [S,restoreRoot,gq]
  apply Classical.byContradiction
  intro nope
  have flat (e : Edge G) (cross : S (left G e) ≠ S (right G e)) :
      Branch411.initial P r (src G e) = (h : ℚ) ∧ Branch411.initial P r (dst G e) = (h : ℚ) := by
    obtain ⟨z,w⟩ := cut e cross
    simp [Branch411.initial,z,w]
  have mass (X : List (List (Fin n))) :
      (∑ g : Face G, if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
      (shoreCount S b X : ℚ) + (if t.val ∈ X ∧ S t = b then 1 else 0) -
        (if a.val ∈ X ∧ S a = b then 1 else 0) := by
    have elem (g : Face G) :
        (if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
        (if g.val ∈ X ∧ S g = b then (1 : ℚ) else 0) +
          (if g = t then if t.val ∈ X ∧ S t = b then 1 else 0 else 0) -
          (if g = a then if a.val ∈ X ∧ S a = b then 1 else 0 else 0) := by
      have localize (d : Face G) :
          (if g = d then if d.val ∈ X ∧ S d = b then (1 : ℚ) else 0 else 0) =
          if g.val ∈ X ∧ S g = b then (if g = d then 1 else 0) else 0 := by
        by_cases gd : g = d <;> simp [gd]
      rw [localize t,localize a]
      by_cases good : g.val ∈ X ∧ S g = b
      · have gr : g ≠ r := fun eq => sRoot (eq ▸ good.2)
        have gp : g ≠ p := fun eq => nope (eq ▸ good.2)
        simp only [if_pos good,slots,if_neg gr,if_neg gp,sub_zero]
      · simp [good]
    conv_lhs =>
      enter [2,g]
      rw [elem g]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [shoreCount,Finset.sum_boole]
  have aSum := shore_sum P (Branch411.initial P r) h S b flat A
    (fun l la => part.mem_iff.mp (by simp [la])) ac
  have bSum := shore_sum P (Branch411.initial P r) h S b flat B
    (fun l lb => part.mem_iff.mp (by simp [lb])) bc
  rw [mass] at aSum bSum
  simp only [ta,aa,true_and] at aSum
  simp [neB t ta,neB a aa] at bSum
  have counts : shoreCount S b A + 1 = shoreCount S b B := by
    change shoreCount s b A = shoreCount s b B at tally
    omega
  have countsQ : (shoreCount S b A : ℚ) + 1 = (shoreCount S b B : ℚ) := by
    exact_mod_cast counts
  by_cases ht : S t = b
  · simp [ht,saddleSide ht] at aSum
    linarith
  · by_cases ha : S a = b <;> simp [ht,ha] at aSum <;> linarith

end

set_option maxHeartbeats 800000 in
/-- If a mixed omission below the anchor avoids the next lowered black
tip, its restored original cut has nine edges and two low ears. This
alternative lies strictly before the integer saddle. -/
theorem mixed_below_anchor_next_black_or_restored_nine
    {A B C : List (List (Fin n))}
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
    {s : Face G → Bool} {j : ℕ}
    (belowU : j+1 < level P r x)
    (bound : MissedLevel (G := G) F j s) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A)
    (tally : shoreCount s (!s r) A = shoreCount s (!s r) B) :
    (∃ (b : Fin n) (e : Edge G), P.part b = false ∧ level P r b = j+2 ∧
      g b ≠ Branch600.initial P r b ∧ atVertex b e ∧
      s (left G e) ≠ s (right G e)) ∨
    (j+1 < height P r (corner t)/6 ∧
      ∃ (m : ℕ) (q : Face G),
        Repaired P r m u f ∧ MissedLevel (G := G) f j s ∧
        height P r (corner q) = 6*(j+1) ∧ s q = !s r ∧
        let S := restoreRoot r s q
        BoundaryAt S (level P r) (j+1) ∧ charge P S (!S r) = -1 ∧
        boundaryLength (G := G) (highShore P r S (j+1)) = 9 ∧
        (lowWhites P r S (j+1)).card = 2) := by
  classical
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,eq,a,b⟩
    exact no_three_seam part ac bc cc qa qb qc R eq ⟨a,b⟩
  by_cases blackGate : ∃ (b : Fin n) (e : Edge G), P.part b = false ∧ level P r b = j+2 ∧
      g b ≠ Branch600.initial P r b ∧ atVertex b e ∧ s (left G e) ≠ s (right G e)
  · exact .inl blackGate
  right
  have avoid (b : Fin n) (black : P.part b = false) (band : level P r b = j+2)
      (moved : g b ≠ Branch600.initial P r b) (e : Edge G) (atB : atVertex b e) :
      s (left G e) = s (right G e) := by
    by_contra cross
    exact blackGate ⟨b,e,black,band,moved,atB,cross⟩
  obtain ⟨m,source,cut,faces⟩ :=
    rep.rollback_below_anchor P r anchor join full occ belowU bound avoid
  have nodrop := no_regular_fractional_below P r part ac bc cc ra sq separate source
    cut faces zero many
  rcases source.low_exception P r j s cut with low|⟨a,q,b,w,fan,arr,qh,_,_,others⟩
  · exact (nodrop low).elim
  have qs : s q = !s r := by
    by_contra notFar
    have qr : s q = s r := by
      cases sq' : s q <;> cases rs : s r <;> simp [sq',rs] at notFar ⊢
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
  have saddleSide : S t = !s r → S aPeak = !s r := by
    intro far
    by_cases lowT : height P r (corner t)/6 ≤ j+1
    · have saddleRoot : S t = s r := by
        by_cases tr : t = r
        · simpa [tr] using sr
        obtain ⟨v,vt,low⟩ := lower_incident_center P r tr
        have modT := height_mod P r (corner t)
        simp [phase] at modT
        have vLow : level P r v < h := by
          unfold level
          dsimp [h]
          omega
        exact (low_strict_root P r oldCut vLow t vt).trans sr
      rw [saddleRoot] at far
      cases rs : s r <;> simp [rs] at far
    · have same := old_cut_integer_repair_same_side P r oldCut (by omega) strand
      exact same.symm.trans far
  have restoredB : S bPeak = !s r := restored_mixed_side_has_b_peak_of_saddle_side P r part ac bc
    qA tA aA slots oldCut saddleSide qs tally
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
  have cover := mixed_restored_high_faces P r source cut qh.le qs faces
  have noSix := no_negative_six_fractional_below_of_cover P r sq separate noThree source
    cut faces qh qs br bq restoredB' b0 cover gain
  change boundaryLength (G := G) (highShore P r s (j+1)) ≠ 6 at noSix
  have upper := source.width_nine P r j s sq cut zero
  have nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9 := by
    rw [samePer] at div
    obtain ⟨d,hd⟩ := div
    change (boundaryLength (G := G) (highShore P r s (j+1)) : ℤ) = 3*d at hd
    omega
  have before : j+1 < height P r (corner t)/6 := by
    by_cases before : j+1 < height P r (corner t)/6
    · exact before
    have aboveT := Nat.le_of_not_gt before
    have budget := (integer_ended_ray P r integer).ordinary_ear_count_at_or_above P r sq s aboveT
    have width := source.width_by_ears P r j s cut zero
    omega
  have ears := Branch222.original_ear_mass P r oldCut
  rw [negative,sameHigh] at ears
  change (boundaryLength (G := G) (highShore P r s (j+1)) : ℤ) =
    3*((lowWhites P r S h).card - (-1 : ℤ)) at ears
  rw [nine] at ears
  have twoEars : (lowWhites P r S h).card = 2 := by omega
  exact ⟨before,m,q,source,cut,qh,qs,oldCut,negative,sameHigh.symm ▸ nine,twoEars⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.restored_mixed_side_has_b_peak_of_saddle_side
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_below_anchor_next_black_or_restored_nine
