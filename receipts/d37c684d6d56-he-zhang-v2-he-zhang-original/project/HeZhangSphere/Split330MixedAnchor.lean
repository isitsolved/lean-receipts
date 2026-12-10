import HeZhangSphere.Branch330MixedInnerBand
import HeZhangSphere.Branch330MixedRecorded
import HeZhangSphere.Branch330MixedRemaining

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The fractional arm cannot supply the root-colored inward move
required by a cut strictly above the splice and below the integer rim. -/
theorem no_mixed_anchor_inner_band {t u : Face G} {v x : Fin n} {f g p F : Fin n → ℚ}
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (rep : MixedRepairs P r t u f g p) (ur : u ≠ r)
    (anchor : level P r x = height P r (corner u)/6)
    (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ a, 1 ≤ occupancyQ P F a)
    {s : Face G → Bool} {k : ℕ} (belowT : k+1 < height P r (corner t)/6)
    (aboveU : level P r x < k) (bound : MixedLevelCut F s (k : ℚ))
    (yes : ∃ a, s a = true) (no : ∃ a, s a = false)
    (zero : charge P s (!s r) = 0) (sq : r.val.length = 4)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) : False := by
  classical
  obtain ⟨a,d,b,w,mv,lb,lowered,rootColor⟩ := mixed_inner_band_forces_root_color
    P r rep anchor ended join full (fun a => by linarith [occ a])
    belowT aboveU bound yes no zero sq sep noThree
  have changed : p b ≠ initial P r b := by rw [lowered]; intro eq; linarith
  obtain ⟨c,_,_,proper,_,_,_⟩ := rep.armColors
  obtain ⟨_,nonroot⟩ := rep.inward_nonroot_below_integer P r c proper sq integer fractional
    ur join occ changed (by omega)
  exact nonroot a d b w mv changed (rootColor c proper)


private theorem mixed_critical_band_pos {v : Fin n} (frac : Critical P r (center v)) :
    0 < level P r v := by
  rcases frac with ⟨q,h⟩|⟨q,b,t,h⟩
  · obtain ⟨w,_,_,touch,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
    have high := (third_side_high P r h touch).1
    obtain ⟨z,_,low⟩ := lower_incident_center P r (h.corner_ne_root P r)
    have modQ := height_mod P r (corner q)
    simp [phase] at modQ
    unfold level
    omega
  · obtain ⟨_,j,_,heightQ,heightV⟩ := two_thirds_trace P r h
    have jpos : j ≠ 0 := by
      intro zero
      obtain ⟨z,_,low⟩ := lower_incident_center P r (h.corner_ne_root P r)
      omega
    unfold level
    omega

/-- An actual missed cut on separated squares is below the anchor,
at the anchor, or immediately below the integer saddle. -/
theorem mixed_forcing_or_anchor_or_integer_rim (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G} {v : Fin n}
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f g p F : Fin n → ℚ)
        (M : Perfect G) (s : Face G → Bool) (k : ℕ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r t u f g p ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r v = level P r x ∧
      F = anchorPotential P (Branch222.combine (initial P r) f
        (Branch222.combine (initial P r) g p)) x ∧
      Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ a, occupancyQ P F a = 1 + (if a = c then 1 else 0)) ∧
      (∃ a, s a = true) ∧ (∃ a, s a = false) ∧
      ConnectedSide (fun a => s a = true) ∧ ConnectedSide (fun a => s a = false) ∧
      MixedLevelCut F s (k : ℚ) ∧ (∀ b, charge P s b = 0) ∧
      (∀ b w, Strict s b w → Strict s b (M.mate w)) ∧
      (∀ b, shoreCount s b A = shoreCount s b B ∧
        shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
      0 < k ∧ ((k < level P r x ∧ height P r (corner t)/6 ≤ k+1) ∨ k = level P r x ∨
        (level P r x < k ∧ k+1 = height P r (corner t)/6)) := by
  classical
  rcases mixed_forcing_or_remaining_bands P r part ac bc cc qa qb qc ra sq integer fractional separate with
    done|⟨x,c,u,f,g,p,F,M,s,k,cm,cx,rep,ended,xl,vx,eq,bin,cost,full,occ,yes,no,
      ct,cf,cut,zero,internal,counts,kpos,upper,lower⟩
  · exact .inl done
  have ur : u ≠ r := by
    intro same
    have vp := mixed_critical_band_pos P r fractional
    rw [same,root_height] at xl
    omega
  have covered (a : Face G) : 1 ≤ occupancyQ P F a := by
    rw [occ]
    split_ifs <;> norm_num
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,inside,outside⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨inside,outside⟩
  refine .inr ⟨x,c,u,f,g,p,F,M,s,k,cm,cx,rep,ended,xl,vx,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,kpos,?_⟩
  rcases lt_trichotomy k (level P r x) with low|same|high
  · exact .inl ⟨low,lower.resolve_left (by omega)⟩
  · exact .inr (.inl same)
  have below := upper.resolve_left (by omega)
  by_cases adjacent : k+1 = height P r (corner t)/6
  · exact .inr (.inr ⟨high,adjacent⟩)
  exact False.elim (no_mixed_anchor_inner_band P r integer fractional rep ur xl ended eq full
    covered (by omega) high cut yes no (zero _) sq separate noThree)


end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_anchor_inner_band

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_anchor_or_integer_rim
