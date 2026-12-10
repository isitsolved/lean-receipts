import HeZhangSphere.Takeover330MixedPredecessor
import HeZhangSphere.Split330MixedAnchorGapClose
import HeZhangSphere.Split330MixedAnchorRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The mixed residual bands on separated squares, all for the same
constructed potential, actual omission bond and perfect matching.
Below the anchor only a regular gate remains, with its source rollback. -/
theorem mixed_forcing_or_matched_residual
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (separate : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
        (M : Perfect G) (d : Face G → Bool) (k : ℕ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u f h z ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r w = level P r x ∧ u ≠ r ∧ x ∈ u.val ∧
      ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
      F = anchorPotential P (Branch222.combine (initial P r) f
        (Branch222.combine (initial P r) h z)) x ∧
      Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
      (∃ a, d a = true) ∧ (∃ a, d a = false) ∧
      ConnectedSide (fun a => d a = true) ∧ ConnectedSide (fun a => d a = false) ∧
      MixedLevelCut F d k ∧ (∀ b, charge P d b = 0) ∧
      (∀ b v, Strict d b v → Strict d b (M.mate v)) ∧
      (∀ b, shoreCount d b A = shoreCount d b B ∧
        shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0)) ∧
      0 < k ∧
      ((k < level P r x ∧ height P r (corner s)/6 ≤ k ∧
        ∃ (a t : Face G) (b y : Fin n), Inward P r a t b y ∧ d a = d r ∧
          level P r b = k+1 ∧
          (∃ e : Edge G, atVertex b e ∧ atVertex (M.mate b) e ∧ selected P r e ∧ BondEdge d e) ∧
          let D : Face G → Bool := fun q => if q = a then !d r else d q
          MixedLevelCut f D (k : ℚ) ∧ Strict D (!D r) b ∧
          (∀ q : Face G, D q = !D r ↔ ∃ v ∈ q.val, Branch411.repairedHigh r f D k v = true) ∧
          charge P D (!D r) ∈ ({-1,0} : Finset ℤ) ∧
          boundaryLength (G := G) (highShore P r D k) ∈ ({6,9} : Finset ℕ) ∧
          (charge P D (!D r) = 0 → boundaryLength (G := G) (highShore P r D k) = 6) ∧
          ((∀ v, Strict D (!D r) v → Strict D (!D r) (M.mate v)) ↔ Strict D (!D r) (M.mate b))) ∨
        (k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1) ∨
        (level P r x < k ∧ k+1 = height P r (corner s)/6 ∧
          ∃ v ∈ s.val, v ∈ Branch411.ordinaryEars P r d k ∧ Strict d (!d r) v)) := by
  classical
  rcases mixed_forcing_or_matched_outside_predecessor P r part ac bc cc qa qb qc ra sq
    separate saddle frac with
    done|⟨x,c,u,f,h,z,F,M,d,i,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,bound,zero,internal,counts,predecessor⟩
  · exact .inl done
  obtain ⟨a,da⟩ := yes
  obtain ⟨b,db⟩ := no
  obtain ⟨e,cross⟩ : ∃ e : Edge G, d (left G e) ≠ d (right G e) := by
    by_contra! same
    have side := dual_connected G d same a b
    simp [da,db] at side
  have rootCorner : s ≠ r := by rintro rfl; simp [arity,lows,below,root_height] at saddle
  have sPos : 0 < height P r (corner s)/6 := by
    obtain ⟨v,_,low⟩ := lower_incident_center P r rootCorner
    have mod := height_mod P r (corner s)
    simp [phase] at mod
    omega
  have nonnegative : 0 ≤ i := by
    by_contra! neg
    have ir : (i : ℚ) < 0 := by exact_mod_cast neg
    have below : (i : ℚ) < (height P r (corner u)/6 : ℕ) :=
      ir.trans_le (Nat.cast_nonneg _)
    have bd := ((rep.boundary_reductions (eq ▸ full) (eq ▸ bound)).1 below e cross).1
    let y := src G e
    obtain ⟨_,ray⟩ := rep.source
    have minF : (level P r y : ℚ) ≤ f y := by
      rcases ray.range P r y with h|h <;> unfold Branch411.initial at h <;> linarith
    have nonnegA : 0 ≤ h y := by
      by_cases low : level P r y = 0
      · rw [rep.aLow y (by rwa [low]),initial,low]; norm_num
      have lower : (1 : ℚ) ≤ (level P r y : ℚ) := by exact_mod_cast (show 1 ≤ level P r y by omega)
      rcases rep.aBands.range P r y with h|h <;> unfold initial at h <;> linarith
    change Branch222.combine (initial P r) f h y = (i : ℚ) at bd
    unfold Branch222.combine initial at bd
    linarith
  let k := i.toNat
  have ki : (k : ℤ) = i := Int.toNat_of_nonneg nonnegative
  have cut : MixedLevelCut F d (k : ℚ) := by rw [←Int.cast_natCast,ki]; exact bound
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro empty
    rw [empty,Nat.cast_zero] at cut
    exact rep.no_zero_of_separation eq full sq separate rootCorner ur ⟨a,da⟩ ⟨b,db⟩ cut
  have covered (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,left,right⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    ⟨a,da⟩,⟨b,db⟩,ct,cf,cut,zero,internal,counts,pos,?_⟩
  rcases lt_trichotomy k (level P r x) with below|same|above
  · left
    have far : ∃ g : Face G, d g = !d r := by
      cases co : d r
      · exact ⟨a,by simpa [co] using da⟩
      · exact ⟨b,by simpa [co] using db⟩
    have many := fractional_matched_shore_many P part ac bc cc M internal cut covered c
      counts (!d r) far
    obtain ⟨j,jk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have jCut : Branch411.MissedLevel (G := G) F j d := by
      simpa only [MixedLevelCut,jk,Nat.cast_succ] using cut
    have low : height P r (corner s)/6 ≤ k+1 := by
      apply le_of_not_gt
      intro less
      exact no_mixed_far_lower P r part ac bc cc qa qb qc ra sq separate saddle frac rep xl wb eq full
        covered (by omega) (by omega) jCut ⟨a,da⟩ ⟨b,db⟩ (zero _) many (counts (!d r)).1
    have band : height P r (corner s)/6 ≤ k := by
      have out := predecessor k ki.symm pos below
      omega
    refine ⟨below,band,?_⟩
    rcases mixed_remaining_below_anchor P r part ac bc cc qa qb qc ra sq separate saddle frac
      rep xl wb eq full covered pos below low cut ⟨a,da⟩ ⟨b,db⟩ (zero _) internal counts with
      ⟨a',t,v,y,mv,vk,moved,strict,i',j',ij,mate,legs⟩|⟨before,_⟩
    · obtain ⟨_,_,_,_,edge,ve,me,sel,cr⟩ := legs (M.mate v) mate
      have changed : h v ≠ initial P r v := by rw [moved]; intro eq; linarith
      obtain ⟨a,t,w,step,ar,rollback,pure,faces,charge,_,_,width,six,matched⟩ :=
        mixed_next_black_gate_regular_remainder P r rep saddle frac sq noThree xl eq full covered
          pos band below cut (zero _) M (internal _) mv.start.black vk changed ⟨edge,ve,cr⟩
      exact ⟨a,t,v,w,step,ar,vk,⟨edge,ve,me,sel,cr⟩,rollback,pure,faces,charge,width,six,matched⟩
    · omega
  · right; left
    refine ⟨same,?_⟩
    apply Nat.le_of_not_gt
    intro hi
    have gap : level P r x+2 ≤ height P r (corner s)/6 := by omega
    have hex : c.val.length = 6 := by
      have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
      have notFour : c.val.length ≠ 4 := by
        intro h
        have positive : 0 < squares C := List.countP_pos_iff.mpr ⟨c.val,cm,by simp [h]⟩
        omega
      omega
    exact no_mixed_anchor_gap P r part ac bc cc ra sq noThree separate rep xu geometry saddle frac
      xl gap ended (by omega) eq cm xc hex bin full occ (same ▸ cut)
      ⟨a,da⟩ ⟨b,db⟩ M internal (zero _)
  · right; right
    have low : k < height P r (corner s)/6 := by
      apply lt_of_not_ge
      intro ge
      exact mixed_bond_not_above_both P r sq saddle frac rep xl wb eq full covered
        ⟨a,da⟩ ⟨b,db⟩ cut (zero _) above ge separate noThree
    have near : height P r (corner s)/6 ≤ k+1 := by
      apply le_of_not_gt
      intro high
      exact no_mixed_anchor_inner_band P r saddle frac rep ur xl ended eq full
        (fun g => by rw [occ]; split_ifs <;> norm_num) high above cut
        ⟨a,da⟩ ⟨b,db⟩ (zero _) sq separate noThree
    have rim : k+1 = height P r (corner s)/6 := by omega
    exact ⟨above,rim,mixed_integer_rim_forces_far_saddle P r sq saddle frac rep xl wb
      eq full covered ⟨a,da⟩ ⟨b,db⟩ cut (zero _) above rim separate noThree⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_matched_residual
