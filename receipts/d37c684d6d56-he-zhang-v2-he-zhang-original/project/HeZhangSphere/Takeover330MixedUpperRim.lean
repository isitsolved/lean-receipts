import HeZhangSphere.Takeover330MixedUpperRimLocal

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch222

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two high strict far vertices suffice for the lower perimeter
bound. The root face supplies distinct vertices in the other shore. -/
theorem high_shores_of_strict_pair
    (sq : r.val.length = 4) {d : Face G → Bool} {p : Fin n → ℕ} {k : ℕ}
    (inside : largeShore (highPart p d (!d r) k)) :
    largeShore (highPart p d (!d r) k) ∧
      largeShore (fun v => !highPart p d (!d r) k v) ∧
      3 ≤ boundaryLength (G := G) (highPart p d (!d r) k) := by
  classical
  let R := highPart p d (!d r) k
  have root (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    cases rv : R v
    · rfl
    · have clash := (of_decide_eq_true rv).2 r vr
      cases co : d r <;> simp [co] at clash
  obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨x,y,xy,vx,vy⟩ := two_neighbors (List.mem_toFinset.mp r.property) vr
  have outside : largeShore (fun v => !R v) :=
    ⟨x,y,by simp [root x (touch_ends vx).2],by simp [root y (touch_ends vy).2],xy⟩
  obtain ⟨w,w',wR,w'R,ww⟩ := inside
  exact ⟨⟨w,w',wR,w'R,ww⟩,outside,at_least_three_crossings (G := G) R ⟨w,wR⟩ ⟨v,root v vr⟩⟩

/-- Once the projected cut has high witnesses on every far face,
the fractional versus integer order enters only through the two actual
stops. The saddle arm rolls back and the remaining arm has the wrong color. -/
theorem no_mixed_inward_rim_omission_of_cover
    {s u : Face G} {w : Fin n} {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {d : Face G → Bool} {k j : ℕ} (positive : 0 < k) (above : j ≤ k)
    (wAbove : level P r w ≤ k) (ended : EndedRay P r j)
    (rim : k+1 = height P r (corner s)/6)
    (Hcut : MixedLevelCut (Branch222.combine (initial P r) h z) d (k : ℚ))
    (faceWitness :
      (∀ g : Face G, d g = !d r →
        ∃ v ∈ g.val, (k : ℚ) < Branch222.combine (initial P r) h z v ∧ Strict d (!d r) v) ∨
      ∃ a b : Fin n, a ≠ b ∧
        ((k : ℚ) < Branch222.combine (initial P r) h z a ∧ Strict d (!d r) a) ∧
        ((k : ℚ) < Branch222.combine (initial P r) h z b ∧ Strict d (!d r) b))
    (yes : ∃ a, d a = true) (no : ∃ a, d a = false)
    (zero : charge P d (!d r) = 0)
    {v : Fin n} (ear : v ∈ Branch411.ordinaryEars P r d k)
    (moves :
      (∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
        ∀ v, level P r v = k+1 →
          h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) ∨
      (∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧ level P r b = k+1 ∧
        ∀ v, level P r v = k+1 →
          z v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))) : False := by
  classical
  let H := Branch222.combine (initial P r) h z
  obtain ⟨c,A,B,proper,different,usedH,usedZ⟩ := rep.armColors
  have root := saddle_root_color P r c proper saddle
  have exclude {p : Fin n → ℚ} (bands : InwardBands P r p) {l : ZMod 3}
      (uses : ∀ v, p v ≠ initial P r v → UsedColor P r c l v) (col : l ≠ c r)
      (fixed : ∀ v, level P r v = 0 → p v = 0)
      (le : ∀ v, H v ≤ p v)
      (cutP : MixedLevelCut p d (k : ℚ)) : False := by
    have bin := bands.binary P r
    obtain ⟨pNat,cast,div,width,flatWidth,_,_⟩ := bands.width_of_charge P r bin fixed cutP
    let R := highPart pNat d (!d r) k
    have ears := ended.ordinary_ear_count_at_or_above P r sq d above
    have large :
        largeShore R ∧ largeShore (fun v => !R v) ∧ 3 ≤ boundaryLength (G := G) R := by
      rcases faceWitness with witness|⟨a,b,ne,ha,hb⟩
      · have covers (g : Face G) : d g = !d r ↔ ∃ v ∈ g.val, R v = true := by
          constructor
          · intro far
            obtain ⟨v,mem,high,pure⟩ := witness g far
            have pq : (k : ℚ) < p v := high.trans_le (le v)
            have hi : k < pNat v := by rw [←cast] at pq; exact_mod_cast pq
            exact ⟨v,mem,decide_eq_true ⟨hi,pure⟩⟩
          · rintro ⟨v,mem,hi⟩
            exact (of_decide_eq_true hi).2 g mem
        exact Branch222.high_shores P r sq yes no zero covers
      · have inR {v : Fin n} (h : (k : ℚ) < H v ∧ Strict d (!d r) v) : R v = true := by
          have lt := h.1.trans_le (le v)
          rw [←cast] at lt
          exact decide_eq_true ⟨by exact_mod_cast lt,h.2⟩
        exact high_shores_of_strict_pair r sq ⟨a,b,inR ha,inR hb,ne⟩
    obtain ⟨inside,outside,minimum⟩ := large
    have notThree : boundaryLength (G := G) R ≠ 3 := fun three => noThree ⟨R,three,inside,outside⟩
    have six : boundaryLength (G := G) R = 6 := by
      rw [zero] at width
      obtain ⟨m,hm⟩ := div
      change boundaryLength (G := G) R = 3*m at hm
      change (boundaryLength (G := G) R : ℤ) ≤ -3*0+3*(((Branch411.ordinaryEars P r d k).card : ℤ)+1) at width
      change 3 ≤ boundaryLength (G := G) R at minimum
      omega
    rcases bands (k+1) with same|⟨a,t,b,y,mv,bk,yk,values⟩
    · have bound := flatWidth same
      rw [zero,six] at bound
      change (6 : ℤ) ≤ -3*0+3*((Branch411.ordinaryEars P r d k).card : ℤ) at bound
      omega
    have byNe : b ≠ y := unequal G (dartOf G mv.across)
    have changeB : p b ≠ initial P r b := by rw [values b bk]; simp [byNe]
    have color : c a = l := Branch222.color_exclusive P r c proper
      ⟨a,t,b,y,mv,rfl,.inl rfl⟩ (uses b changeB)
    exact no_six_inward_of_separation P r bands bin cast cutP zero six sq (by omega) ended
      above mv bk values c proper (color ▸ col) separate noThree
  rcases moves with
    ⟨t,b,y,mv,bk,values⟩|⟨t,b,y,mv,bk,values⟩
  · have byNe : b ≠ y := unequal G (dartOf G mv.across)
    have changeB : h b ≠ initial P r b := by rw [values b bk]; simp [byNe]
    have color : c s = A := Branch222.color_exclusive P r c proper
      ⟨s,t,b,y,mv,rfl,.inl rfl⟩ (usedH b changeB)
    have cutZ := upper_rim_rollback_saddle_move P r rep.aBands rep.bBands rep.inwardDisjoint
      mv sq saddle frac rim bk values ear wAbove Hcut
    apply exclude rep.bBands usedZ (fun e => different (color.symm.trans (root.trans e.symm))) _ _ cutZ
    · intro v zero
      rw [rep.bLow v (by omega),initial,zero]; norm_num
    · intro v
      rcases rep.aBands.range P r v with a|a
      · simp [H,Branch222.combine,a]
      · dsimp [H,Branch222.combine]; linarith
  · have byNe : b ≠ y := unequal G (dartOf G mv.across)
    have changeB : z b ≠ initial P r b := by rw [values b bk]; simp [byNe]
    have color : c s = B := Branch222.color_exclusive P r c proper
      ⟨s,t,b,y,mv,rfl,.inl rfl⟩ (usedZ b changeB)
    have swap : MixedLevelCut (Branch222.combine (initial P r) z h) d (k : ℚ) := by
      have eq : Branch222.combine (initial P r) z h = H := by
        funext v
        simp only [H,Branch222.combine]
        ring
      rw [eq]
      exact Hcut
    have cutH := upper_rim_rollback_saddle_move P r rep.bBands rep.aBands
      (fun v => (rep.inwardDisjoint v).symm) mv sq saddle frac rim bk values ear wAbove swap
    apply exclude rep.aBands usedH (fun e => different (e.trans (root.symm.trans color))) _ _ cutH
    · intro v zero
      rw [rep.aLow v (by omega),initial,zero]; norm_num
    · intro v
      rcases rep.bBands.range P r v with a|a <;> simp [H,Branch222.combine,a]

/-- An omitted band above the anchor cannot be immediately before
the integer saddle. Its strict terminal ear seals the saddle's
outgoing pair, leaving an omission for the other-colored inward arm. -/
theorem no_mixed_upper_rim_omission
    {s u : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (anchor : level P r x = height P r (corner u)/6)
    (wBand : level P r w = level P r x) (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q) (unit : occupancyQ P F s = 1)
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {d : Face G → Bool} {k : ℕ} (above : level P r x < k)
    (rim : k+1 = height P r (corner s)/6)
    (cut : MixedLevelCut F d (k : ℚ))
    (yes : ∃ a, d a = true) (no : ∃ a, d a = false)
    (zero : charge P d (!d r) = 0) : False := by
  classical
  let H := Branch222.combine (initial P r) h z
  have Hcut : MixedLevelCut H d (k : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ cut)).2.1
      (by rw [←anchor]; exact_mod_cast above)
  have low := (mixed_inward_low_shore P r rep.aBands rep.bBands rep.inwardDisjoint rfl Hcut).1
  have HLe (v : Fin n) : H v ≤ (level P r v : ℚ) := by
    rcases rep.aBands.range P r v with a|a <;> rcases rep.bBands.range P r v with b|b <;>
      simp only [H,Branch222.combine,a,b,initial] <;> linarith
  have faceWitness (g : Face G) (far : d g = !d r) :
      ∃ v ∈ g.val, (k : ℚ) < H v ∧ Strict d (!d r) v := by
    obtain ⟨v,mem,pure,off⟩ := occupied_strict P cut g (occ g)
    have vLow : (k : ℚ) ≤ H v := by
      apply le_of_not_gt
      intro lt
      have clash := (low v lt g mem).symm.trans far
      cases co : d r <;> simp [co] at clash
    have vk : k ≤ level P r v := by exact_mod_cast vLow.trans (HLe v)
    have vx : v ≠ x := fun eq => by rw [eq] at vk; omega
    obtain ⟨_,ray⟩ := rep.source
    have fv := (ray.invariants P r).2.1 v (by omega)
    have same : F v = H v := by
      simp [join,H,anchorPotential,Branch222.combine,vx,fv,Branch411.initial,initial]
    exact ⟨v,mem,lt_of_le_of_ne vLow (fun e => off (same.trans e.symm)),far ▸ pure⟩
  obtain ⟨v,vs,ear,pure⟩ := mixed_integer_rim_forces_far_saddle P r sq saddle frac rep
    anchor wBand join full occ yes no cut zero above rim separate noThree
  exact no_mixed_inward_rim_omission_of_cover P r rep saddle frac sq separate noThree (by omega)
    above.le (by omega) ended rim Hcut (.inl faceWitness) yes no zero ear
    (rep.upper_rim_has_saddle_move P r anchor join saddle unit above rim)

/-- With both integer arrival bands excluded, a mixed matched
omission stays at the anchor or has a negative regular rollback
strictly below it. -/
theorem mixed_forcing_or_anchor_or_negative_regular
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
      F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
        (Branch222.combine (Branch600.initial P r) h z)) x ∧
      Branch600.Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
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
          charge P D (!D r) = -1 ∧
          boundaryLength (G := G) (highShore P r D k) ∈ ({6,9} : Finset ℕ) ∧
          ¬Strict D (!D r) (M.mate b)) ∨
        (k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1)) := by
  classical
  rcases mixed_forcing_or_matched_negative_regular P r part ac bc cc qa qb qc ra sq separate saddle frac with
    done|⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,cut,zero,internal,counts,pos,bands⟩
  · exact .inl done
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,pos,?_⟩
  rcases bands with below|anchor|⟨above,rim,_⟩
  · exact .inl below
  · exact .inr anchor
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,left,right⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
  have covered (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have rootColor := saddle_root_color P r (classColor A B) (classColor_proper part ac bc cc) saddle
  have sA : s.val ∈ A := main_class_A_iff.mp (rootColor.trans (main_class_A_iff.mpr ra))
  have sOff : s ≠ c := by
    intro eq
    have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
    exact nd.2.2 _ (List.mem_append_left _ sA) _ cm (congrArg Subtype.val eq)
  have unit := occ s
  rw [if_neg sOff,add_zero] at unit
  exact (no_mixed_upper_rim_omission P r rep saddle frac xl wb ended eq full covered unit
    sq separate noThree above rim cut yes no (zero _)).elim

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_upper_rim_omission
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_anchor_or_negative_regular
