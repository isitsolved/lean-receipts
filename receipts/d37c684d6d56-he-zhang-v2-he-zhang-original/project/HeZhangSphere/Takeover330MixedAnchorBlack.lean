import HeZhangSphere.Takeover330MixedAnchorCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private anchor_gap_high_large from HeZhangSphere.Split330MixedAnchorGap
open private repaired_color from HeZhangSphere.Branch330MixedRecorded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two surviving inward arms cannot give a balanced rollback
at a far black anchor. This applies on the same restored projection
and does not require a gap above the anchor. -/
theorem no_balanced_close_anchor_rollback
    {s u : Face G} {w x : Fin n} {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (wBand : level P r w = level P r x) (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (unit : occupancyQ P F s = 1)
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {S : Face G → Bool} (pos : 0 < level P r x)
    (near : height P r (corner s)/6 ≤ level P r x+1)
    (cut : MixedLevelCut (Branch222.combine (initial P r) h z) S (level P r x : ℚ))
    (high : ∃ v w : Fin n, v ≠ w ∧
      ((level P r x : ℚ) < Branch222.combine (initial P r) h z v ∧ Strict S (!S r) v) ∧
      ((level P r x : ℚ) < Branch222.combine (initial P r) h z w ∧ Strict S (!S r) w))
    (zero : charge P S (!S r) = 0) : False := by
  classical
  obtain ⟨v,p,vp,hiV,hiP⟩ := high
  obtain ⟨L⟩ := link_exists (G := G) v
  have yes : ∃ g, S g = true := by
    cases co : S r
    · exact ⟨L.face 0,by simpa [co] using hiV.2 _ (L.incident 0)⟩
    · exact ⟨r,co⟩
  have no : ∃ g, S g = false := by
    cases co : S r
    · exact ⟨r,co⟩
    · exact ⟨L.face 0,by simpa [co] using hiV.2 _ (L.incident 0)⟩
  by_cases empty : Branch411.ordinaryEars P r S (level P r x) = ∅
  · exact no_mixed_inward_omission_without_ears P r rep saddle sq separate noThree pos cut
      (.inr ⟨v,p,vp,hiV,hiP⟩) yes no zero empty
  have rim : level P r x+1 = height P r (corner s)/6 := by
    apply le_antisymm _ near
    apply le_of_not_gt
    intro lt
    exact empty (mixed_ordinary_ears_empty P r sq saddle frac S (by omega) (by omega))
  obtain ⟨e,mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨c,proper⟩ := face_three_color G
  obtain ⟨m,ray⟩ := rep.source
  have uRoot := repaired_color P r c proper ray
  have sRoot := saddle_root_color P r c proper saddle
  have xs : x ∉ s.val := by
    intro mem
    have same := around_distinct G c proper mem xu (sRoot.trans uRoot.symm)
    rw [same] at rim
    omega
  exact no_mixed_inward_rim_omission_of_cover P r rep saddle frac sq separate noThree pos le_rfl
    (by omega) ended rim cut (.inr ⟨v,p,vp,hiV,hiP⟩) yes no zero mem
    (rep.rim_has_saddle_move_of_anchor_off P r anchor join saddle unit le_rfl xs rim)

/-- The actual black anchor and its restored inward cut on the
original omission. -/
def BlackAnchorRollback (u : Face G) (x : Fin n) (h z F : Fin n → ℚ)
    (d : Face G → Bool) (M : Perfect G) : Prop :=
    ∃ w t, TwoThirds P r u x w t ∧ Strict d (!d r) x ∧ M.mate x ∈ u.val ∧
      Branch411.doubleCut_removed P r d u false = {x} ∧
      (Branch411.doubleCut_removed P r d u true).card = 2 ∧
      let H := Branch222.combine (initial P r) h z
      let S := Branch411.restoreRoot r d u
      let k := level P r x
      MixedLevelCut H S (k : ℚ) ∧ charge P S (!S r) = -1 ∧
      (∀ g : Face G, S g = !S r → x ∉ g.val → ∃ v ∈ g.val, (k : ℚ) < H v ∧ Strict S (!S r) v) ∧
      (∀ v, ((k : ℚ) < H v ∧ Strict S (!S r) v) ↔
        (((k : ℚ) < F v ∧ Strict d (!d r) v) ∧ v ≠ x))

/-- At the close anchor any remaining actual omission has a black
anchor. The same matching crosses out of the negative strict shore
created by restoring its low face. -/
theorem mixed_close_anchor_black_negative
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {s u c : Face G} {v x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) (saddle : 2 ≤ arity P r s)
    (frac : Critical P r (center v))
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (geometry : (P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ w t, TwoThirds P r u x w t)
    (wBand : level P r v = level P r x) (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = c then 1 else 0))
    (cm : c.val ∈ C) (xc : x ∈ c.val)
    {d : Face G → Bool} (pos : 0 < level P r x)
    (near : height P r (corner s)/6 ≤ level P r x+1)
    (cut : MixedLevelCut F d (level P r x : ℚ))
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0)
    (M : Perfect G) (internal : ∀ b v, Strict d b v → Strict d b (M.mate v)) :
    BlackAnchorRollback P r u x h z F d M := by
  classical
  let k := level P r x
  let H := Branch222.combine (initial P r) h z
  let S := Branch411.restoreRoot r d u
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,left,right⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
  have cNotA : c.val ∉ A := fun ha =>
    (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2
      _ (List.mem_append_left _ ha) _ cm rfl
  let color := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨m,ray⟩ := rep.source
  have sA : s.val ∈ A := main_class_A_iff.mp
    ((saddle_root_color P r color proper saddle).trans (main_class_A_iff.mpr ra))
  have uA : u.val ∈ A := main_class_A_iff.mp
    ((repaired_color P r color proper ray).trans (main_class_A_iff.mpr ra))
  have sUnit : occupancyQ P F s = 1 := by
    have sc : s ≠ c := fun same => cNotA (same ▸ sA)
    rw [occ,if_neg sc,add_zero]
  have uUnit : occupancyQ P F u = 1 := by
    have uc : u ≠ c := fun same => cNotA (same ▸ uA)
    rw [occ,if_neg uc,add_zero]
  have covered (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have far := mixed_close_anchor_forces_far P r rep saddle frac anchor xu wBand ended join full
    covered sUnit sq separate noThree pos near cut yes no zero
  obtain ⟨low,w',wu,ww,wk,wRoot⟩ := rep.anchor_low_source_profile P r anchor pos join cut
  rcases geometry with ⟨white,pair⟩|⟨w,t,black⟩
  · obtain ⟨a,b,ab,xa,xb,ah,bh⟩ := pair white
    have forceU (g : Face G) (xg : x ∈ g.val) (gh : height P r (corner g) ≤ 6*k) : g = u := by
      apply Classical.byContradiction
      intro gu
      have clash := (low g gh gu).symm.trans (far g xg)
      cases co : d r <;> simp [co] at clash
    exact (ab ((forceU a xa ah).trans (forceU b xb bh).symm)).elim
  have cap := fan_low_whites P r black.fan
  have regular : arity P r u ≤ 1 := by unfold arity; omega
  have ur : u ≠ r := by intro e; rw [e,root_height] at anchor; omega
  have fixed := rep.integer_arm_fixes_terminal P r saddle sq ur regular cap anchor xu join
    sUnit uUnit color proper
  have uHeight : height P r (corner u) = 6*k := by
    have rem := height_mod P r (corner u)
    simp [phase] at rem
    omega
  obtain ⟨mateOn,blacks,charges⟩ := black_anchor_rollback_charge P r black uHeight low
    ⟨w',wu,ww,wRoot⟩ far M (internal _) zero
  obtain ⟨proj,_,coverage,shape⟩ :=
    rep.anchor_far_projected_rollback P r anchor pos xu join fixed covered cut far
  have sr : S r = d r := by simp [S,Branch411.restoreRoot]
  have many := (regular_matched_shore_sizes P part ac bc cc M internal cut yes no c cm
    (by
      have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
      have noFour : c.val.length ≠ 4 := by
        intro eq
        have positive : 0 < squares C := List.countP_pos_iff.mpr ⟨c.val,cm,by simp [eq]⟩
        omega
      omega) occ).2
  have farC := far c xc
  rw [farC] at many
  let R (v : Fin n) := decide ((k : ℚ) < H v ∧ Strict S (!S r) v)
  have large : largeShore R := by
    apply anchor_gap_high_large part ac many
    intro g gf xg
    have gu : g ≠ u := fun e => xg (e.symm ▸ xu)
    have sg : S g = !S r := by simp [S,Branch411.restoreRoot,gu,gf]
    obtain ⟨v,vg,hv,pure⟩ := coverage g sg xg
    exact ⟨v,vg,decide_eq_true ⟨hv,pure⟩⟩
  obtain ⟨i,j,hi,hj,ij⟩ := large
  rcases charges with ⟨_,balanced⟩|⟨two,neg⟩
  · exact (no_balanced_close_anchor_rollback P r rep saddle frac anchor xu wBand ended join
      sUnit sq separate noThree pos near proj
      ⟨i,j,ij,of_decide_eq_true hi,of_decide_eq_true hj⟩ balanced).elim
  · exact ⟨w,t,black,far,mateOn,blacks,two,proj,neg,coverage,shape⟩

/-- For separated squares the only remaining mixed omissions
give negative rollbacks, either at the black anchor or the regular
nine-edge source boundary below it. -/
theorem mixed_forcing_or_two_negative_rollbacks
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
          boundaryLength (G := G) (highShore P r D k) = 9 ∧
          ¬Strict D (!D r) (M.mate b) ∧
          ∃ q : Face G, height P r (corner q) = 6*k ∧ D q = !D r) ∨
        (k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1 ∧
          BlackAnchorRollback P r u x h z F d M)) := by
  rcases mixed_forcing_or_anchor_or_negative_nine P r part ac bc cc qa qb qc ra sq separate saddle frac with
    done|⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,cut,zero,internal,counts,pos,bands⟩
  · exact .inl done
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,pos,?_⟩
  rcases bands with below|⟨same,near⟩
  · exact .inl below
  · exact .inr ⟨same,near,mixed_close_anchor_black_negative P r part ac bc cc qa qb qc ra sq separate
      rep saddle frac xl xu geometry wb ended eq full occ cm xc (same ▸ pos) near
      (same ▸ cut) yes no (zero _) M internal⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_balanced_close_anchor_rollback
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_close_anchor_black_negative
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_two_negative_rollbacks
