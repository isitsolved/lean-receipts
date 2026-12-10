import HeZhangSphere.Takeover330MixedResidual

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch411 Seam
open private negative_charge_has_black_exit from HeZhangSphere.Takeover330MixedFirstGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Above the integer saddle, a balanced source cut with two old high
vertices cannot have a six-edge high boundary strictly below the
unique fractional saddle. -/
theorem no_mixed_balanced_regular_source_six
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {s u : Face G} {w : Fin n} (saddle : 2 ≤ arity P r s)
    (fractional : Critical P r (center w))
    {m j : ℕ} {f : Fin n → ℚ} (ray : Repaired P r m u f)
    {D : Face G → Bool} (above : height P r (corner s)/6 ≤ j+1)
    (below : j+1 < level P r w) (cut : MissedLevel (G := G) f j D)
    (faces : ∀ g : Face G, D g = !D r ↔ ∃ v ∈ g.val, repairedHigh r f D (j+1) v = true)
    (zero : charge P D (!D r) = 0) (many : 2 ≤ shoreCount D (!D r) A)
    (six : boundaryLength (G := G) (highShore P r D (j+1)) = 6)
    {b y : Fin n} (byNe : b ≠ y) (bHigh : highShore P r D (j+1) b = true)
    (yHigh : highShore P r D (j+1) y = true) : False := by
  classical
  by_cases low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → D g = D r
  · exact no_regular_fractional_below P r part ac bc cc ra sq separate ray cut faces zero many low
  push_neg at low
  obtain ⟨a,lowA,diff⟩ := low
  have far : D a = !D r := by cases hr : D r <;> cases ha : D a <;> simp_all
  obtain ⟨_,_,_,_,_,ah,_,_,_⟩ := ray.exception_band P r cut lowA far
  let S := restoreRoot r D a
  obtain ⟨old,same⟩ := ray.rollback_exception P r cut ah.le far
  have sr : S r = D r := by simp [S,restoreRoot]
  have small : (lowWhites P r S (j+1)).card ≤ 1 := by
    have bound := (integer_ended_ray P r saddle).ordinary_ear_count_at_or_above P r sq D above
    apply (Finset.card_le_card ?_).trans bound
    intro v hv
    obtain ⟨white,flat,pure⟩ := (Finset.mem_filter.mp hv).2
    have vOff : v ∉ a.val := by
      intro va
      have clash := pure a va
      change S a = !S r at clash
      rw [sr,show S a = D r by simp [S,restoreRoot]] at clash
      cases co : D r <;> simp [co] at clash
    have pureD : Strict D (!D r) v := by
      intro g vg
      have gn : g ≠ a := fun e => vOff (e ▸ vg)
      have side := pure g vg
      rw [sr,show S g = D g by simp [S,restoreRoot,gn]] at side
      exact side
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pureD,flat.le,white⟩,?_⟩
    intro g vg
    apply lt_of_not_ge
    intro below
    have bad := (low_corner_root P r old below).symm.trans (pure g vg)
    change S r = !S r at bad
    cases co : S r <;> simp [co] at bad
  have negative : charge P S (!S r) = -1 := by
    rcases Branch222.restored_negative_or_balanced_six P r ray cut ah far zero sq (by omega)
      with neg|⟨balanced,_⟩
    · exact neg
    have bound := opposite_charge_bound P r old
    change charge P S (!S r) = 0 at balanced
    change _ ≤ -3*charge P S (!S r) + 3*(lowWhites P r S (j+1)).card at bound
    rw [same,six,balanced] at bound
    omega
  have gain : (doubleCut_removed P r D a true).card = (doubleCut_removed P r D a false).card + 1 := by
    have mass := doubleCut_restore_charge P r far
    change charge P S (!S r) = _ at mass
    rw [negative,zero] at mass
    omega
  let R := repairedHigh r f D (j+1)
  obtain ⟨v,va,vR⟩ := (faces a).mp far
  have fan := exceptional_high_is_outgoing_fan P r ray ah va vR
  have vBound : level P r v ≤ j+1 := by
    have rad := height_of_radius P r va
    simp [phase,fan.1] at rad
    unfold level
    omega
  have blackMem : v ∈ doubleCut_removed P r D a false := by
    simp [doubleCut_removed,va,fan.1,(of_decide_eq_true vR).2]
  have blackPos := Finset.card_pos.mpr ⟨v,blackMem⟩
  obtain ⟨x,hx,y',hy,xy⟩ := Finset.one_lt_card.mp
    (show 1 < (doubleCut_removed P r D a true).card by omega)
  have specs {z : Fin n} (m : z ∈ doubleCut_removed P r D a true) :
      z ∈ a.val ∧ P.part z = true ∧ Strict D (!D r) z := by
    simpa [doubleCut_removed] using m
  obtain ⟨xa,xw,xp⟩ := specs hx
  obtain ⟨ya,yw,yp⟩ := specs hy
  have off {z : Fin n} (za : z ∈ a.val) (zw : P.part z = true) : R z = false := by
    cases side : R z
    · rfl
    · have black := (exceptional_high_is_outgoing_fan P r ray ah za side).1
      simp [zw] at black
  have oldToRepaired {z : Fin n} (high : highShore P r D (j+1) z = true) : R z = true := by
    obtain ⟨zh,side⟩ := of_decide_eq_true high
    have hi : (j : ℚ)+1 < (level P r z : ℚ) := by exact_mod_cast zh
    have gt : ((j+1 : ℕ) : ℚ) < f z := by
      rcases ray.range P r z with e|e <;> unfold Branch411.initial at e <;> push_cast <;> linarith
    exact decide_eq_true ⟨gt,side⟩
  have degree {z : Fin n} (za : z ∈ a.val) (zw : P.part z = true) (zp : Strict D (!D r) z) :
      2 ≤ Disk.inwardDegree G R z := by
    have vz := Branch222.exceptional_white_touches_raised_black P r ray cut ah far za zw zp fan
    obtain ⟨e,ez,ea⟩ := Branch222.terminal_exterior_neighbor za
    have zk := Branch222.exceptional_white_level P r ray cut ah far za zw zp
    have ev : e ≠ v := fun h => ea (h.symm ▸ fan.2.1)
    rcases Branch222.exceptional_external_high_or_fractional P r old ah za zw zk zp ez ea with high|⟨q,fr⟩
    · exact Branch222.terminal_two_inward ez vz ev (oldToRepaired (same ▸ high)) vR
    · have eq := mixed_fractional_saddle_unique P r sq saddle fractional z (.inr ⟨q,e,a,fr⟩)
      rw [eq] at zk
      omega
  have bOld : j+1 < level P r b := (of_decide_eq_true bHigh).1
  have yOld : j+1 < level P r y := (of_decide_eq_true yHigh).1
  have vb : v ≠ b := by intro e; rw [e] at vBound; omega
  have vy : v ≠ y := by intro e; rw [e] at vBound; omega
  have inside : 3 ≤ (vertices R).card := by
    have sub : {v,b,y} ⊆ vertices R := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,vR⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldToRepaired bHigh⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldToRepaired yHigh⟩
    have count := Finset.card_le_card sub
    simpa [vb,vy,byNe] using count
  have whites := face_whites P r
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
  obtain ⟨zr,zw⟩ := List.mem_filter.mp hz
  have lowZ : f z < (j : ℚ)+1 := by rw [repaired_root_white_zero P r ray zr zw]; positivity
  have room : 4 < (vertices (fun t => !pureShore D (!D r) t)).card :=
    root_anchor_outside P r sq zr zw (ray.low_shore P r j D cut z lowZ)
  let T := vertices (fun v => !pureShore D (!D r) v)
  change 4 < T.card at room
  have xNot : x ∉ T := by simp [T,vertices,pureShore,xp]
  have yNot : y' ∉ T := by simp [T,vertices,pureShore,yp]
  have sub : insert x (insert y' T) ⊆ vertices (fun v => !R v) := by
    intro t ht
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl|rfl|mem
    · simp [vertices,off xa xw]
    · simp [vertices,off ya yw]
    · have np : ¬Strict D (!D r) t := by simpa [T,vertices,pureShore] using mem
      have nR : R t = false := by
        cases hi : R t
        · rfl
        · exact (np (of_decide_eq_true hi).2).elim
      simp [vertices,nR]
  have out := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem (by simp [xy,xNot]),Finset.card_insert_of_not_mem yNot] at out
  have sixR : boundaryLength (G := G) R = 6 := by
    have cut' : MixedLevelCut f D ((j+1 : ℕ) : ℚ) := by simpa [MissedLevel,MixedLevelCut,Nat.cast_add,Nat.cast_one] using cut
    exact (ray.perimeter P r D (j+1) cut').1.trans six
  have nonadj : x ∉ G.neighbors y' := by
    intro adj
    have co := P.cross _ _ adj
    simp [xw,yw] at co
  exact Disk.no_six_with_two_outer_vertices sixR xy nonadj (off xa xw) (off ya yw)
    (degree xa xw xp) (degree ya yw yp) inside (by omega) separate noThree

/-- The remaining regular gate below the anchor has a negative
source rollback. Its rolled far shore excludes the original mate of
the newly strict black tip. -/
theorem mixed_forcing_or_matched_negative_regular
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
          charge P D (!D r) = -1 ∧
          boundaryLength (G := G) (highShore P r D k) ∈ ({6,9} : Finset ℕ) ∧
          ¬Strict D (!D r) (M.mate b)) ∨
        (k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1) ∨
        (level P r x < k ∧ k+1 = height P r (corner s)/6 ∧
          ∃ v ∈ s.val, v ∈ Branch411.ordinaryEars P r d k ∧ Strict d (!d r) v)) := by
  classical
  rcases mixed_forcing_or_matched_residual P r part ac bc cc qa qb qc ra sq separate saddle frac with
    done|⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,cut,zero,internal,counts,pos,bands⟩
  · exact .inl done
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,pos,?_⟩
  rcases bands with ⟨below,above,a,t,b,y,mv,aRoot,bk,hit,source,bPure,faces,charges,width,six,mates⟩|rest
  · left
    let D : Face G → Bool := fun q => if q = a then !d r else d q
    have ar : a ≠ r := by
      intro eq
      have h := (mv.band P r).1
      rw [eq,root_height] at h
      omega
    have dr : D r = d r := by simp [D,Ne.symm ar]
    have far : ∃ g : Face G, d g = !d r := by
      cases co : d r
      · simpa [co] using yes
      · simpa [co] using no
    have covered (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
    have many := fractional_matched_shore_many P part ac bc cc M internal cut covered c counts _ far
    have manyD : 2 ≤ shoreCount D (!D r) A := by
      apply many.trans
      apply Finset.card_le_card
      intro g gm
      obtain ⟨ga,side⟩ := (Finset.mem_filter.mp gm).2
      have side' : D g = !D r := by
        by_cases ga : g = a <;> simp [D,dr,ga,side]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ga,side'⟩
    have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
        largeShore R ∧ largeShore (fun v => !R v) := by
      rintro ⟨R,len,left,right⟩
      exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
    obtain ⟨m,ray⟩ := rep.source
    have byNe : b ≠ y := unequal G (dartOf G mv.across)
    have yk := mv.flat.symm.trans bk
    have bHigh : highShore P r D k b = true := decide_eq_true ⟨by omega,bPure⟩
    have yHigh : highShore P r D k y = true := by
      let mark (v : Fin n) : ℕ := if f v = (k : ℚ) then 1 else 0
      have bd : BoundaryAt D mark 1 := fun e diff => by simp [mark,(source e diff).1,(source e diff).2]
      have off : mark y ≠ 1 := by
        have lt : (k : ℚ) < (level P r y : ℚ) := by exact_mod_cast (show k < level P r y by omega)
        have ne : f y ≠ (k : ℚ) := by
          rcases ray.range P r y with eq|eq <;> unfold Branch411.initial at eq <;> intro bad <;> linarith
        simp [mark,ne]
      obtain ⟨q,_,_,bq,yq,_⟩ := edge_faces mv.across
      exact decide_eq_true ⟨by omega,(bPure q bq) ▸ strict_off_level bd off yq⟩
    have negative : charge P D (!D r) = -1 := by
      rcases Finset.mem_insert.mp charges with negative|balanced
      · exact negative
      have balanced := Finset.mem_singleton.mp balanced
      obtain ⟨j,jk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have source' : MissedLevel (G := G) f j D := by
        simpa only [MissedLevel,MixedLevelCut,jk,Nat.cast_succ] using source
      exact (no_mixed_balanced_regular_source_six P r part ac bc cc ra sq separate noThree saddle frac
        ray (by omega) (by omega) source' (by rwa [←Nat.succ_eq_add_one,←jk]) balanced manyD
        (by rw [←Nat.succ_eq_add_one,←jk]; exact six balanced)
        byNe (by rwa [←Nat.succ_eq_add_one,←jk]) (by rwa [←Nat.succ_eq_add_one,←jk])).elim
    have exit : ¬Strict D (!D r) (M.mate b) := by
      intro pure
      have all := mates.mpr pure
      obtain ⟨v,vb,vp,off⟩ := negative_charge_has_black_exit P r M (by rw [negative]; decide)
      exact off (all v vp)
    exact ⟨below,above,a,t,b,y,mv,aRoot,bk,hit,source,bPure,faces,negative,width,exit⟩
  · exact .inr rest

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_balanced_regular_source_six
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_matched_negative_regular
