import HeZhangSphere.Split330MixedAnchorGeometry

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t u : Face G}

private theorem anchor_gap_high_large {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) {s : Face G → Bool}
    {x : Fin n} {R : Fin n → Bool} (many : 3 ≤ shoreCount s (!s r) A)
    (coverage : ∀ a, s a = !s r → x ∉ a.val → ∃ v ∈ a.val, R v = true) :
    largeShore R := by
  classical
  by_cases large : largeShore R
  · exact large
  have solo : ∃ y : Fin n, ∀ v, R v = true → v = y := by
    by_cases found : ∃ y, R y = true
    · obtain ⟨y,hy⟩ := found
      exact ⟨y,fun v hv => Classical.byContradiction (fun ne => large ⟨v,y,hv,hy,ne⟩)⟩
    · exact ⟨x,fun v hv => False.elim (found ⟨v,hv⟩)⟩
  obtain ⟨y,hy⟩ := solo
  obtain ⟨l,lA,xl⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange x))
  obtain ⟨q,qA,yq⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange y))
  let a : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lA]))⟩
  let d : Face G := ⟨q,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [qA]))⟩
  have sub : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r) ⊆ {a,d} := by
    intro g mem
    obtain ⟨ag,sg⟩ := (Finset.mem_filter.mp mem).2
    by_cases xg : x ∈ g.val
    · exact Finset.mem_insert.mpr (.inl
        (Subtype.ext (common_vertex_unique (cover_separates ac) ag lA xg xl)))
    · obtain ⟨z,zg,hz⟩ := coverage g sg xg
      have yg := hy z hz ▸ zg
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (Subtype.ext (common_vertex_unique (cover_separates ac) ag qA yg yq)))
  have bound := (Finset.card_le_card sub).trans (by
    by_cases eq : a = d <;> simp [eq] : ({a,d} : Finset _).card ≤ 2)
  change shoreCount s (!s r) A ≤ 2 at bound
  omega

/-- A matched black anchor with a two-band gap can only leave the
negative six-edge inward shore. -/
theorem MixedRepairs.anchor_gap_black_six {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {x z v : Fin n} {b' : Face G} {f g h H : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g h) (geometry : TwoThirds P r u x z b')
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (anchor : level P r x = height P r (corner u)/6) (ended : EndedRay P r (level P r x))
    (gap : level P r x+2 ≤ height P r (corner t)/6) (pos : 0 < level P r x)
    (join : H = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (unit : ∀ e, atVertex x e → load P H e = 1)
    (covered : ∀ a, 1 ≤ occupancyQ P H a)
    {s : Face G → Bool} (cut : MixedLevelCut H s (level P r x : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0) (many : 3 ≤ shoreCount s (!s r) A) :
    ∃ q : Fin n → ℕ, (∀ v, (q v : ℚ) = h v) ∧
      let k := level P r x
      let S := Branch411.restoreRoot r s u
      MixedLevelCut h S (k : ℚ) ∧
      charge P S (!S r) = -1 ∧ boundaryLength (G := G) (highPart q S (!S r) k) = 6 ∧
      (∀ y ∈ G.neighbors x, y ∈ u.val → Strict s (!s r) y) ∧
      (∀ a : Face G, height P r (corner a) ≤ 6*k → a ≠ u → s a = s r) ∧
      (∀ a, s a = !s r → x ∉ a.val → ∃ v ∈ a.val, highPart q S (!S r) k v = true) ∧
      ∀ v, highPart q S (!S r) k v = true ↔ ((k : ℚ) < H v ∧ Strict s (!s r) v) ∧ v ≠ x := by
  classical
  let k := level P r x
  let S := Branch411.restoreRoot r s u
  have positive (a : Face G) : 0 < occupancyQ P H a := by linarith [covered a]
  obtain ⟨q,val,cutS,low,_,coverage,shape⟩ := rep.anchor_restore_low_face geometry.fan.2.1 anchor gap
    pos join unit positive cut far
  let R := highPart q S (!S r) k
  have hl := anchor_gap_high_large part ac many coverage
  have out (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have fixed := (of_decide_eq_true h).2 r vr
    cases co : S r <;> simp [co] at fixed
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨b,d,bd,ab,ad⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have ol : largeShore (fun v => !R v) := ⟨b,d,by simp [out b (touch_ends ab).2],
    by simp [out d (touch_ends ad).2],bd⟩
  have min : 3 ≤ boundaryLength (G := G) R := by
    obtain ⟨v₀,_,vYes,_,_⟩ := hl
    exact at_least_three_crossings (G := G) R ⟨v₀,vYes⟩ ⟨a,out a ar⟩
  have neThree : boundaryLength (G := G) R ≠ 3 := fun eq => noThree ⟨R,eq,hl,ol⟩
  have hLow (v : Fin n) (hv : level P r v ≤ k) : h v = initial P r v := rep.bLow v (by omega)
  have fixedZero (v : Fin n) (lv : level P r v = 0) : h v = 0 := by
    rw [hLow v (by omega),initial,lv]
    rfl
  have bin := rep.bBands.binary P r
  obtain ⟨q',val',div,width,flatWidth,_,_⟩ := rep.bBands.width_of_charge P r bin fixedZero cutS
  have eqQ : q' = q := funext fun v => Nat.cast_injective (R := ℚ) ((val' v).trans (val v).symm)
  subst q'
  have ears := ended.ordinary_ear_count_at_or_above P r sq S (k := k) le_rfl
  obtain ⟨num,numEq⟩ := div
  change boundaryLength (G := G) R = 3*num at numEq
  change 3 ≤ boundaryLength (G := G) R at min
  have lower : 6 ≤ boundaryLength (G := G) R := by omega
  rcases rep.anchor_gap_black_charge geometry anchor gap pos join unit positive cut far M matched zero with
    balanced|⟨_,negative,white⟩
  · have balance : charge P S (!S r) = 0 := balanced
    rw [balance] at width
    change (boundaryLength (G := G) R : ℤ) ≤ -3 * 0 + 3*((Branch411.ordinaryEars P r S k).card+1) at width
    have six : boundaryLength (G := G) R = 6 := by omega
    rcases rep.bBands (k+1) with fixed|⟨e,d,b,w,mv,lb,lw,values⟩
    · have cap := flatWidth fixed
      rw [balance] at cap
      change (boundaryLength (G := G) R : ℤ) ≤ -3 * 0 + 3*(Branch411.ordinaryEars P r S k).card at cap
      omega
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have changed : h b ≠ initial P r b := by
      intro eq
      have move := values b lb
      simp [bw,eq] at move
      linarith
    obtain ⟨c,_,_,proper,_,_,_⟩ := rep.armColors
    have ur : u ≠ r := by intro e; rw [e,root_height] at anchor; omega
    have nonRoot := (rep.inward_nonroot_below_integer P r c proper sq integer fractional
      ur join covered changed (by omega)).2 e d b w mv changed
    exact False.elim (no_six_inward_of_separation P r rep.bBands bin val cutS balance six sq pos ended
      le_rfl mv lb values c proper nonRoot separate noThree)
  · have neg : charge P S (!S r) = -1 := negative
    rw [neg] at width
    change (boundaryLength (G := G) R : ℤ) ≤ -3 * (-1 : ℤ) + 3*((Branch411.ordinaryEars P r S k).card+1) at width
    have six : boundaryLength (G := G) R = 6 := by
      apply Classical.byContradiction
      intro different
      have nine : boundaryLength (G := G) R = 9 := by omega
      obtain ⟨e,d,b,w,v,mv,lb,values,ear,_,_,wk,pure⟩ :=
        negative_nine_inward_plateau P r rep.bBands bin fixedZero val cutS neg nine sq ended
      have bw : b ≠ w := unequal G (dartOf G mv.across)
      have changed : h b ≠ initial P r b := by
        intro eq
        have move := values b lb
        simp [bw,eq] at move
        linarith
      have xe := rep.anchor_gap_first_tip integer fractional sq anchor gap join covered mv lb changed
      have eu : e ≠ u := by
        have be := (mv.band P r).1
        intro eq
        rw [eq] at be
        omega
      have eFar : S e = !S r := by simpa [S,Branch411.restoreRoot,eu] using far e xe
      have wp := (pure w wk).mpr (.inr rfl)
      have bp : Strict S (!S r) b := by
        intro j bj
        by_cases wj : w ∈ j.val
        · exact wp j wj
        · exact (((mv.tips P r j).1.mp ⟨bj,wj⟩).symm) ▸ eFar
      have bk : q b = k := by
        have eq := (val b).trans (values b lb)
        have cast : (q b : ℚ) = k := by simpa [initial,lb,bw] using eq
        exact_mod_cast cast
      rcases (pure b bk).mp bp with bv|same
      · have item : v ∈ Branch411.ordinaryEars P r S k := by rw [ear]; simp
        have whiteV := (Finset.mem_filter.mp (Finset.mem_filter.mp item).1).2.2.2
        have col := mv.start.black
        rw [bv,whiteV] at col
        contradiction
      · exact bw same
    exact ⟨q,val,cutS,neg,six,white,low,coverage,shape⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_gap_black_six
