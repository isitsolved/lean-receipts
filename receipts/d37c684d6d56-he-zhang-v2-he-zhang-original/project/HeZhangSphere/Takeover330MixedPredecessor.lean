import HeZhangSphere.Takeover330MixedOmission
import HeZhangSphere.Split330MixedBelowRemaining

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Immediately below the integer saddle and strictly below the
fractional anchor, the separated mixed omission rolls back to the
connected original negative nine-boundary. The input is the original
level cut and its actual perfect matching. -/
theorem mixed_predecessor_rollback_nine
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {s u c : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (anchor : level P r x = height P r (corner u)/6) (wBand : level P r w = level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = c then 1 else 0))
    {M : Perfect G} {d : Face G → Bool} {k : ℕ}
    (pos : 0 < k) (before : k+1 = height P r (corner s)/6) (below : k < level P r x)
    (cut : MixedLevelCut F d (k : ℚ)) (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0)
    (internal : ∀ b y, Strict d b y → Strict d b (M.mate y))
    (counts : ∀ b, shoreCount d b A = shoreCount d b B ∧
      shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0))
    (first : ∀ b : Fin n, P.part b = false → level P r b = k+1 →
      h b ≠ initial P r b → (∃ e : Edge G, atVertex b e ∧ BondEdge d e) →
      FirstBlackGateRollback P r s u f h M d k b ∧ Disk.AdjacentSquares G) :
    ∃ (m : ℕ) (q : Face G), Branch411.Repaired P r m u f ∧ MixedLevelCut f d (k : ℚ) ∧
      height P r (corner q) = 6*k ∧ d q = !d r ∧
      let D := Branch411.restoreRoot r d q
      BoundaryAt D (level P r) k ∧ charge P D (!D r) = -1 ∧
      boundaryLength (G := G) (highShore P r D k) = 9 ∧
      (lowWhites P r D k).card = 2 ∧
      (Disk.shoreGraph G (highShore P r D k)).Preconnected ∧ D s = !D r := by
  classical
  have occupied (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have result := mixed_remaining_below_anchor P r part ac bc cc qa qb qc ra sq separate saddle
    frac rep anchor wBand join full occupied pos below before.symm.le cut yes no zero internal counts
  rcases result with ⟨a,g,b,v,mv,band,raised,_,x,y,_,_,legs⟩|⟨_,rest⟩
  · have moved : h b ≠ initial P r b := by rw [raised]; intro eq; linarith
    obtain ⟨_,_,_,_,e,be,_,_,cross⟩ := legs x (.inl rfl)
    exact (separate ((first b mv.start.black band moved ⟨e,be,cross⟩).2)).elim
  · exact rest

/-- The connected old high shore cannot contain the saddle one band
above its threshold. Its two high wedges would be joined strictly
above the saddle in the original mesh. -/
theorem no_mixed_connected_predecessor_saddle
    {s : Face G} {w : Fin n} (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    {D : Face G → Bool} {k : ℕ} (before : k+1 = height P r (corner s)/6)
    (cut : BoundaryAt D (level P r) k)
    (conn : (Disk.shoreGraph G (highShore P r D k)).Preconnected)
    (far : D s = !D r) : False := by
  classical
  obtain ⟨a,b,ab,ha,hb⟩ : ∃ a b, a ≠ b ∧ HighWedge P r s a ∧ HighWedge P r s b := by
    rcases saddle_wedges P r saddle with high|⟨i,j,ij,li,lj⟩
    · exact high
    · cases double_wedge_exhausts P r sq saddle li lj ij frac
  let R := highShore P r D k
  let U (t : Site G) := height P r (corner s) < height P r t
  have sHeight : height P r (corner s) = 6*(k+1) := by
    have hm := height_mod P r (corner s)
    simp [phase] at hm
    omega
  have inR {v : Fin n} (hi : HighWedge P r s v) : R v = true := by
    have vh := hi.high
    have vk : k < level P r v := by unfold level; omega
    exact decide_eq_true ⟨vk,far ▸ strict_off_level cut vk.ne' hi.onFace⟩
  have upper {v : Fin n} (hv : R v = true) : U (center v) := by
    have lev : k < level P r v := (of_decide_eq_true hv).1
    have hm := height_mod P r (center v)
    cases col : P.part v <;> simp [phase,col] at hm <;> unfold U level at * <;> omega
  obtain ⟨walk⟩ := conn ⟨a,inR ha⟩ ⟨b,inR hb⟩
  have follow {v w : {v : Fin n // R v = true}} (path : (Disk.shoreGraph G R).Walk v w) :
      Via U (center v.val) (center w.val) := by
    induction path with
    | @nil v => exact ⟨upper v.property,.refl⟩
    | @cons v w _ step _ rest =>
      have head : Relation.ReflTransGen (fun a b => Spoke a b ∧ U a ∧ U b)
          (center v.val) (center w.val) :=
        .single ⟨.across step,upper v.property,upper w.property⟩
      exact ⟨upper v.property,head.trans rest.2⟩
  exact Branch222.integer_split P r ha hb ab (follow walk)

/-- There is no matched omission immediately below the integer saddle
when that band is strictly below the fractional anchor on a separated
map. The first gate and its avoidance are both analyzed on this bond. -/
theorem no_mixed_predecessor_omission
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {s u c : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (anchor : level P r x = height P r (corner u)/6) (wBand : level P r w = level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = c then 1 else 0))
    {M : Perfect G} {d : Face G → Bool} {k : ℕ}
    (pos : 0 < k) (before : k+1 = height P r (corner s)/6) (below : k < level P r x)
    (cut : MixedLevelCut F d (k : ℚ)) (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0)
    (internal : ∀ b y, Strict d b y → Strict d b (M.mate y))
    (counts : ∀ b, shoreCount d b A = shoreCount d b B ∧
      shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0))
    (first : ∀ b : Fin n, P.part b = false → level P r b = k+1 →
      h b ≠ initial P r b → (∃ e : Edge G, atVertex b e ∧ BondEdge d e) →
      FirstBlackGateRollback P r s u f h M d k b ∧ Disk.AdjacentSquares G) :
    False := by
  obtain ⟨m,q,ray,source,qh,qFar,old,negative,nine,ears,conn,sFar⟩ :=
    mixed_predecessor_rollback_nine P r part ac bc cc qa qb qc ra sq separate rep saddle frac
      anchor wBand join full occ pos before below cut yes no zero internal counts first
  exact no_mixed_connected_predecessor_saddle P r sq saddle frac before old conn sFar

/-- In the separated mixed branch, the construction either gives
the target forcing set or a matched omission outside the positive
integer predecessor band below the anchor. -/
theorem mixed_forcing_or_matched_outside_predecessor
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (separate : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
        (M : Perfect G) (d : Face G → Bool) (k : ℤ),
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
      ∀ j : ℕ, k = j → 0 < j → j < level P r x → j+1 ≠ height P r (corner s)/6 := by
  rcases mixed_forcing_or_matched_first_gate_rollback P r part ac bc cc qa qb qc ra sq saddle frac with
    forcing|⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,bd,zero,internal,counts,first⟩
  · exact .inl forcing
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,bd,zero,internal,counts,?_⟩
  intro j kj pos below before
  have cut : MixedLevelCut F d (j : ℚ) := by rw [←Int.cast_natCast,←kj]; exact bd
  exact no_mixed_predecessor_omission P r part ac bc cc qa qb qc ra sq separate
    rep saddle frac xl wb eq full occ pos before below cut yes no (zero _) internal counts
    (first j · kj pos before below)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_predecessor_rollback_nine
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_connected_predecessor_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_predecessor_omission
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_matched_outside_predecessor
