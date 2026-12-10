import HeZhangSphere.Takeover330MixedFractionalShore

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A negative strict shore has a black vertex whose original matching
edge exits the shore. Internal matching pairs cancel in the charge. -/
private theorem negative_charge_has_black_exit (M : Perfect G) {D : Face G → Bool}
    (negative : charge P D (!D r) < 0) :
    ∃ v : Fin n, P.part v = false ∧ Strict D (!D r) v ∧ ¬Strict D (!D r) (M.mate v) := by
  classical
  by_contra! noExit
  let pair := fun v : Fin n =>
    if Strict D (!D r) v ∧ Strict D (!D r) (M.mate v)
    then if P.part v then (1 : ℤ) else -1 else 0
  let equiv : Fin n ≃ Fin n := ⟨M.mate,M.mate,M.invol,M.invol⟩
  have cancel (v : Fin n) : pair (M.mate v) = -pair v := by
    have color := P.cross _ _ (M.adjacent v)
    by_cases a : Strict D (!D r) v <;> by_cases b : Strict D (!D r) (M.mate v) <;>
      cases c : P.part v <;> simp [pair,M.invol,a,b,color,c]
  have sum := equiv.sum_comp pair
  change (∑ v, pair (M.mate v)) = ∑ v, pair v at sum
  simp_rw [cancel,Finset.sum_neg_distrib] at sum
  have lower (v : Fin n) : pair v ≤ if Strict D (!D r) v then
      if P.part v then (1 : ℤ) else -1 else 0 := by
    by_cases a : Strict D (!D r) v
    · cases c : P.part v
      · simp [pair,a,c,noExit v c a]
      · by_cases b : Strict D (!D r) (M.mate v) <;> simp [pair,a,b,c]
    · simp [pair,a]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => lower v)
  change (∑ v, pair v) ≤ charge P D (!D r) at bound
  omega

/-- A first-gate rollback retains the actual matching and identifies
the exceptional low face, its charge and the projected perimeter. -/
def FirstBlackGateRollback (s u : Face G) (f h : Fin n → ℚ)
    (M : Perfect G) (d : Face G → Bool) (k : ℕ) (b : Fin n) : Prop :=
    ∃ (q : Face G) (v : Fin n),
      d s = !d r ∧ d u = !d r ∧ height P r (corner q) = 6*k ∧ d q = !d r ∧
      Fan P r q v ∧ Strict d (!d r) v ∧ f v = initial P r v+1 ∧
      (∃ p : Fin n → ℕ, (∀ y, (p y : ℚ) = Branch222.combine (initial P r) f h y) ∧
        boundaryLength (G := G) (highPart p d (!d r) k) = 6) ∧
      let D := Branch411.restoreRoot r d q
      MixedLevelCut h D (k : ℚ) ∧ charge P D (!D r) = -1 ∧
      (∀ v, CenterPeak P r v → Strict D (D s) v) ∧
      (∃ e : Edge G, atVertex b e ∧ atVertex (M.mate b) e ∧
        s ∈ sides e ∧ selected P r e ∧ BondEdge d e ∧ BondEdge D e) ∧
      (∀ v, Strict D (!D r) v → (Strict D (!D r) (M.mate v) ↔ M.mate v ∉ q.val)) ∧
      ∃ v : Fin n, P.part v = false ∧ Strict D (!D r) v ∧ M.mate v ∈ q.val

/-- The rollback at an actual crossing of the first lowered black tip.
The exceptional face is determined by the source repair. Its restoration
has charge minus one and preserves the original matched gate edge. -/
theorem mixed_first_black_gate_negative_rollback
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {s u extra : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (terminal : Third P r u w ∨ ∃ v t, TwoThirds P r u v w t)
    (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (extraDifferent : classColor A B extra ≠ classColor A B r)
    (xsOcc : occupancyQ P F s = 1)
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0))
    {d : Face G → Bool} {k : ℕ}
    (pos : 0 < k) (before : k+1 = height P r (corner s)/6)
    (below : k < level P r x) (cut : MixedLevelCut F d (k : ℚ))
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0)
    (M : Perfect G) (internal : ∀ b y, Strict d b y → Strict d b (M.mate y))
    {b : Fin n} (black : P.part b = false) (bk : level P r b = k+1)
    (moved : h b ≠ initial P r b)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge d e) :
    FirstBlackGateRollback P r s u f h M d k b ∧ Disk.AdjacentSquares G := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have covered (g : Face G) : 1 ≤ occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have order : height P r (corner s)/6 ≤ height P r (corner u)/6 := by omega
  obtain ⟨t,b',y,mv,bb,yb,vals,xs⟩ := rep.first_integer_rhombus P r c proper sq saddle
    uRegular ur order anchor join xsOcc (covered u)
  have byNe : b ≠ y := fun eq => by simp [eq,mv.white] at black
  have bEq : b = b' := Classical.byContradiction (fun ne =>
    moved (by simpa [ne,byNe] using vals b (bk.trans before)))
  subst b'
  obtain ⟨m,ray⟩ := rep.source
  have proj : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
      (by rw [←anchor]; exact_mod_cast below)
  have values (v : Fin n) (vk : level P r v = k+1) := vals v (vk.trans before)
  obtain ⟨_,strict⟩ := mixed_next_inward_white_off_boundary P r ray rep.aBands
    proj mv (yb.trans before.symm) values
  have pureY := strict t mv.target
  have split : d s ≠ d t := by
    intro eq
    have all (g : Face G) (bg : b ∈ g.val) : d g = d t := by
      by_cases gs : g = s
      · simpa [gs] using eq
      exact pureY g (other_corners_shared mv.across mv.start.onFace
        (((mv.tips P r s).1.mpr rfl).2) bg gs)
    obtain ⟨e,be,cross⟩ := hit
    exact cross ((all _ (Branch222.endpoints_on_face be (by simp [sides]))).trans
      (all _ (Branch222.endpoints_on_face be (by simp [sides]))).symm)
  obtain ⟨sFar,_,q,v,qh,qFar,fan,pure,raised,six,negative,adjacent⟩ :=
    mixed_first_gate_has_raised_black P r part ac bc cc qa qb qc ra sq rep saddle frac terminal
      uRegular extraDifferent anchor xu xs join full occ mv pos below bk values cut pureY split yes no zero
  obtain ⟨a,ah,aFar,uFar,restored,peak,edge,mates⟩ :=
    mixed_first_black_gate_actual_rollback P r part ac bc cc qa qb qc ra sq rep saddle frac
      uRegular ur extraDifferent xsOcc anchor xu join full occ pos before below cut yes no zero
      M internal black bk moved hit
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have proj' : MixedLevelCut (Branch222.combine (initial P r) f h) d ((j : ℚ)+1) := by
    simpa only [hj,Nat.cast_succ] using proj
  have different : (!d r) ≠ d r := by cases hr : d r <;> simp [hr]
  have same : a = q := by
    rcases mixed_source_inward_exception P r ray rep.aBands proj' with all|⟨i,g,c',z',fan',arr,zj,mz,gh,cr,zr,unique⟩
    · exact (different (qFar.symm.trans (all q (by omega)))).elim
    · exact (unique a (by omega) (fun e => different (aFar.symm.trans e))).trans
        (unique q (by omega) (fun e => different (qFar.symm.trans e))).symm
  subst a
  obtain ⟨w,wb,wp,exit⟩ := negative_charge_has_black_exit P r M (by rw [negative]; decide)
  have mateOn : M.mate w ∈ q.val := by
    by_contra off
    exact exit ((mates w wp).mpr off)
  exact ⟨⟨q,v,sFar,uFar,qh,qFar,fan,pure,raised,six,restored,negative,peak,edge,mates,
    w,wb,wp,mateOn⟩,adjacent⟩

/-- On a map with separated squares, the actual matched omission
immediately below the integer saddle avoids its first lowered black tip. -/
theorem no_mixed_first_black_gate_of_separation
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    {s u extra : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (terminal : Third P r u w ∨ ∃ v t, TwoThirds P r u v w t)
    (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (extraDifferent : classColor A B extra ≠ classColor A B r)
    (xsOcc : occupancyQ P F s = 1)
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0))
    {d : Face G → Bool} {k : ℕ}
    (pos : 0 < k) (before : k+1 = height P r (corner s)/6)
    (below : k < level P r x) (cut : MixedLevelCut F d (k : ℚ))
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0)
    (M : Perfect G) (internal : ∀ b y, Strict d b y → Strict d b (M.mate y))
    {b : Fin n} (black : P.part b = false) (bk : level P r b = k+1)
    (moved : h b ≠ initial P r b)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge d e) :
    False :=
  separate (mixed_first_black_gate_negative_rollback P r part ac bc cc qa qb qc ra sq
    rep saddle frac terminal uRegular ur extraDifferent xsOcc anchor xu join full occ
    pos before below cut yes no zero M internal black bk moved hit).2

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_black_gate_negative_rollback
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_first_black_gate_of_separation
