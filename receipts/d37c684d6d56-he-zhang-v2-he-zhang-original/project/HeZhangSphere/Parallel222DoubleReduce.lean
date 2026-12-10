import HeZhangSphere.Parallel222DoubleRestored
import HeZhangSphere.Parallel222DoubleLow
import HeZhangSphere.Parallel222DoubleLowSaddle
import HeZhangSphere.Parallel222DoubleUpper
import HeZhangSphere.Branch222IntegerTerminalSix

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

omit qa qb qc in
/-- Rollback exposes a balanced six-edge layer or a negative six- or
nine-edge layer. Each is excluded. -/
theorem double_integer_descent_cut_exclusion (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (order : height P r (corner q) ≤ height P r (corner t))
    {k K : ℕ} {f h : Fin n → ℚ} (rep : Repaired P r k q f)
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = Branch600.initial P r x)
    {s : Face G → Bool} (qK : K ≤ height P r (corner q)/6)
    (Klt : K < height P r (corner t)/6)
    (flat' : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ))
    (covered : 0 < K → ∀ g : Face G, s g = !s r ↔
      ∃ v ∈ g.val, repairedHigh r f s K v = true)
    (unit : ∀ g : Face G, occupancyQ P (combine (Branch600.initial P r) f h) g = 1)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0)
    (many : 2 ≤ Branch330.shoreCount s (!s r) A) :
    False := by
  classical
  have opp : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> assumption
  cases K with
  | zero =>
    have kp : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro hk
      subst k
      cases rep with | root => simp [arity,lows,Fold.below,root_height] at qs
    exact False.elim (rep.no_zero_cut P r kp sq s yes no (by simpa using flat'))
  | succ j =>
    have cut : MissedLevel (G := G) f j s := by simpa [MissedLevel] using flat'
    have cover := covered (by omega)
    have noRegular (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) : False :=
      no_regular_covered_repaired_bond P r part ac bc cc ra sq separated rep cut cover opp zero many low
    have hm := height_mod P r (corner q)
    simp only [phase] at hm
    have late : 6*(j+1) < height P r (corner q) := by
      apply lt_of_not_ge
      intro gt
      have eq : height P r (corner q) = 6*(j+1) := by omega
      exact noRegular (regular_at_terminal P r rep qs cut eq)
    obtain ⟨a,ah,as⟩ : ∃ g : Face G, height P r (corner g) ≤ 6*(j+1) ∧ s g = !s r := by
      apply Classical.byContradiction
      intro noLow
      exact noRegular (fun g hg => by
        have noOpp : s g ≠ !s r := fun side => noLow ⟨g,hg,side⟩
        cases a : s g <;> cases b : s r <;> simp_all)
    obtain ⟨_,_,_,_,_,aHeight,_,_,_⟩ := rep.exception_band P r cut ah as
    obtain ⟨oldCut,sameHigh⟩ := rep.rollback_exception P r cut ah as
    obtain ⟨big,small,lb⟩ := high_shores P r sq yes no zero cover
    obtain ⟨agree,div⟩ := rep.perimeter P r s (j+1) flat'
    have ub := rep.width_nine P r j s sq cut zero
    have orig : boundaryLength (G := G) (highShore P r s (j+1)) = 6 ∨
        boundaryLength (G := G) (highShore P r s (j+1)) = 9 := by
      have not3 := fun (h : boundaryLength (G := G) (repairedHigh r f s (j+1)) = 3) =>
        noThree ⟨_,h,big,small⟩
      change 3 ≤ boundaryLength (G := G) (repairedHigh r f s (j+1)) at lb
      change boundaryLength (G := G) (highShore P r s (j+1)) ≤ 9 at ub
      obtain ⟨m,hm⟩ := div
      have impossible : boundaryLength (G := G) (repairedHigh r f s (j+1)) ≠ 3 := not3
      omega
    have width : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)) := by omega
    have restore := restored_negative_or_balanced_six P r rep cut aHeight as zero sq width
    let S := restoreRoot r s a
    have root : S r = s r := by simp [S,restoreRoot]
    have oldCover := joined_restored_high_faces P r rep (t := t) below qs Klt unit oldCut
    change charge P S (!S r) = -1 ∨
      (charge P S (!S r) = 0 ∧ boundaryLength (G := G) (highShore P r S (j+1)) = 6) at restore
    rcases restore with neg|⟨bal,six⟩
    · have neg' : charge P S (!s r) = -1 := by rwa [root] at neg
      have nine : boundaryLength (G := G) (highShore P r S (j+1)) = 9 := by
        rcases orig with six|nine
        · exact False.elim (no_negative_restored_six_of_covered P r sq separated noThree rep cut
            aHeight as late zero neg' (fun g hg => (oldCover g).mp hg) (by change boundaryLength (G := G) (highShore P r S (j+1)) = 6; rwa [sameHigh]))
        · rwa [sameHigh]
      exact no_negative_restored_nine P r part ac bc cc ra sq separated rep cut aHeight as late zero neg' nine
    · exact no_balanced_old_six_below_two_terminals P r part ac bc cc sq separated noThree
        (by omega) oldCut bal six (fun g hg => (oldCover g).mp hg) qs ts qt late (late.trans_le order)

omit qa qb qc in
/-- Rollback exposes a balanced six-edge layer or a negative six- or
nine-edge layer. Each is excluded. -/
theorem double_integer_lower_reduction (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (order : height P r (corner q) ≤ height P r (corner t))
    {k K : ℕ} {f h : Fin n → ℚ} (rep : Repaired P r k q f)
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = Branch600.initial P r x)
    (bands : Branch330.InwardBands P r h) {s : Face G → Bool}
    (gap : K+1 < height P r (corner t)/6)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ))
    (unit : ∀ g : Face G, occupancyQ P (combine (Branch600.initial P r) f h) g = 1)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0)
    (many : 2 ≤ Branch330.shoreCount s (!s r) A) :
    False := by
  classical
  have opp : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> assumption
  have qK : K ≤ height P r (corner q)/6 := le_of_not_gt (fun lt =>
    no_joined_cut_between P r rep qs sq below bands lt gap flat unit opp zero)
  obtain ⟨flat',covered⟩ := joined_cut_below P r rep below bands gap flat unit
  exact double_integer_descent_cut_exclusion P r part ac bc cc ra sq separated noThree
    qs ts qt order rep below qK (by omega) flat' covered unit yes no zero many

omit part ac bc cc qa qb qc in
/-- At the descending terminal itself, the last repaired pair is pure
on the root side, so any flat cut transfers to the inward potential. -/
theorem joined_cut_at_or_above_descent {q t : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    (rep : Repaired P r k q f) (qs : 2 ≤ arity P r q)
    (order : height P r (corner q) ≤ height P r (corner t))
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = Branch600.initial P r x)
    (bands : Branch330.InwardBands P r h) {s : Face G → Bool}
    (high : height P r (corner q) ≤ 6*K)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ)) :
    ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      h (src G e) = (K : ℚ) ∧ h (dst G e) = (K : ℚ) := by
  let F := combine (Branch600.initial P r) f h
  have modQ := height_mod P r (corner q)
  simp only [phase] at modQ
  have qr : q ≠ r := by rintro rfl; simp [arity,lows,Fold.below,root_height] at qs
  obtain ⟨_,_,positiveQ⟩ := lower_incident_center P r qr
  by_cases strict : height P r (corner q)/6 < K
  · exact joined_cut_above P r rep bands strict flat
  have atQ : height P r (corner q) = 6*K := by omega
  obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  have agree (x : Fin n) (hx : level P r x ≤ j) :
      F x = f x := by simp [F,combine,below x (by omega)]
  have cut : MissedLevel (G := G) F j s := by simpa [F,MissedLevel] using flat
  intro i crossed
  obtain ⟨xl,yl⟩ := flat_above_terminal_descent P r rep qs atQ agree cut i crossed
  have xf := (rep.invariants P r).2.1 (src G i) (by omega)
  have yf := (rep.invariants P r).2.1 (dst G i) (by omega)
  change f (src G i) = Branch600.initial P r (src G i) at xf
  change f (dst G i) = Branch600.initial P r (dst G i) at yf
  simpa [combine,xf,yf] using flat i crossed

/-- With ordered terminals, any surviving matched cut occurs at the
band immediately preceding the inward start. -/
theorem double_integer_matched_cut_reduction
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (order : height P r (corner q) ≤ height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
    ∃ (k K : ℕ) (f h : Fin n → ℚ) (M : Perfect G) (s : Face G → Bool),
      Repaired P r k q f ∧ Branch330.InwardBands P r h ∧
      Binary P h ∧ FirstInwardBand P r t h ∧
      (∀ x, level P r x < height P r (corner t)/6 → h x = Branch600.initial P r x) ∧
      (∀ g : Face G, occupancyQ P (combine (Branch600.initial P r) f h) g = 1) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) →
        combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
        combine (Branch600.initial P r) f h (dst G e) = (K : ℚ)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      (∀ b, 2 ≤ Branch330.shoreCount s b A ∧
        Branch330.shoreCount s b A = Branch330.shoreCount s b B ∧
        Branch330.shoreCount s b A = Branch330.shoreCount s b C) ∧
      (∃ v, Strict s (!s r) v) ∧ height P r (corner t) = 6*(K+1) := by
  classical
  obtain ⟨k,f,h,rep,below,bands,bh,first,bin,size,unit⟩ :=
    two_integer_construction_with_history P r part ac bc cc qa qb qc ra sq qs ts qt order
  let F := combine (Branch600.initial P r) f h
  let U := support P F
  by_cases done : forcing G (primalEdges G U)
  · left
    exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ eq => Subtype.ext (Subtype.ext eq)),
      by simpa [U,F,primalEdges] using size,
      (fun e he => by obtain ⟨v,_,rfl⟩ := List.mem_map.mp he; exact ⟨v.property,adjacent G v.val⟩),done⟩
  have failure : ¬forcing G (primalEdges G (support P (combine (Branch600.initial P r) f h))) := done
  obtain ⟨M,s,H,yes,no,_,_,flat,zero,matched,tallies⟩ := unit_missed_bond P part ac bc cc bin unit failure
  obtain ⟨e,cross⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    apply Classical.byContradiction
    intro none
    obtain ⟨g,hg⟩ := yes
    obtain ⟨d,hd⟩ := no
    have eq := dual_connected G s (fun e => Classical.byContradiction (fun nd => none ⟨e,nd⟩)) g d
    simp [hg,hd] at eq
  obtain ⟨K,hK⟩ := joined_values_nat P r rep below bands ts (src G e)
  have HK : H = (K : ℚ) := (flat e cross).1.symm.trans hK
  subst H
  have modQ := height_mod P r (corner q)
  have modT := height_mod P r (corner t)
  simp only [phase] at modQ modT
  have tRoot : t ≠ r := by rintro rfl; simp [arity,lows,Fold.below,root_height] at ts
  obtain ⟨_,_,positiveT⟩ := lower_incident_center P r tRoot
  have tPos : 0 < height P r (corner t)/6 := by omega
  have opp : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> assumption
  have belowT : 6*K < height P r (corner t) := by
    apply lt_of_not_ge
    intro high
    have inwardFlat := joined_cut_at_or_above_descent P r rep qs order below bands
      (by omega : height P r (corner q) ≤ 6*K) flat
    obtain ⟨g,gs⟩ := opp
    obtain ⟨v,_,pure,_⟩ := Branch330.occupied_strict P flat g (by rw [unit]; norm_num)
    exact no_balanced_upper_inward_cut P r sq qs ts qt bh bands (fun x hx => below x (by omega))
      (order.trans high) high inwardFlat (zero _) (gs ▸ pure)
  obtain ⟨g,gs⟩ := opp
  obtain ⟨v,_,pure,_⟩ := Branch330.occupied_strict P flat g (by rw [unit]; norm_num)
  right
  refine ⟨k,K,f,h,M,s,rep,bands,bh,first,below,unit,flat,zero,matched,tallies,⟨v,gs ▸ pure⟩,?_⟩
  by_contra next
  exact double_integer_lower_reduction P r part ac bc cc ra sq separated noThree
    qs ts qt order rep below bands (K := K) (by omega) flat unit yes no (zero _) (tallies _).1

#print axioms joined_cut_at_or_above_descent
#print axioms double_integer_descent_cut_exclusion
#print axioms double_integer_lower_reduction
#print axioms double_integer_matched_cut_reduction
end HeZhang.FacialMap.Sphere.Branch222
