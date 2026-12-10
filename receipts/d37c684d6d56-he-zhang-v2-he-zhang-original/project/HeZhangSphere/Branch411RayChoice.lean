import HeZhangSphere.Branch411NineOnly
import HeZhangSphere.Branch411IntegerAnchor

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- Attach the peak to the explicitly chosen downward repair. All cut
statements refer to this one potential, so the last arrival of the
chosen ray remains available to the caller. -/
theorem chosen_double_candidate (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {k t f z w} (rep : Repaired P r k t f)
    (saddle : 2 ≤ arity P r t) (wa : LowWedge P r t z) (wb : LowWedge P r t w) (zw : z ≠ w)
    (noLanding : ∀ b p v, ¬Lands P r t b (.integer p v)) :
    ∃ (p : Face G) (x : Fin n), p.val ∈ A ∧ p ≠ r ∧ x ∈ p.val ∧ P.part x = false ∧
      (∀ g, occupancyQ P f g = if g = p then 0 else 1) ∧
      let U := support P (anchorPotential P f x)
      U.card = 2*A.length+B.length ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (j : ℕ),
        MissedLevel (G := G) f j s ∧ 6*(j+1) < height P r (corner t) ∧
        boundaryLength (G := G) (highShore P r s (j+1)) = 9 ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧
        (∀ g, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧ ∀ side, charge P s side = 0) := by
  classical
  obtain ⟨_,_,p,_,_,pa,pr,zero,_,_,_,_⟩ := saddle_anchor_data P r part ac bc cc qa qb qc ra sq saddle wa
  have profile := double_profile part ac bc cc qa qb qc P r ra sq saddle wa wb zw rep pa pr zero
  let color := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have same : color p = color r := by simp [color,classColor,ra,pa]
  have stay : ∀ v ∈ p.val, ∀ e : Edge G, atVertex v e → load P f e = load P (initial P r) e :=
    fun v vp e inc => rep.star_at_peak P r color proper pr same zero vp inc
  have integral (v : Fin n) : ∃ m : ℕ, f v = (m : ℚ) := ⟨_,(rep.cast_level P r v).symm⟩
  obtain ⟨x,xp,black,size,_,⟨e,ex,two⟩,miss⟩ :=
    anchor_integer_repair P r color proper pr same zero (rep.invariants P r).2.2 profile integral stay
  have raw := (exact_point_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  have eq := congrArg Finset.card (Branch222.initial_support P r)
  have card := (rep.invariants P r).1
  have target : (support P (anchorPotential P f x)).card = 2*A.length+B.length := by
    rw [size,card]
    exact eq ▸ raw
  refine ⟨p,x,pa,pr,xp,black,profile,target,?_⟩
  intro fail
  obtain ⟨s,h,yes,no,ct,cf,sealed,_,cut,balance⟩ := miss fail
  have pos : 0 < k := by
    cases rep with
    | root => simp [arity,lows,below,root_height] at saddle
    | extend => omega
  have hpos : 0 < h := by
    apply Nat.pos_of_ne_zero
    intro h0
    subst h
    exact rep.no_zero_cut P r pos sq s yes no (by simpa using cut)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have missed : MissedLevel (G := G) f j s := fun e ne => by simpa only [Nat.cast_succ] using cut e ne
  have faces := rep.high_faces P r profile xp black ex two sealed cut
  have large := large_high P r part ac bc cc qa qb qc sq yes no (balance _) faces
  have below : 6*(j+1) < height P r (corner t) := by
    apply lt_of_not_ge
    intro old
    have sameHigh := rep.high_agrees P r s (j+1) old
    rw [sameHigh] at large
    have up := rep.double_upper_width P r sq saddle wa wb zw j s old missed (balance _)
    omega
  obtain ⟨sameR,d,dEq⟩ := rep.perimeter P r s (j+1) cut
  rw [sameR] at large dEq
  have cap := rep.width_nine P r j s sq missed (balance _)
  have unit (g) : occupancyQ P f g ≤ 1 := by rw [profile]; split <;> norm_num
  have nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9 := by
    have either : boundaryLength (G := G) (highShore P r s (j+1)) = 6 ∨
        boundaryLength (G := G) (highShore P r s (j+1)) = 9 := by omega
    exact either.resolve_left (doubleCut_no_six P r part ac bc cc qa qb qc ra sq separate rep saddle wa wb zw
      noLanding unit missed below (balance _))
  exact ⟨s,j,missed,below,nine,sealed,faces,ct,cf,yes,no,balance⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.chosen_double_candidate
