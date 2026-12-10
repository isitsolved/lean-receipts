import HeZhangSphere.Branch411Construction
import HeZhangSphere.Branch411DoubleCutGain

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- A nonforcing double-ray candidate has a genuine intermediate nine-edge
missed bond, with a pure exceptional hexagon on the repaired ray. -/
theorem double_nine_candidate (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {t z w} (saddle : 2 ≤ arity P r t)
    (wa : LowWedge P r t z) (wb : LowWedge P r t w) (ne : z ≠ w)
    (noLanding : ∀ u p v, ¬Lands P r t u (.integer p v)) :
    ∃ (k : ℕ) (f : Fin n → ℚ) (p : Face G) (x : Fin n), Repaired P r k t f ∧
      p.val ∈ A ∧ p ≠ r ∧ x ∈ p.val ∧ (∀ g, occupancyQ P f g = if g = p then 0 else 1) ∧
      let U := support P (anchorPotential P f x)
      U.card = 2*A.length+B.length ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (j : ℕ),
        6*(j+1) < height P r (corner t) ∧ (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧ MissedLevel (G := G) f j s ∧
        (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true) ∧
        boundaryLength (G := G) (highShore P r s (j+1)) = 9 ∧
        (∀ b, charge P s b = 0) ∧
        ∃ p q u y v a b, Fan P r p u ∧ Arrival P r p u q y ∧ Fan P r q v ∧
          height P r (corner q) = 6*(j+1) ∧ q.val.length = 6 ∧
          s q = !s r ∧ Strict s (!s r) v ∧
          a ≠ b ∧ Touch q.val v a ∧ Touch q.val v b ∧ Strict s (!s r) a ∧ Strict s (!s r) b) := by
  obtain ⟨k,f,p,x,rep,pa,pr,xp,profile,size,obs⟩ :=
    double_middle_candidate part ac bc cc qa qb qc P r ra sq saddle wa wb ne
  have unit (g : Face G) : occupancyQ P f g ≤ 1 := by rw [profile]; split <;> norm_num
  refine ⟨k,f,p,x,rep,pa,pr,xp,profile,size,?_⟩
  intro failure
  obtain ⟨s,h,pos,lower,yes,no,ct,cf,sealed,cut,faces,_,width,zero⟩ := obs failure
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have cut' : MissedLevel (G := G) f j s := by
    intro e diff
    simpa only [Nat.cast_succ] using cut e diff
  have nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9 := by
    rcases width with six | nine
    · exact False.elim (doubleCut_no_six P r part ac bc cc qa qb qc ra sq separate
        rep saddle wa wb ne noLanding unit cut' lower (zero _) six)
    · exact nine
  exact ⟨s,j,lower,yes,no,ct,cf,sealed,cut',faces,nine,zero,
    doubleCut_nine_negative_increment P r part ac bc cc ra sq separate rep saddle wa wb ne
      unit cut' lower (zero _) nine⟩

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.double_nine_candidate
