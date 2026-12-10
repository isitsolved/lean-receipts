import HeZhangSphere.Branch411AdjacentComplete
import HeZhangSphere.Branch411Point
import HeZhangSphere.Branch411DoubleCutSix

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- A failure at the exact budget forces the isolated, two-ray case.
For either incoming ray there is an actual repaired and anchored candidate
and a missed bond with nine old high-shore edges. -/
theorem failure_requires_nine (failure : ¬cfSize G (2*A.length+B.length)) :
    ¬Disk.AdjacentSquares G ∧
    ∃ (P : Bipartition G) (r t : Face G) (a b : Fin n),
      r.val ∈ A ∧ r.val.length = 4 ∧ 2 ≤ arity P r t ∧ a ≠ b ∧
      LowWedge P r t a ∧ LowWedge P r t b ∧ (∀ w p u, ¬Lands P r t w (.integer p u)) ∧
      ∀ z, LowWedge P r t z → ∃ (k j : ℕ) (f : Fin n → ℚ) (p : Face G) (x : Fin n) (s : Face G → Bool),
        Repaired P r k t f ∧ p.val ∈ A ∧ p ≠ r ∧ x ∈ p.val ∧
        (∀ g, occupancyQ P f g = if g = p then 0 else 1) ∧
        let U := support P (anchorPotential P f x)
        U.card = 2*A.length+B.length ∧ ¬forcing G (primalEdges G U) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧
        MissedLevel (G := G) f j s ∧ 6*(j+1) < height P r (corner t) ∧
        boundaryLength (G := G) (highShore P r s (j+1)) = 9 ∧
        (∀ g, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧ ∀ side, charge P s side = 0 := by
  classical
  have separate : ¬Disk.AdjacentSquares G := fun adj =>
    failure (adjacent_complete part ac bc cc qa qb qc adj)
  obtain ⟨P⟩ := bipartition G
  obtain ⟨r,ra,sq⟩ := square_root G A B C part qa
  rcases point_or_double P r part ac bc cc qa qb qc ra sq with done|adj|⟨t,a,b,sd,ab,wa,wb,none⟩
  · exact False.elim (failure done)
  · exact False.elim (separate adj)
  refine ⟨separate,P,r,t,a,b,ra,sq,sd,ab,wa,wb,none,?_⟩
  intro z wz
  have candidate (w : Fin n) (ww : LowWedge P r t w) (ne : z ≠ w) :=
    double_middle_candidate part ac bc cc qa qb qc P r ra sq sd wz ww ne
  have data := if ez : z = a then candidate b wb (ez.symm ▸ ab) else candidate a wa ez
  obtain ⟨k,f,p,x,rep,pa,pr,xp,profile,cost,obs⟩ := data
  let U := support P (anchorPotential P f x)
  have miss : ¬forcing G (primalEdges G U) := by
    intro good
    apply failure
    exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ eq => Subtype.ext (Subtype.ext eq)),
      by simpa [primalEdges,U] using cost,fun e he => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
        exact ⟨v.property,adjacent G v.val⟩,good⟩
  obtain ⟨s,h,hp,ht,yes,no,ct,cf,sealed,cut,faces,_,width,balance⟩ := obs miss
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have flat : MissedLevel (G := G) f j s := fun e ne => by simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using cut e ne
  have cap (g) : occupancyQ P f g ≤ 1 := by rw [profile]; split <;> norm_num
  have nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9 :=
    width.resolve_left (doubleCut_no_six P r part ac bc cc qa qb qc ra sq separate rep sd wa wb ab none cap flat ht (balance _))
  exact ⟨k,j,f,p,x,s,rep,pa,pr,xp,profile,cost,miss,sealed,flat,ht,nine,faces,ct,cf,yes,no,balance⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.failure_requires_nine
