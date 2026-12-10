import HeZhangSphere.Branch411DoubleCutRimPorts
import HeZhangSphere.Branch222IntegerTerminalEar

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At a band below the common terminal, any fan belongs to one of
the two incoming arms. The other arm is present in the same band
and both upper tips remain on the terminal's side of the old cut. -/
theorem doubleCut_fan_terminal_pair {s h} (cut : BoundaryAt s (level P r) h)
    (sq : r.val.length = 4) {t z w} (saddle : 2 ≤ arity P r t)
    (wa : LowWedge P r t z) (wb : LowWedge P r t w) (ne : z ≠ w)
    (before : 6*h < height P r (corner t)) {q v}
    (fan : Fan P r q v) (qh : height P r (corner q) = 6*h) :
    ∃ (base base' : Fin n) (p a b : Face G) (u za zb : Fin n),
      base ≠ base' ∧ Arm P r base h q v ∧ Arm P r base' h p u ∧
      Arrival P r q v a za ∧ Arrival P r p u b zb ∧ s a = s t ∧ s b = s t := by
  obtain ⟨l,_,_,left⟩ := saddle_wedge_on_terminal_arm P r saddle wa
  obtain ⟨m,_,_,right⟩ := saddle_wedge_on_terminal_arm P r saddle wb
  have lm : l ≠ m := fun eq => ne (terminal_unique P r left (eq.symm ▸ right)).2
  obtain ⟨p,a,u,za,trace,arrival,sideA⟩ := doubleCut_terminal_ear P r cut left before
  obtain ⟨p',b,u',zb,trace',arrival',sideB⟩ := doubleCut_terminal_ear P r cut right before
  obtain ⟨x,y,has⟩ := square_root_two_fans P r sq h
  have allBases : (l = x ∧ m = y) ∨ (l = y ∧ m = x) := by
    have first := has p u (trace.fan P r) (doubleCut_arm_height P r trace)
    have second := has p' u' (trace'.fan P r) (doubleCut_arm_height P r trace')
    have e₁ {a} (arm : Arm P r a h p u) := doubleCut_arm_origin_unique P r trace arm
    have e₂ {a} (arm : Arm P r a h p' u') := doubleCut_arm_origin_unique P r trace' arm
    rcases first with f|f <;> rcases second with g|g
    · exact False.elim (lm ((e₁ f).trans (e₂ g).symm))
    · exact Or.inl ⟨e₁ f,e₂ g⟩
    · exact Or.inr ⟨e₁ f,e₂ g⟩
    · exact False.elim (lm ((e₁ f).trans (e₂ g).symm))
  have qArm : Arm P r l h q v ∨ Arm P r m h q v := by
    rcases allBases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact has q v fan qh
    · exact (has q v fan qh).symm
  rcases qArm with lq|mq
  · obtain ⟨rfl,rfl⟩ := lq.deterministic P r trace
    exact ⟨l,m,p',a,b,u',za,zb,lm,lq,trace',arrival,arrival',sideA,sideB⟩
  · obtain ⟨rfl,rfl⟩ := mq.deterministic P r trace'
    exact ⟨m,l,p,b,a,u,zb,za,lm.symm,mq,trace,arrival',arrival,sideB,sideA⟩

/-- The two positive-height fans of distinct root rays have different
actual corners. -/
theorem doubleCut_fan_distinct_corners {base base' h q p v u}
    (ne : base ≠ base') (pos : 0 < h) (a : Arm P r base h q v) (b : Arm P r base' h p u) :
    q ≠ p := by
  intro eq
  subst p
  have qr : q ≠ r := by
    intro eq
    have ht := doubleCut_arm_height P r a
    rw [eq,root_height] at ht
    omega
  have fanA := a.fan P r
  have fanB := b.fan P r
  obtain ⟨z,zq,zlow⟩ := lower_incident_center P r qr
  have white : P.part z = true := by
    cases c : P.part z
    · have high := fan_black_high P r fanA z zq c
      omega
    · rfl
  have apart {w} (fan : Fan P r q w) : w ∉ G.neighbors z := by
    intro adj
    have high := fan_neighbor_high P r fan zq (G.symmetric _ _ adj)
    omega
  have vu := (opposite_capacity P zq white fanA.2.1 fanB.2.1 fanA.1 fanB.1 (apart fanA) (apart fanB)).2
  subst u
  exact ne (doubleCut_arm_origin_unique P r a b)


/-- Strictly below the top band, the two fans give distinct
lower corners, upper corners, and old low ears. -/
theorem doubleCut_fan_terminal_pair_strict {s h} (cut : BoundaryAt s (level P r) h)
    (sq : r.val.length = 4) {t z w} (saddle : 2 ≤ arity P r t)
    (wa : LowWedge P r t z) (wb : LowWedge P r t w) (ne : z ≠ w)
    (positive : 0 < h) (before : 6*(h+1) < height P r (corner t)) {q v}
    (fan : Fan P r q v) (qh : height P r (corner q) = 6*h) :
    ∃ (base base' : Fin n) (p a b : Face G) (u za zb : Fin n),
      base ≠ base' ∧ Arm P r base h q v ∧ Arm P r base' h p u ∧
      Arrival P r q v a za ∧ Arrival P r p u b zb ∧ s a = s t ∧ s b = s t ∧
      q ≠ p ∧ a ≠ b ∧ za ≠ zb := by
  obtain ⟨base,base',p,a,b,u,za,zb,bases,first,second,arr,hit,sa,sb⟩ :=
    doubleCut_fan_terminal_pair P r cut sq saddle wa wb ne (by omega) fan qh
  have tips := doubleCut_fan_distinct_corners P r bases positive first second
  have ears : za ≠ zb := fun eq => bases (doubleCut_same_ear P r first second arr hit eq)
  have away : a ≠ b := by
    intro eq
    subst b
    have critical : Branch330.Critical P r (corner a) :=
      Branch222.arity_of_two_white_wedges P r ears arr.wedge hit.wedge
    have eq := congrArg (height P r) (double_wedge_exhausts P r sq saddle wa wb ne critical)
    have rise := arr.unitRise
    omega
  exact ⟨base,base',p,a,b,u,za,zb,bases,first,second,arr,hit,sa,sb,tips,away,ears⟩

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_fan_terminal_pair
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_fan_distinct_corners

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_fan_terminal_pair_strict
