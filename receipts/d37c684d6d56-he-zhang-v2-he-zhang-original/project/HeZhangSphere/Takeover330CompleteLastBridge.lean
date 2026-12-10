import HeZhangSphere.Takeover330CompleteLastMatching

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private incident_to_other from HeZhangSphere.Branch330MainPathRhombus

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem RimSide.only_ends {g : Face G} {x y : Fin n} (e : RimSide g x y)
    (different : x ≠ y) {z : Fin n} (atZ : atVertex z e.edge) : z = x ∨ z = y := by
  rcases e.xEdge with xS|xD <;> rcases e.yEdge with yS|yD
  · exact (different (xS.symm.trans yS)).elim
  · exact atZ.elim (fun zS => .inl (zS.symm.trans xS)) (fun zD => .inr (zD.symm.trans yD))
  · exact atZ.elim (fun zS => .inr (zS.symm.trans yS)) (fun zD => .inl (zD.symm.trans xD))
  · exact (different (xD.symm.trans yD)).elim

/-- The ordinary higher C star above an AB slot and the rising A face
of the following lower C star share an old high black vertex. This
provides an actual upper-component contact across the intermediate B. -/
theorem CStarFrame.upper_drop_reaches_following_A_rise_with_white
    {g q : Face G} (F : CStarFrame P r g A B) (J : CStarFrame P r q A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ v, ¬Critical P r (center v))
    (qC : q.val ∈ C) {h : ℕ} (gh : height P r (corner g) = 6*h) (qh : height P r (corner q) = 6*(h+1))
    (aDrop : height P r (corner J.aDrop.other) = 6*h)
    (join : J.bDrop.other = F.bIn.other) (unit : arity P r F.bIn.other = 1) :
    (height P r (corner F.aRise.other) = 6*(h+1) ∧
      ∃ v ∈ F.aRise.other.val, v ∈ q.val ∧ P.part v = false ∧ 6*(h+1) < height P r (center v)) ∧
    ∃ w ∈ F.bIn.other.val, w ∈ F.aRise.other.val ∧ w ∈ q.val ∧ P.part w = true ∧
      ∀ z ∈ F.bIn.other.val, P.part z = true →
        height P r (corner F.bIn.other) < height P r (center z) → z = w := by
  classical
  let b := F.bIn.other
  have FH := F.integer_heights part ac bc cc qa qb qc ra sq none
  have bh : height P r (corner b) = 6*h := FH.bIn.trans gh
  have jzb : J.rim.z ∈ b.val := by
    change J.rim.z ∈ F.bIn.other.val
    rw [←join]
    exact J.bDrop.xOther
  have jzq := (touch_ends J.rim.uz).2
  have xg := (touch_ends F.rim.xu).1
  have xBlack := ((high_mem P r).mp F.rim.xUp).2.1
  have xh := ((high_mem P r).mp F.rim.xUp).2.2
  have jzHi : height P r (corner b) < height P r (center J.rim.z) := by
    have rad := height_of_radius P r jzq
    simp [phase,J.rim.zBlack,qh,bh] at rad ⊢
    omega
  have zNotWedge : ¬HighWedge P r b J.rim.z := by
    intro wedge
    have flat := wedge_corners P r wedge jzq
    rw [qh,bh] at flat
    omega
  obtain ⟨w,wb,wWhite,wHi⟩ : ∃ w ∈ b.val, P.part w = true ∧
      height P r (corner b) < height P r (center w) := by
    apply Classical.byContradiction
    intro no
    apply zNotWedge
    refine ⟨J.rim.zBlack,jzb,jzHi,?_⟩
    intro w touch
    have wb := (touch_ends touch).2
    have white : P.part w = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp b.property) touch),J.rim.zBlack]
    exact lt_of_le_of_ne (Nat.le_of_not_gt (fun hi => no ⟨w,wb,white,hi⟩)) (radial_ne P r wb)
  have onlyW (u : Fin n) (member : u ∈ highs P r b true) : u = w := by
    obtain ⟨ub,white,hi⟩ := (high_mem P r).mp member
    apply Classical.byContradiction
    intro ne
    have eq := two_high_color P r (classColor A B) (classColor_proper part ac bc cc)
      ub wb ne white wWhite hi wHi
    exact main_A_not_B part ((main_class_A_iff (B := B)).mp
      (eq.trans (main_class_A_iff.mpr ra))) F.bInB
  have wMem : w ∈ highs P r b true := (high_mem P r).mpr ⟨wb,wWhite,wHi⟩
  have countW : (highs P r b true).length = 1 := by
    have nodup : (highs P r b true).Nodup := (G.facial _ (List.mem_toFinset.mp b.property)).1.filter _
    have bound := packing_length _ [w] nodup (fun u m => by simp [onlyW u m])
    have positive := List.length_pos_of_mem wMem
    simp at bound
    omega
  have countB : (highs P r b false).length = 2 := by
    have cap := (caps P r b).1
    change arity P r b = 1 at unit
    unfold arity at unit
    omega
  obtain ⟨x,y,xy,wx,wy⟩ := two_neighbors (List.mem_toFinset.mp b.property) wb
  have blackNear {v : Fin n} (wv : Touch b.val w v) : v ∈ highs P r b false := by
    have adj := touch_adj (List.mem_toFinset.mp b.property) wv
    have vb := (touch_ends wv).2
    have black : P.part v = false := by simp [P.cross _ _ adj,wWhite]
    exact (high_mem P r).mpr ⟨vb,black,
      white_high_black_high P r (G.symmetric _ _ adj) black wHi vb wb⟩
  have link (v : Fin n) (vb : v ∈ b.val) (black : P.part v = false)
      (vh : height P r (corner b) < height P r (center v)) : w ∈ G.neighbors v := by
    have vm := (high_mem P r).mpr ⟨vb,black,vh⟩
    have xy' : v = x ∨ v = y := by
      apply Classical.byContradiction
      intro ne
      have vx : v ≠ x := fun e => ne (.inl e)
      have vy : v ≠ y := fun e => ne (.inr e)
      have tooMany := packing_length [v,x,y] (highs P r b false)
        (by simp [vx,vy,xy]) (by simp [vm,blackNear wx,blackNear wy])
      simp [countB] at tooMany
    rcases xy' with rfl|rfl
    · exact touch_adj (List.mem_toFinset.mp b.property) wx.symm
    · exact touch_adj (List.mem_toFinset.mp b.property) wy.symm
  have waOut : w ∉ J.aDrop.other.val := by
    intro wa
    have ne := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
      J.aDropA F.bInB wa wb wWhite (by rw [aDrop,←bh]; exact wHi)
    exact ne (aDrop.trans bh.symm)
  have wq := other_corners_shared (link _ jzb J.rim.zBlack jzHi)
    J.aDrop.yOther waOut jzq J.aDrop.ne.symm
  have wg : w ∉ g.val := by
    intro wg
    obtain ⟨e,we,sidesEq⟩ := incident_dual_edge wg wb F.bIn.ne.symm
    have same := sides_injective (sidesEq.trans F.bIn.sidesEq.symm)
    have xu : F.rim.x ≠ F.rim.u := fun eq => by rw [eq,F.rim.uWhite] at xBlack; contradiction
    have ends := F.bIn.only_ends xu (same ▸ we)
    rcases ends with eq|eq
    · rw [eq,xBlack] at wWhite
      contradiction
    · have lo := F.rim.uLow
      rw [eq,bh,←gh] at wHi
      omega
  have fwa := other_corners_shared (link _ F.bIn.xOther xBlack (by rw [bh,←gh]; exact xh))
    xg wg F.aRise.yOther F.aRise.ne
  have rise : height P r (corner F.aRise.other) = 6*(h+1) := by
    rcases FH.aRise with flat|up
    · have ban := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
        F.aRiseA F.bInB fwa wb wWhite (by rw [flat,gh,←bh]; exact wHi)
      exact (ban (flat.trans (gh.trans bh.symm))).elim
    · omega
  have aq : F.aRise.other ≠ q :=
    fun eq => (main_C_not_AB part qC).1 (eq ▸ F.aRiseA)
  obtain ⟨e,we,sideEq⟩ := incident_dual_edge fwa wq aq
  obtain ⟨v,adj,ends⟩ := incident_to_other we
  have atV : atVertex v e := ends.elim (fun p => .inr p.2) (fun p => .inl p.1)
  have each (u : Face G) (side : u ∈ sides e) : v ∈ u.val :=
    atV.elim (fun eq => eq ▸ (side_contains side).1) (fun eq => eq ▸ (side_contains side).2)
  have va := each F.aRise.other (by rw [sideEq]; simp)
  have vq := each q (by rw [sideEq]; simp)
  have black : P.part v = false := by simp [P.cross _ _ adj,wWhite]
  have vh : 6*(h+1) < height P r (center v) := by
    apply Nat.lt_of_not_ge
    intro low
    have low' : height P r (center v) < height P r (corner F.aRise.other) :=
      lt_of_le_of_ne (rise.symm ▸ low) (radial_ne P r va)
    exact (main_A_no_equal_low P r part ac bc cc ra F.aRiseA aq va vq black low') (rise.trans qh.symm)
  exact ⟨⟨rise,v,va,vq,black,vh⟩,w,wb,fwa,wq,wWhite,
    fun z zb white hi => onlyW z ((high_mem P r).mpr ⟨zb,white,hi⟩)⟩

/-- The ordinary upper slot and the following A rise share a high
centroid in the original distance. -/
theorem CStarFrame.upper_drop_reaches_following_A_rise
    {g q : Face G} (F : CStarFrame P r g A B) (J : CStarFrame P r q A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ v, ¬Critical P r (center v))
    (qC : q.val ∈ C) {h : ℕ} (gh : height P r (corner g) = 6*h) (qh : height P r (corner q) = 6*(h+1))
    (aDrop : height P r (corner J.aDrop.other) = 6*h)
    (join : J.bDrop.other = F.bIn.other) (unit : arity P r F.bIn.other = 1) :
    height P r (corner F.aRise.other) = 6*(h+1) ∧
      ∃ v ∈ F.aRise.other.val, v ∈ q.val ∧ P.part v = false ∧ 6*(h+1) < height P r (center v) :=
  (F.upper_drop_reaches_following_A_rise_with_white J part ac bc cc qa qb qc ra sq none
    qC gh qh aDrop join unit).1

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.upper_drop_reaches_following_A_rise

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.upper_drop_reaches_following_A_rise_with_white
