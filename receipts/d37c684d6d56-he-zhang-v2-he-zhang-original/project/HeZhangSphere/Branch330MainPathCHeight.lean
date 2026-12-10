import HeZhangSphere.Branch330MainPathCFrame

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

private theorem side_height_of_white_high (P : Bipartition G) (r : Face G)
    {a b : Face G} {x : Fin n} (xa : x ∈ a.val) (xb : x ∈ b.val)
    (white : P.part x = true) (hi : height P r (corner a) < height P r (center x)) :
    height P r (corner b) = height P r (corner a) ∨
      height P r (corner b) = height P r (corner a)+6 := by
  have ar := height_of_radius P r xa
  have br := height_of_radius P r xb
  simp [phase,white] at ar br
  omega

private theorem side_height_of_black_low (P : Bipartition G) (r : Face G)
    {a b : Face G} {x : Fin n} (xa : x ∈ a.val) (xb : x ∈ b.val)
    (black : P.part x = false) (lo : height P r (center x) < height P r (corner a)) :
    height P r (corner b) = height P r (corner a) ∨
      height P r (corner b)+6 = height P r (corner a) := by
  have ar := height_of_radius P r xa
  have br := height_of_radius P r xb
  simp [phase,black] at ar br
  omega

private theorem edge_between_hi_black_low_white {P : Bipartition G} {r g : Face G}
    {x y : Fin n} (d : RimSide g x y) (xb : P.part x = false) (yw : P.part y = true)
    (xg : x ∈ g.val) (yg : y ∈ g.val) (xHi : height P r (corner g) < height P r (center x))
    (yLo : height P r (center y) < height P r (corner g)) : selected P r d.edge := by
  have hx := height_of_radius P r xg
  have hy := height_of_radius P r yg
  have h := height_mod P r (corner g)
  simp [phase,xb,yw] at hx hy h
  exact (d.selected_iff (fun e => by rw [e,yw] at xb; contradiction) P r).mpr (by unfold level; omega)

structure CStarHeights {P : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B) : Prop where
  aRise : height P r (corner F.aRise.other) = height P r (corner g) ∨
    height P r (corner F.aRise.other) = height P r (corner g)+6
  bIn : height P r (corner F.bIn.other) = height P r (corner g)
  aDrop : height P r (corner F.aDrop.other)+6 = height P r (corner g)
  bDrop : height P r (corner F.bDrop.other) = height P r (corner g) ∨
    height P r (corner F.bDrop.other)+6 = height P r (corner g)
  aOut : height P r (corner F.aOut.other) = height P r (corner g)
  bRise : height P r (corner F.bRise.other) = height P r (corner g)+6
  bInSelected : selected P r F.bIn.edge
  aOutSelected : selected P r F.aOut.edge

/-- On the high side of a C face the B neighbor rises strictly, and on
the low side its A neighbor drops strictly. The opposite colors may
be level. Both rim ports are selected edges at the central height. -/
theorem CStarFrame.heights {P : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z) :
    CStarHeights F := by
  obtain ⟨wg,ww,wh⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,xb,xh⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,yb,yh⟩ := (high_mem P r).mp F.rim.yUp
  have ug := (touch_ends F.rim.xu).2
  have vg := (touch_ends F.rim.vy).1
  have zg := (touch_ends F.rim.uz).2
  have bj := edge_between_hi_black_low_white F.bIn xb F.rim.uWhite xg ug xh F.rim.uLow
  have ao := edge_between_hi_black_low_white F.aOut.flip yb F.rim.vWhite yg vg yh F.rim.vLow
  have level_sides {x y : Fin n} (d : RimSide g x y) (hit : selected P r d.edge) :
      height P r (corner d.other) = height P r (corner g) := by
    have on : g ∈ sides d.edge := by rw [d.sidesEq]; simp
    have alt : d.other ∈ sides d.edge := by rw [d.sidesEq]; simp
    exact (selected_at_height P r hit alt).trans (selected_at_height P r hit on).symm
  have rise := side_height_of_white_high P r wg F.bRise.yOther ww wh
  have bRise := rise.resolve_left (fun eq => saddle_free_B_no_equal_high P r part ac bc cc qa qb qc
    ra sq free F.bRise.ne.symm F.bRiseB wg F.bRise.yOther ww wh eq.symm)
  have drop := side_height_of_black_low P r zg F.aDrop.yOther F.rim.zBlack F.rim.zLow
  have alo : height P r (center F.rim.z) < height P r (corner g) := F.rim.zLow
  have aDrop := drop.resolve_left (fun eq =>
    main_A_no_equal_low P r part ac bc cc ra F.aDropA F.aDrop.ne F.aDrop.yOther zg
      F.rim.zBlack (eq.symm ▸ alo) eq)
  exact ⟨side_height_of_white_high P r wg F.aRise.xOther ww wh,level_sides F.bIn bj,
    aDrop,side_height_of_black_low P r zg F.bDrop.xOther F.rim.zBlack F.rim.zLow,
    level_sides F.aOut ao,bRise,bj,ao⟩

theorem CStarFrame.oriented_ports {P Q : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B)
    (part : (A ++ B ++ C).Perm G.faces) (gC : g.val ∈ C)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1) :
    (tail Q F.bIn.edge = F.bIn.other ∧ head Q F.bIn.edge = g) ∧
      (tail Q F.aOut.edge = g ∧ head Q F.aOut.edge = F.aOut.other) := by
  have gc := (main_class_C_iff part).mpr gC
  have bc := main_class_B part F.bInB
  have ac := (main_class_A_iff (B := B)).mpr F.aOutA
  have bo : sides F.bIn.edge = {F.bIn.other,g} := F.bIn.sidesEq.trans (Finset.pair_comm _ _)
  exact ⟨main_oriented_edge Q step bo bc (by simpa using gc),
    main_oriented_edge Q step F.aOut.sidesEq gc (by
      have z : (2 : ZMod 3)+1 = 0 := by decide
      rw [z]; exact ac)⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.heights
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.oriented_ports
