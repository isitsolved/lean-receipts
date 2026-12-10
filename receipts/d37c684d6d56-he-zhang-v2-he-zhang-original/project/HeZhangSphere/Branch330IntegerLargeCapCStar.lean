import HeZhangSphere.Branch330IntegerABRise
import HeZhangSphere.Branch330MainPathCCharge

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private side_height_of_white_high side_height_of_black_low edge_between_hi_black_low_white
  from HeZhangSphere.Branch330MainPathCHeight
open private shoreMark_zero shoreMark_one from HeZhangSphere.Branch330MainPathCCharge

variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

structure IntegerCStarHeights {P : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) : Prop where
  aRise : height P r (corner F.aRise.other) = height P r (corner g) ∨
    height P r (corner F.aRise.other) = height P r (corner g) + 6
  bRise : height P r (corner F.bRise.other) = height P r (corner g) ∨
    height P r (corner F.bRise.other) = height P r (corner g) + 6
  strictRise : height P r (corner F.aRise.other) = height P r (corner g) + 6 ∨
    height P r (corner F.bRise.other) = height P r (corner g) + 6
  bIn : height P r (corner F.bIn.other) = height P r (corner g)
  aDrop : height P r (corner F.aDrop.other) + 6 = height P r (corner g)
  bDrop : height P r (corner F.bDrop.other) = height P r (corner g) ∨
    height P r (corner F.bDrop.other) + 6 = height P r (corner g)
  aOut : height P r (corner F.aOut.other) = height P r (corner g)
  bInSelected : selected P r F.bIn.edge
  aOutSelected : selected P r F.aOut.edge

/-- At least one outer face at the high white corner of an integer C star
rises. The C star's incoming and outgoing ports are selected level edges. -/
theorem CStarFrame.integer_heights
    {P : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) :
    IntegerCStarHeights F := by
  obtain ⟨wg,ww,wh⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,xb,xh⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,yb,yh⟩ := (high_mem P r).mp F.rim.yUp
  have ug := (touch_ends F.rim.xu).2
  have vg := (touch_ends F.rim.vy).1
  have zg := (touch_ends F.rim.uz).2
  have bIn := edge_between_hi_black_low_white F.bIn xb F.rim.uWhite xg ug xh F.rim.uLow
  have aOut := edge_between_hi_black_low_white F.aOut.flip yb F.rim.vWhite yg vg yh F.rim.vLow
  have levelSides {x y : Fin n} (d : RimSide g x y) (hit : selected P r d.edge) :
      height P r (corner d.other) = height P r (corner g) := by
    have on : g ∈ sides d.edge := by rw [d.sidesEq]; simp
    have off : d.other ∈ sides d.edge := by rw [d.sidesEq]; simp
    exact (selected_at_height P r hit off).trans (selected_at_height P r hit on).symm
  have aRise := side_height_of_white_high P r wg F.aRise.xOther ww wh
  have bRise := side_height_of_white_high P r wg F.bRise.yOther ww wh
  have aDrop := (side_height_of_black_low P r zg F.aDrop.yOther F.rim.zBlack F.rim.zLow).resolve_left
    (fun eq => main_A_no_equal_low P r part ac bc cc ra F.aDropA F.aDrop.ne F.aDrop.yOther zg
      F.rim.zBlack (eq.symm ▸ F.rim.zLow) eq)
  refine ⟨aRise,bRise,?_,levelSides F.bIn bIn,aDrop,
    side_height_of_black_low P r zg F.bDrop.xOther F.rim.zBlack F.rim.zLow,
    levelSides F.aOut aOut, bIn, aOut⟩
  rcases aRise with ae|ah <;> rcases bRise with be|bh
  · have unequal := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
      F.aRiseA F.bRiseB F.aRise.xOther F.bRise.yOther ww (ae.symm ▸ wh)
    exact (unequal (ae.trans be.symm)).elim
  · exact Or.inr bh
  · exact Or.inl ah
  · exact Or.inl ah


/-- The cutoff contribution depends on five outer marks. The sixth, the
dropping A corner, lies strictly below the shore. -/
theorem CStarFrame.integer_charge_at_height
    {P : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B)
    (H : IntegerCStarHeights F) (part : (A ++ B ++ C).Perm G.faces)
    (s : Face G → Bool) (h : ℕ) (gh : height P r (corner g) = 6*h)
    (below : ∀ q : Face G, height P r (corner q) < 6*h → s q = false) :
    faceHighCharge P s g.val = shoreMark s g *
      ((shoreMark s F.aRise.other - shoreMark s F.aOut.other) * shoreMark s F.bRise.other -
        shoreMark s F.aRise.other * shoreMark s F.bIn.other +
        shoreMark s F.aOut.other * shoreMark s F.bDrop.other) := by
  have drop := H.aDrop
  have excluded := below _ (by omega : height P r (corner F.aDrop.other) < 6*h)
  rw [F.charge_formula part,shoreMark_zero excluded]
  ring

/-- With both cutoff ports and the whole higher shore included, the
charge of a kept C corner is minus the deficit of its dropping B side. -/
theorem CStarFrame.integer_charge_of_included_ports
    {P : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B)
    (H : IntegerCStarHeights F) (part : (A ++ B ++ C).Perm G.faces)
    (s : Face G → Bool) (h : ℕ) (gh : height P r (corner g) = 6*h)
    (below : ∀ q : Face G, height P r (corner q) < 6*h → s q = false)
    (above : ∀ q : Face G, 6*h < height P r (corner q) → s q = true)
    (gIn : s g = true) (inB : s F.bIn.other = true) (outA : s F.aOut.other = true) :
    faceHighCharge P s g.val = shoreMark s F.bDrop.other - 1 := by
  rw [F.integer_charge_at_height H part s h gh below,
    shoreMark_one gIn,shoreMark_one inB,shoreMark_one outA]
  rcases H.strictRise with ar|br
  · rw [shoreMark_one (above _ (by omega : 6*h < height P r (corner F.aRise.other)))]
    ring
  · rw [shoreMark_one (above _ (by omega : 6*h < height P r (corner F.bRise.other)))]
    ring

/-- Above the cutoff only the first higher layer can contribute. Such
a C charge is nonpositive and detects omission of both dropping sides. -/
theorem CStarFrame.integer_charge_above_height
    {P : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B)
    (H : IntegerCStarHeights F) (part : (A ++ B ++ C).Perm G.faces)
    (s : Face G → Bool) (h : ℕ) (gh : 6*h < height P r (corner g))
    (above : ∀ q : Face G, 6*h < height P r (corner q) → s q = true) :
    faceHighCharge P s g.val = if height P r (corner g) = 6*(h+1) then
      -((1 - shoreMark s F.aDrop.other) * (1 - shoreMark s F.bDrop.other))
      else 0 := by
  have aUp : 6*h < height P r (corner F.aRise.other) := by
    rcases H.aRise with atLevel|higher <;> omega
  have bUp : 6*h < height P r (corner F.bRise.other) := by
    rcases H.bRise with atLevel|higher <;> omega
  have bIn : 6*h < height P r (corner F.bIn.other) := by have := H.bIn; omega
  have aOut : 6*h < height P r (corner F.aOut.other) := by have := H.aOut; omega
  rw [F.charge_formula part,shoreMark_one (above _ gh),shoreMark_one (above _ aUp),
    shoreMark_one (above _ bUp),shoreMark_one (above _ bIn),shoreMark_one (above _ aOut)]
  by_cases eq : height P r (corner g) = 6*(h+1)
  · rw [if_pos eq]
    ring
  · rw [if_neg eq]
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    have aDown : 6*h < height P r (corner F.aDrop.other) := by have := H.aDrop; omega
    have bDown : 6*h < height P r (corner F.bDrop.other) := by
      rcases H.bDrop with atLevel|lower <;> omega
    rw [shoreMark_one (above _ aDown),shoreMark_one (above _ bDown)]
    norm_num

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_heights
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_charge_at_height
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_charge_of_included_ports
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_charge_above_height
