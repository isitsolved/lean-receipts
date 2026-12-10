import HeZhangSphere.Branch330MainPathCHeight

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

/-- A primal vertex contributes to the high charge precisely when all
three of its incident corners lie on the high shore. -/
noncomputable def highChargeAt (P : Bipartition G) (s : Face G → Bool) (v : Fin n) : ℤ := by
  classical
  exact if Strict s true v then (if P.part v then 1 else -1) else 0

noncomputable def faceHighCharge (P : Bipartition G) (s : Face G → Bool) (f : List (Fin n)) : ℤ :=
  (f.map (highChargeAt P s)).sum

/-- The C list partitions the primal vertices, so its hexagons apportion
the full high-side charge without multiplicities. -/
theorem high_charge_by_class (P : Bipartition G) (s : Face G → Bool)
    {C : List (List (Fin n))} (cc : CoversOnce C) :
    charge P s true = (C.map (faceHighCharge P s)).sum := by
  classical
  have sum_flat (L : List (List (Fin n))) :
      (L.flatten.map (highChargeAt P s)).sum = (L.map (faceHighCharge P s)).sum := by
    induction L with
    | nil => simp
    | cons head tail ih =>
      simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      rfl
  rw [←sum_flat,(cc.map (highChargeAt P s)).sum_eq]
  have full : (List.finRange n).toFinset = Finset.univ := by ext v; simp
  have nd : (List.finRange n).Nodup := List.nodup_finRange n
  unfold charge
  rw [←full,List.sum_toFinset _ nd]
  rfl

def shoreMark (s : Face G → Bool) (g : Face G) : ℤ := if s g then 1 else 0

private theorem shoreMark_one {s : Face G → Bool} {g : Face G} (h : s g = true) :
    shoreMark s g = 1 := by simp [shoreMark,h]

private theorem shoreMark_zero {s : Face G → Bool} {g : Face G} (h : s g = false) :
    shoreMark s g = 0 := by simp [shoreMark,h]

private theorem strict_of_triangle {g a b : Face G} {x : Fin n}
    (xg : x ∈ g.val) (xa : x ∈ a.val) (xb : x ∈ b.val)
    (ga : g ≠ a) (gb : g ≠ b) (ab : a ≠ b) (s : Face G → Bool) :
    Strict s true x ↔ s g = true ∧ s a = true ∧ s b = true := by
  refine ⟨fun h => ⟨h g xg,h a xa,h b xb⟩,?_⟩
  rintro ⟨hg,ha,hb⟩ t xt
  rcases triangle_faces xg xa xb ga gb ab xt with rfl|rfl|rfl <;> assumption

private theorem highChargeAt_triangle (P : Bipartition G) (s : Face G → Bool)
    {g a b : Face G} {x : Fin n} (xg : x ∈ g.val) (xa : x ∈ a.val) (xb : x ∈ b.val)
    (ga : g ≠ a) (gb : g ≠ b) (ab : a ≠ b) :
    highChargeAt P s x = (if P.part x then 1 else -1) * shoreMark s g * shoreMark s a * shoreMark s b := by
  classical
  unfold highChargeAt shoreMark
  rw [strict_of_triangle xg xa xb ga gb ab]
  cases gs : s g <;> cases as : s a <;> cases bs : s b <;> simp [gs,as,bs]

/-- The six sectors of a C face give its exact signed contribution
using the membership of its six labeled outer faces. -/
theorem CStarFrame.charge_formula {P : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) (part : (A ++ B ++ C).Perm G.faces)
    (s : Face G → Bool) :
    faceHighCharge P s g.val = shoreMark s g *
      (shoreMark s F.aRise.other * shoreMark s F.bRise.other -
        shoreMark s F.aRise.other * shoreMark s F.bIn.other +
        shoreMark s F.aDrop.other * shoreMark s F.bIn.other -
        shoreMark s F.aDrop.other * shoreMark s F.bDrop.other +
        shoreMark s F.aOut.other * shoreMark s F.bDrop.other -
        shoreMark s F.aOut.other * shoreMark s F.bRise.other) := by
  classical
  obtain ⟨wg,ww,_⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,xb,_⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,yb,_⟩ := (high_mem P r).mp F.rim.yUp
  have ug := (touch_ends F.rim.xu).2
  have zg := (touch_ends F.rim.uz).2
  have vg := (touch_ends F.rim.vy).1
  have facene {a b : Face G} (ha : a.val ∈ A) (hb : b.val ∈ B) : a ≠ b :=
    fun e => main_A_not_B part ha (e.symm ▸ hb)
  have w := highChargeAt_triangle P s wg F.aRise.xOther F.bRise.yOther
    F.aRise.ne.symm F.bRise.ne.symm (facene F.aRiseA F.bRiseB)
  have x := highChargeAt_triangle P s xg F.aRise.yOther F.bIn.xOther
    F.aRise.ne.symm F.bIn.ne.symm (facene F.aRiseA F.bInB)
  have u := highChargeAt_triangle P s ug F.aDrop.xOther F.bIn.yOther
    F.aDrop.ne.symm F.bIn.ne.symm (facene F.aDropA F.bInB)
  have z := highChargeAt_triangle P s zg F.aDrop.yOther F.bDrop.xOther
    F.aDrop.ne.symm F.bDrop.ne.symm (facene F.aDropA F.bDropB)
  have v := highChargeAt_triangle P s vg F.aOut.xOther F.bDrop.yOther
    F.aOut.ne.symm F.bDrop.ne.symm (facene F.aOutA F.bDropB)
  have y := highChargeAt_triangle P s yg F.aOut.yOther F.bRise.xOther
    F.aOut.ne.symm F.bRise.ne.symm (facene F.aOutA F.bRiseB)
  unfold faceHighCharge
  rw [←(F.rim.face.map (highChargeAt P s)).sum_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,w,x,u,z,v,y,
    ww,xb,yb,F.rim.uWhite,F.rim.vWhite,F.rim.zBlack,if_true,if_false,Bool.false_eq_true]
  ring

/-- Only stars of the cutoff height or one layer above it can contribute.
This applies to any choice of the faces at the exact cutoff height. -/
theorem CStarFrame.charge_cases {P : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) (H : CStarHeights F) (part : (A ++ B ++ C).Perm G.faces)
    (s : Face G → Bool) (h : ℕ)
    (above : ∀ f : Face G, 6*h < height P r (corner f) → s f = true)
    (below : ∀ f : Face G, height P r (corner f) < 6*h → s f = false) :
    faceHighCharge P s g.val =
      if height P r (corner g) = 6*h then shoreMark s g *
        (shoreMark s F.aRise.other * (1-shoreMark s F.bIn.other) -
         shoreMark s F.aOut.other * (1-shoreMark s F.bDrop.other))
      else if height P r (corner g) = 6*(h+1) then
        -((1-shoreMark s F.aDrop.other)*(1-shoreMark s F.bDrop.other))
      else 0 := by
  rw [F.charge_formula part]
  have hm := height_mod P r (corner g)
  simp [phase] at hm
  by_cases eq : height P r (corner g) = 6*h
  · have alo := below _ (by have := H.aDrop; omega : height P r (corner F.aDrop.other) < 6*h)
    have bhi := above _ (by have := H.bRise; omega : 6*h < height P r (corner F.bRise.other))
    rw [shoreMark_zero alo,shoreMark_one bhi,if_pos eq]
    ring
  · rw [if_neg eq]
    by_cases plus : height P r (corner g) = 6*(h+1)
    · have sg := above _ (by omega : 6*h < height P r (corner g))
      have ahi := above _ (by rcases H.aRise with e|e <;> omega : 6*h < height P r (corner F.aRise.other))
      have bhi := above _ (by have := H.bRise; omega : 6*h < height P r (corner F.bRise.other))
      have bi := above _ (by have := H.bIn; omega : 6*h < height P r (corner F.bIn.other))
      have ao := above _ (by have := H.aOut; omega : 6*h < height P r (corner F.aOut.other))
      rw [shoreMark_one sg,shoreMark_one ahi,shoreMark_one bhi,shoreMark_one bi,shoreMark_one ao,if_pos plus]
      ring
    · rw [if_neg plus]
      rcases lt_or_gt_of_ne eq with lo|hi
      · simp [shoreMark,below _ lo]
      · have high : 6*(h+1) < height P r (corner g) := by omega
        have sg := above _ hi
        have ar := above _ (by rcases H.aRise with e|e <;> omega : 6*h < height P r (corner F.aRise.other))
        have bi := above _ (by have := H.bIn; omega : 6*h < height P r (corner F.bIn.other))
        have ad := above _ (by have := H.aDrop; omega : 6*h < height P r (corner F.aDrop.other))
        have bd := above _ (by rcases H.bDrop with e|e <;> omega : 6*h < height P r (corner F.bDrop.other))
        have ao := above _ (by have := H.aOut; omega : 6*h < height P r (corner F.aOut.other))
        have br := above _ (by have := H.bRise; omega : 6*h < height P r (corner F.bRise.other))
        simp [shoreMark,sg,ar,bi,ad,bd,ao,br]

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.high_charge_by_class
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.charge_formula
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.charge_cases
