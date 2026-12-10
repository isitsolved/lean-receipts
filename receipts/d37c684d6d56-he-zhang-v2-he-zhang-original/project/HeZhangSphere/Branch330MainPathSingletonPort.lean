import HeZhangSphere.Branch330MainPathCCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

/-- Two genuinely lower neighbors of a C hexagon share a positive AB port
at the black corner between them. -/
theorem CStarFrame.lower_ab_port {g : Face G} (F : CStarFrame P r g A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {h : ℕ} (lev : height P r (corner g) = 6*(h+1))
    (aLev : height P r (corner F.aDrop.other) = 6*h)
    (bLev : height P r (corner F.bDrop.other) = 6*h) :
    ∃ e : Edge G, atVertex F.rim.z e ∧ 0 < load P (layerPotential P r h) e ∧
      tail Q e = F.aDrop.other ∧ head Q e = F.bDrop.other := by
  classical
  let a := F.aDrop.other
  let b := F.bDrop.other
  let z := F.rim.z
  have ab : F.aDrop.other ≠ F.bDrop.other := fun eq =>
    main_A_not_B part F.aDropA (eq.symm ▸ F.bDropB)
  obtain ⟨e,ze,es⟩ := incident_dual_edge F.aDrop.yOther F.bDrop.xOther ab
  have as : a ∈ sides e := by rw [es]; simp [a,b]
  have bs : b ∈ sides e := by rw [es]; simp [a,b]
  have hz : h ≤ level P r z := by
    have ga := height_of_radius P r (touch_ends F.rim.uz).2
    have lo := F.rim.zLow
    simp only [phase,F.rim.zBlack,Bool.false_eq_true,if_false,lev] at ga lo
    unfold level
    change h ≤ height P r (center F.rim.z) / 6
    omega
  have lower {y : Fin n} (yw : P.part y = true) (ya : y ∈ a.val) (yb : y ∈ b.val) :
      level P r y < h := by
    have no := saddle_free_AB_no_equal_high P r part ac bc cc qa qb qc ra sq free
      F.aDropA F.bDropB ya yb yw
    have noHigh : ¬ height P r (corner a) < height P r (center y) := by
      intro hi
      exact no hi (aLev.trans bLev.symm)
    have ry := height_of_radius P r ya
    simp only [phase,yw,if_true,a,aLev] at ry
    unfold level
    change ¬ height P r (corner F.aDrop.other) < height P r (center y) at noHigh
    rw [aLev] at noHigh
    omega
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have pos : 0 < load P (layerPotential P r h) e := by
    rw [layer_load]
    rcases ze with zs|zt
    · have yw : P.part (dst G e) = true := by
        simpa [zs,F.rim.zBlack,z] using P.cross _ _ adj
      have hl := lower yw (side_contains as).2 (side_contains bs).2
      simp [show h ≤ level P r (src G e) from zs.symm ▸ hz,not_le_of_gt hl]
    · have yw : P.part (src G e) = true := by
        simpa [zt,F.rim.zBlack,z] using P.cross _ _ (G.symmetric _ _ adj)
      have hl := lower yw (side_contains as).1 (side_contains bs).1
      simp [show h ≤ level P r (dst G e) from zt.symm ▸ hz,not_le_of_gt hl]
  have aCol := (main_class_A_iff (B := B)).mpr F.aDropA
  have bCol := (main_class_B_iff part).mpr F.bDropB
  exact ⟨e,ze,pos,main_oriented_edge Q step es aCol (by simpa using bCol)⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.lower_ab_port
