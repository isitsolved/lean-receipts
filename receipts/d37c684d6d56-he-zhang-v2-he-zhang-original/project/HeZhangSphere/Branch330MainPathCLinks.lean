import HeZhangSphere.Branch330MainPathCCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

theorem main_other_endpoint {x : Fin n} {e : Edge G} (xe : atVertex x e) :
    ∃ y : Fin n, x ≠ y ∧ y ∈ G.neighbors x ∧ atVertex y e := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases xe with hx|hx
  · exact ⟨dst G e,hx ▸ unequal G e.val,hx ▸ adj,Or.inr rfl⟩
  · exact ⟨src G e,hx ▸ (unequal G e.val).symm,hx ▸ G.symmetric _ _ adj,Or.inl rfl⟩

private theorem face_at_edge {x : Fin n} {e : Edge G} (xe : atVertex x e)
    {g : Face G} (ge : g ∈ sides e) : x ∈ g.val := by
  obtain ⟨l,r⟩ := side_contains ge
  rcases xe with rfl|rfl <;> assumption

private theorem common_AB_edge (P : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) {a b : Face G} (aA : a.val ∈ A) (bB : b.val ∈ B)
    {x : Fin n} (xa : x ∈ a.val) (xb : x ∈ b.val) :
    ∃ (y : Fin n) (d : RimSide a x y), d.other = b ∧ x ≠ y ∧ y ∈ G.neighbors x := by
  have ab : a ≠ b := fun e => main_A_not_B part aA (e.symm ▸ bB)
  obtain ⟨e,xe,es⟩ := incident_dual_edge xa xb ab
  obtain ⟨y,xy,yx,ye⟩ := main_other_endpoint xe
  have yb := face_at_edge ye (by rw [es]; simp : b ∈ sides e)
  exact ⟨y,⟨e,b,ab.symm,xb,yb,xe,ye,es⟩,rfl,xy,yx⟩

/-- If A and B share a high black centroid at their common height,
the other end of their shared edge is low and this edge is selected. -/
theorem main_AB_arc_of_high_black (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {a b : Face G} (aA : a.val ∈ A) (bB : b.val ∈ B) {x : Fin n} {h : ℕ}
    (xa : x ∈ a.val) (xb : x ∈ b.val) (black : P.part x = false)
    (ah : height P r (corner a) = 6*h) (bh : height P r (corner b) = 6*h)
    (hi : height P r (corner a) < height P r (center x)) :
    MainLayerArc P Q r h a b := by
  obtain ⟨y,d,eq,xy,adj⟩ := common_AB_edge P r part aA bB xa xb
  have es : sides d.edge = {a,b} := by rw [d.sidesEq,eq]
  have ya := face_at_edge d.yEdge (by rw [es]; simp : a ∈ sides d.edge)
  have yb : y ∈ b.val := eq ▸ d.yOther
  have w : P.part y = true := by simp [P.cross _ _ adj,black]
  have yl : height P r (center y) < height P r (corner a) := by
    refine lt_of_le_of_ne (le_of_not_gt (fun hy => ?_)) (radial_ne P r ya)
    exact saddle_free_AB_no_equal_high P r part ac bc cc qa qb qc ra sq free aA bB ya yb w hy
      (ah.trans bh.symm)
  have xr := height_of_radius P r xa
  have yr := height_of_radius P r ya
  simp [phase,black,w] at xr yr
  have pos : selected P r d.edge := (d.selected_iff xy P r).mpr (by unfold level; omega)
  have ld := main_layer_of_selected P r pos (by rw [es]; simp : a ∈ sides d.edge) ah
  have cA := (main_class_A_iff (B := B)).mpr aA
  have cB := main_class_B part bB
  obtain ⟨tail,head⟩ := main_oriented_edge Q step es cA (by simpa using cB)
  exact ⟨d.edge,ld,tail,head⟩

/-- If A and B share a low white centroid at their common height,
the other end of their shared edge is high and this edge is selected. -/
theorem main_AB_arc_of_low_white (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {a b : Face G} (aA : a.val ∈ A) (bB : b.val ∈ B) {x : Fin n} {h : ℕ}
    (xa : x ∈ a.val) (xb : x ∈ b.val) (white : P.part x = true)
    (ah : height P r (corner a) = 6*h) (bh : height P r (corner b) = 6*h)
    (lo : height P r (center x) < height P r (corner a)) :
    MainLayerArc P Q r h a b := by
  obtain ⟨y,d,eq,xy,adj⟩ := common_AB_edge P r part aA bB xa xb
  have es : sides d.edge = {a,b} := by rw [d.sidesEq,eq]
  have ya := face_at_edge d.yEdge (by rw [es]; simp : a ∈ sides d.edge)
  have yb : y ∈ b.val := eq ▸ d.yOther
  have black : P.part y = false := by simp [P.cross _ _ adj,white]
  have ab : a ≠ b := fun e => main_A_not_B part aA (e.symm ▸ bB)
  have yh : height P r (corner a) < height P r (center y) := by
    refine lt_of_le_of_ne (le_of_not_gt (fun yl => ?_)) (radial_ne P r ya).symm
    exact main_A_no_equal_low P r part ac bc cc ra aA ab ya yb black yl (ah.trans bh.symm)
  have xr := height_of_radius P r xa
  have yr := height_of_radius P r ya
  simp [phase,white,black] at xr yr
  have pos : selected P r d.edge := (d.selected_iff xy P r).mpr (by unfold level; omega)
  have ld := main_layer_of_selected P r pos (by rw [es]; simp : a ∈ sides d.edge) ah
  have cA := (main_class_A_iff (B := B)).mpr aA
  have cB := main_class_B part bB
  obtain ⟨tail,head⟩ := main_oriented_edge Q step es cA (by simpa using cB)
  exact ⟨d.edge,ld,tail,head⟩

/-- A level A neighbor on the high half-rim precedes the B port.
A level B neighbor on the low half-rim follows the A port. -/
theorem CStarFrame.flat_links {P Q : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) (H : CStarHeights F)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {h : ℕ} (lev : height P r (corner g) = 6*h) :
    (height P r (corner F.aRise.other) = 6*h → MainLayerArc P Q r h F.aRise.other F.bIn.other) ∧
      (height P r (corner F.bDrop.other) = 6*h → MainLayerArc P Q r h F.aOut.other F.bDrop.other) := by
  constructor
  · intro eq
    obtain ⟨_,black,hi⟩ := (high_mem P r).mp F.rim.xUp
    exact main_AB_arc_of_high_black P Q r part ac bc cc qa qb qc ra sq free step F.aRiseA F.bInB
      F.aRise.yOther F.bIn.xOther black eq (H.bIn.trans lev) ((eq.trans lev.symm) ▸ hi)
  · intro eq
    exact main_AB_arc_of_low_white P Q r part ac bc cc ra step F.aOutA F.bDropB
      F.aOut.xOther F.bDrop.yOther F.rim.vWhite (H.aOut.trans lev) eq (H.aOut.symm ▸ F.rim.vLow)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.flat_links
