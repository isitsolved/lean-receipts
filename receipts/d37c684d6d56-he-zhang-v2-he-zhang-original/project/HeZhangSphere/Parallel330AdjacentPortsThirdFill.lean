import HeZhangSphere.Parallel330AdjacentPortsThird
import HeZhangSphere.Branch222Common

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- Insert the two side triangles and remove the middle triangle at a
residue-one fractional terminal. The two interior edges cancel. -/
def thirdPortPotential (f : Fin n → ℚ) (b x y : Fin n) (v : Fin n) : ℚ :=
  anchorPotential P (anchorPotential P f x) y v - if v = b then signed P v else 0

private theorem third_port_cancel_anchor (f : Fin n → ℚ) (b x y : Fin n) :
    anchorPotential P (thirdPortPotential P f b x y) b =
      anchorPotential P (anchorPotential P f x) y := by
  funext v
  simp [anchorPotential,thirdPortPotential]

theorem third_port_load (f : Fin n → ℚ) (b x y : Fin n) (e : Edge G) :
    load P (thirdPortPotential P f b x y) e =
      load P f e + (if atVertex x e then 1 else 0) + (if atVertex y e then 1 else 0) -
        (if atVertex b e then 1 else 0) := by
  have eq := congrArg (fun h => load P h e) (third_port_cancel_anchor P f b x y)
  simp only [anchor_load] at eq
  linarith

theorem third_port_occupancy (f : Fin n → ℚ) (b x y : Fin n) (g : Face G) :
    occupancyQ P (thirdPortPotential P f b x y) g =
      occupancyQ P f g + (if x ∈ g.val then 1 else 0) + (if y ∈ g.val then 1 else 0) -
        (if b ∈ g.val then 1 else 0) := by
  have eq := congrArg (fun h => occupancyQ P h g) (third_port_cancel_anchor P f b x y)
  simp only [Branch222.anchor_occupancy] at eq
  linarith

/-- The three-triangle splice is binary and adds exactly three edges.
The load-one premise concerns the escaping middle leg. The load-zero
premise concerns the four escaping side legs. -/
theorem third_port_binary_budget (f : Fin n → ℚ) (b x y : Fin n)
    (bin : Binary P f) (xy : x ≠ y) (xw : P.part x = true) (yw : P.part y = true)
    (middle : ∀ e, atVertex b e → ¬atVertex x e → ¬atVertex y e → load P f e = 1)
    (outside : ∀ e, ¬atVertex b e → (atVertex x e ∨ atVertex y e) → load P f e = 0) :
    Binary P (thirdPortPotential P f b x y) ∧
      (supp P (thirdPortPotential P f b x y)).card = (supp P f).card + 3 := by
  classical
  let F := thirdPortPotential P f b x y
  have separate (e : Edge G) (xe : atVertex x e) (ye : atVertex y e) : False := by
    have diff := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at diff
    rcases xe with s|s <;> rcases ye with t|t
    · exact xy (s.symm.trans t)
    · rw [s,t,xw,yw] at diff
      contradiction
    · rw [s,t,xw,yw] at diff
      contradiction
    · exact xy (s.symm.trans t)
  have binF : Binary P F := by
    intro e
    rw [show load P F e = _ from third_port_load P f b x y e]
    by_cases xe : atVertex x e
    · have yn : ¬atVertex y e := fun ye => separate e xe ye
      by_cases be : atVertex b e
      · simpa [xe,yn,be] using bin e
      · simp [xe,yn,be,outside e be (.inl xe)]
    by_cases ye : atVertex y e
    · by_cases be : atVertex b e
      · simpa [xe,ye,be] using bin e
      · simp [xe,ye,be,outside e be (.inr ye)]
    by_cases be : atVertex b e
    · simp [xe,ye,be,middle e be xe ye]
    · simpa [xe,ye,be] using bin e
  have mass (q : Fin n → ℚ) (hq : Binary P q) :
      (∑ e : Edge G, load P q e) = ((supp P q).card : ℚ) := by
    have per (e : Edge G) : load P q e = if 0 < load P q e then 1 else 0 := by
      rcases hq e with z|one
      · simp [z]
      · simp [one]
    calc
      (∑ e : Edge G, load P q e) = ∑ e : Edge G, if 0 < load P q e then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl (fun e _ => per e)
      _ = ((supp P q).card : ℚ) := by simp [supp,Finset.sum_boole]
  have stars (v : Fin n) : (∑ e : Edge G, if atVertex v e then (1 : ℚ) else 0) = 3 := by
    rw [Finset.sum_boole,star_size]
    norm_num
  have all := congrArg (fun h : Edge G → ℚ => ∑ e, h e) (funext (third_port_load P f b x y))
  change (∑ e : Edge G, load P F e) = ∑ e : Edge G, (load P f e +
    (if atVertex x e then 1 else 0) + (if atVertex y e then 1 else 0) -
    (if atVertex b e then 1 else 0)) at all
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    mass F binF,mass f bin,stars,stars,stars] at all
  refine ⟨binF,?_⟩
  exact_mod_cast (show ((supp P F).card : ℚ) = (supp P f).card + 3 by linarith)

/-- The side and middle star memberships in the actual graph give the
three-face occupancy change used by the residue-one splice. -/
theorem third_port_three_face_gain (f : Fin n → ℚ) {b x y : Fin n}
    {q gx gy : Face G} (bq : b ∈ q.val)
    (tx : Touch q.val b x) (ty : Touch q.val b y) (xy : x ≠ y)
    (xg : x ∈ gx.val) (yg : y ∈ gy.val) (bx : b ∉ gx.val) (by' : b ∉ gy.val) :
    ∀ g : Face G, occupancyQ P (thirdPortPotential P f b x y) g =
      occupancyQ P f g + (if g = q then 1 else 0) +
        (if g = gx then 1 else 0) + (if g = gy then 1 else 0) := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,qi⟩ := L.corners q bq
  obtain ⟨j,xj⟩ := L.neighbors x (touch_adj (List.mem_toFinset.mp q.property) tx)
  obtain ⟨k,yk⟩ := L.neighbors y (touch_adj (List.mem_toFinset.mp q.property) ty)
  have ij : i ≠ j := (L.touches i j).mp (qi.symm ▸ xj.symm ▸ tx)
  have ik : i ≠ k := (L.touches i k).mp (qi.symm ▸ yk.symm ▸ ty)
  have jk : j ≠ k := fun h => xy (xj.symm.trans ((congrArg L.nbr h).trans yk))
  let a := L.face k
  let d := L.face j
  have qa : q ≠ a := fun eq => ik (L.faces (qi.trans eq))
  have qd : q ≠ d := fun eq => ij (L.faces (qi.trans eq))
  have ad : a ≠ d := fun eq => jk (L.faces eq.symm)
  have ba : b ∈ a.val := L.incident k
  have bd : b ∈ d.val := L.incident j
  have xa : x ∈ a.val := xj ▸ (Fold.touch_ends ((L.touches k j).mpr jk.symm)).2
  have yd : y ∈ d.val := yk ▸ (Fold.touch_ends ((L.touches j k).mpr jk)).2
  have bStar (g : Face G) : b ∈ g.val ↔ g = q ∨ g = a ∨ g = d := by
    refine ⟨fun bg => ?_,?_⟩
    · obtain ⟨r,rg⟩ := L.corners g bg
      have all : r = i ∨ r = k ∨ r = j :=
        (by decide : ∀ r i k j : Fin 3, i ≠ k → i ≠ j → j ≠ k → r = i ∨ r = k ∨ r = j) r i k j ik ij jk
      rcases all with rfl|rfl|rfl
      · exact .inl (rg.symm.trans qi)
      · exact .inr (.inl rg.symm)
      · exact .inr (.inr rg.symm)
    · rintro (rfl|rfl|rfl) <;> assumption
  have qx : q ≠ gx := fun e => bx (e ▸ bq)
  have ax : a ≠ gx := fun e => bx (e ▸ ba)
  have dx : d ≠ gx := fun e => bx (e ▸ bd)
  have qy : q ≠ gy := fun e => by' (e ▸ bq)
  have ay : a ≠ gy := fun e => by' (e ▸ ba)
  have dy : d ≠ gy := fun e => by' (e ▸ bd)
  have xStar (g : Face G) : x ∈ g.val ↔ g = q ∨ g = a ∨ g = gx :=
    ⟨fun xg' => Fold.triangle_faces (Fold.touch_ends tx).2 xa xg qa qx ax xg',
      by rintro (rfl|rfl|rfl); exact (Fold.touch_ends tx).2; exact xa; exact xg⟩
  have yStar (g : Face G) : y ∈ g.val ↔ g = q ∨ g = d ∨ g = gy :=
    ⟨fun yg' => Fold.triangle_faces (Fold.touch_ends ty).2 yd yg qd qy dy yg',
      by rintro (rfl|rfl|rfl); exact (Fold.touch_ends ty).2; exact yd; exact yg⟩
  intro g
  simp only [third_port_occupancy,xStar,yStar,bStar]
  by_cases gq : g = q
  · subst g
    simp [qx,qy]
  by_cases ga : g = a
  · subst g
    simp [qa.symm,ad,ax,ay]
  by_cases gd : g = d
  · subst g
    simp [qd.symm,ad.symm,dx,dy]
  simp [gq,ga,gd]

/-- The upper ports of a residue-one terminal have the two different
colors other than the mother face color. -/
theorem third_port_colors {b x y : Fin n} {q gx gy : Face G} (bq : b ∈ q.val)
    (tx : Touch q.val b x) (ty : Touch q.val b y) (xy : x ≠ y)
    (xg : x ∈ gx.val) (yg : y ∈ gy.val) (bx : b ∉ gx.val) (by' : b ∉ gy.val)
    (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    c gx ≠ c gy ∧ c gx ≠ c q ∧ c gy ≠ c q := by
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,qi⟩ := L.corners q bq
  obtain ⟨j,xj⟩ := L.neighbors x (touch_adj (List.mem_toFinset.mp q.property) tx)
  obtain ⟨k,yk⟩ := L.neighbors y (touch_adj (List.mem_toFinset.mp q.property) ty)
  have ij : i ≠ j := (L.touches i j).mp (qi.symm ▸ xj.symm ▸ tx)
  have ik : i ≠ k := (L.touches i k).mp (qi.symm ▸ yk.symm ▸ ty)
  have jk : j ≠ k := fun h => xy (xj.symm.trans ((congrArg L.nbr h).trans yk))
  let a := L.face k
  let d := L.face j
  have ba : b ∈ a.val := L.incident k
  have bd : b ∈ d.val := L.incident j
  have xa : x ∈ a.val := xj ▸ (Fold.touch_ends ((L.touches k j).mpr jk.symm)).2
  have yd : y ∈ d.val := yk ▸ (Fold.touch_ends ((L.touches j k).mpr jk)).2
  have qa : c q ≠ c a := fun e => ik (L.faces (qi.trans (around_distinct G c proper bq ba e)))
  have qd : c q ≠ c d := fun e => ij (L.faces (qi.trans (around_distinct G c proper bq bd e)))
  have ad : c a ≠ c d := fun e => jk (L.faces (around_distinct G c proper ba bd e).symm)
  have xq : c gx ≠ c q := fun e => bx ((around_distinct G c proper xg (Fold.touch_ends tx).2 e).symm ▸ bq)
  have yq : c gy ≠ c q := fun e => by' ((around_distinct G c proper yg (Fold.touch_ends ty).2 e).symm ▸ bq)
  have xne : c gx ≠ c a := fun e => bx ((around_distinct G c proper xg xa e).symm ▸ ba)
  have yne : c gy ≠ c d := fun e => by' ((around_distinct G c proper yg yd e).symm ▸ bd)
  have unique : ∀ u v s t : ZMod 3, u ≠ s → u ≠ t → v ≠ s → v ≠ t → s ≠ t → u = v := by decide
  have xeq := unique (c gx) (c d) (c q) (c a) xq xne qd.symm ad.symm qa
  have yeq := unique (c gy) (c a) (c q) (c d) yq yne qa.symm ad qd
  exact ⟨fun e => ad (yeq.symm.trans (e.symm.trans xeq)),xq,yq⟩

#print axioms third_port_binary_budget
#print axioms third_port_three_face_gain
#print axioms third_port_colors
end HeZhang.FacialMap.Sphere.Branch330
