import HeZhangSphere.Takeover330CompleteLastLabels

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private black_end_of_selected from HeZhangSphere.Branch330MainPathCCompensation

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- At a fan the port with a given neighboring color looks into the
same upper cap as the higher contact of that color at the fan black. -/
theorem cutoff_fan_port_uses_upper_contact_of_same_color
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {peaks : IntegerPeakPair P r t A B}
    {h : ℕ} (positive : 0 < h) (th : height P r (corner t) = 6*(h+1))
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {a b q : Face G} {u : Fin n} (fan : Fan P r a u)
    (ah : height P r (corner a) = 6*h) (reg : arity P r a = 1)
    {e : Edge G} (ep : 0 < load P (layerPotential P r h) e) (sidesEq : sides e = {a,b})
    (ab : a ≠ b)
    (uq : u ∈ q.val) (qh : height P r (corner q) = height P r (corner t))
    (qt : q ≠ t) (colors : classColor A B q = classColor A B b) :
    cutoffEdgeUsesB peaks h e = true ↔ HasSaddleBContact peaks q := by
  classical
  let col := classColor (G := G) A B
  let proper := classColor_proper part ac bc cc
  have sideA : a ∈ sides e := by rw [sidesEq]; simp
  have sideB : b ∈ sides e := by rw [sidesEq]; simp
  obtain ⟨v,ve,vBlack,vh⟩ := black_end_of_selected ep sideA
  have sideAt {z : Fin n} {p : Face G} (ze : atVertex z e) (pe : p ∈ sides e) : z ∈ p.val :=
    ze.elim (fun eq => eq ▸ (side_contains pe).1) (fun eq => eq ▸ (side_contains pe).2)
  have va := sideAt ve sideA
  have vb := sideAt ve sideB
  obtain ⟨w₁,w₂,w12,uw₁,uw₂⟩ := two_neighbors (List.mem_toFinset.mp a.property) fan.2.1
  have w1a := (touch_ends uw₁).2
  have w2a := (touch_ends uw₂).2
  have u1 := touch_adj (List.mem_toFinset.mp a.property) uw₁
  have u2 := touch_adj (List.mem_toFinset.mp a.property) uw₂
  have w1White : P.part w₁ = true := by simp [P.cross _ _ u1,fan.1]
  have w2White : P.part w₂ = true := by simp [P.cross _ _ u2,fan.1]
  have w1High := fan_neighbor_high P r fan w1a u1
  have w2High := fan_neighbor_high P r fan w2a u2
  have someHigh : ∃ w, w ∈ highs P r a true :=
    ⟨w₁,(high_mem P r).mpr ⟨w1a,w1White,w1High⟩⟩
  obtain ⟨l,w,le,vl,lLow,vw,wh⟩ :=
    cutoff_black_has_lower_and_upper_rim ah reg someHigh ep sideA ve vBlack vh
  have la := (touch_ends vl).2
  have wa := (touch_ends vw).2
  have lb := sideAt le sideB
  have lWhite : P.part l = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) vl),vBlack]
  have adj := touch_adj (List.mem_toFinset.mp a.property) vw
  have white : P.part w = true := by simp [P.cross _ _ adj,vBlack]
  have uNe : u ≠ v := fun eq => by
    have uAdj : l ∈ G.neighbors u := by
      rw [eq]
      exact touch_adj (List.mem_toFinset.mp a.property) vl
    have hi := fan_neighbor_high P r fan la uAdj
    omega
  have uW : w ∈ G.neighbors u := by
    have which : w = w₁ ∨ w = w₂ := by
      apply Classical.byContradiction
      intro ne
      have ne1 : w ≠ w₁ := fun e => ne (.inl e)
      have ne2 : w ≠ w₂ := fun e => ne (.inr e)
      have nw : w ≠ l := by intro eq; rw [eq] at wh; omega
      have n1 : w₁ ≠ l := by intro eq; rw [eq] at w1High; omega
      have n2 : w₂ ≠ l := by intro eq; rw [eq] at w2High; omega
      have count := packing_length [w,w₁,w₂,l] (a.val.filter P.part)
        (by simp [ne1,ne2,nw,n1,n2,w12])
        (by simp [wa,w1a,w2a,la,white,w1White,w2White,lWhite])
      have whiteCount := face_whites P a
      have bound := (G.facial _ (List.mem_toFinset.mp a.property)).2
      simp at count
      omega
    exact which.elim (fun eq => eq.symm ▸ u1) (fun eq => eq.symm ▸ u2)
  have wb : w ∉ b.val := by
    intro wb
    have ne : w ≠ l := by intro eq; rw [eq] at wh; omega
    have touch := (Disk.two_common_touch ab ne wa wb la lb).1
    have clash := P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) touch)
    simp [white,lWhite] at clash
  obtain ⟨d,vd,wd,da⟩ : ∃ d : Face G, v ∈ d.val ∧ w ∈ d.val ∧ d ≠ a := by
    obtain ⟨d,z,dz,vd,wd,vz,wz⟩ := edge_faces adj
    by_cases eq : d = a
    · exact ⟨z,vz,wz,fun za => dz (eq.trans za.symm)⟩
    · exact ⟨d,vd,wd,eq⟩
  have db : d ≠ b := fun eq => wb (eq ▸ wd)
  have ud : u ∉ d.val := by
    intro ud
    have touch := (Disk.two_common_touch da.symm uNe fan.2.1 ud va vd).1
    have clash := P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) touch)
    simp [fan.1,vBlack] at clash
  obtain ⟨p,wp,up,pa⟩ : ∃ p : Face G, w ∈ p.val ∧ u ∈ p.val ∧ p ≠ a := by
    obtain ⟨p,z,pz,up,wp,uz,wz⟩ := edge_faces uW
    by_cases eq : p = a
    · exact ⟨z,wz,uz,fun za => pz (eq.trans za.symm)⟩
    · exact ⟨p,wp,up,eq⟩
  have pd : p ≠ d := fun eq => ud (eq ▸ up)
  have aP : col a ≠ col p := fun eq => pa ((around_distinct G col proper wa wp eq).symm)
  have aB : col a ≠ col b := fun eq => ab (around_distinct G col proper va vb eq)
  have dP : col d ≠ col p := fun eq => pd ((around_distinct G col proper wd wp eq).symm)
  have dB : col d ≠ col b := fun eq => db (around_distinct G col proper vd vb eq)
  have eqColor := (by decide : ∀ a d p b : ZMod 3, a ≠ p → a ≠ b → d ≠ p → d ≠ b →
    a ≠ d → p = b) (col a) (col d) (col p) (col b) aP aB dP dB
    (fun eq => da ((around_distinct G col proper va vd eq).symm))
  have pq := around_distinct G col proper up uq (eqColor.trans colors.symm)
  exact cutoff_port_cap_at_rim_white part ac bc cc qa qb qc ra sq saddle none positive th ah reg
    xy xW yW ve va vBlack vh vl lLow vw wh (pq ▸ wp) qh qt

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.cutoff_fan_port_uses_upper_contact_of_same_color
