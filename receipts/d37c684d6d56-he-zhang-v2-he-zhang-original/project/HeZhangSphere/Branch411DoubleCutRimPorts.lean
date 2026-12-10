import HeZhangSphere.Branch411DoubleCutBridge

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem doubleCut_rim_of_endpoints {g : Face G} {x y : Fin n} {e : Edge G}
    (touch : Touch g.val x y) (xE : atVertex x e) (yE : atVertex y e) : g ∈ sides e := by
  have ne := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp g.property) touch))
  apply Disk.touch_has_side
  rcases xE with a|a <;> rcases yE with b|b
  · exact False.elim (ne (a.symm.trans b))
  · exact a ▸ b ▸ touch
  · exact a ▸ b ▸ touch.symm
  · exact False.elim (ne (a.symm.trans b))

private theorem touch_of_rim_pair {g : Face G} {x y} {e : Edge G}
    (eq : e.val.val = edge x y) (touch : Touch g.val x y) : g ∈ sides e := by
  apply Disk.touch_has_side
  change Touch g.val e.val.val.1 e.val.val.2
  rw [eq]
  unfold edge
  split
  · exact touch
  · exact touch.symm

private theorem pair_endpoints {e : Edge G} {x y} (eq : e.val.val = edge x y) :
    atVertex x e ∧ atVertex y e := by
  change (e.val.val.1 = x ∨ e.val.val.2 = x) ∧ (e.val.val.1 = y ∨ e.val.val.2 = y)
  rw [eq]
  unfold edge
  split <;> simp

private theorem ear_gate {s h} (cut : BoundaryAt s (level P r) h)
    {q a : Face G} {v z w} (fan : Fan P r q v) (arr : Arrival P r q v a z)
    (qh : height P r (corner q) = 6*h) (as : s a = !s r)
    (zw : Touch a.val z w) :
    highShore P r s h w = true ∧ highShore P r s h z = false := by
  classical
  have adj := touch_adj (List.mem_toFinset.mp a.property) zw
  have wv : w ≠ v := fun e => arr.leftNew (e ▸ (touch_ends zw).2)
  have levels := arrival_levels P r fan arr
  have wh' := levels.2.2.2 w adj wv
  have zh : level P r z = h := by have hz := levels.2.1; rw [qh] at hz; omega
  have wh : h < level P r w := by rw [qh] at wh'; omega
  exact ⟨decide_eq_true ⟨wh,as ▸ strict_off_level cut wh.ne' (touch_ends zw).2⟩,
    by simp [highShore,highPart,zh]⟩

/-- The exceptional flank gate and the corresponding old low-ear
gate are consecutive on the actual high rim. -/
theorem doubleCut_wing_ear_join {s h} (cut : BoundaryAt s (level P r) h)
    {q a : Face G} {v z x y : Fin n} (fan : Fan P r q v) (arr : Arrival P r q v a z)
    (qh : height P r (corner q) = 6*h) (as : s a = !s r)
    (vx : Touch q.val v x) (xy : y ∈ G.neighbors x) (yq : y ∉ q.val)
    {E : Edge G} (xE : atVertex x E) (yE : atVertex y E) :
    ∃ (g : Face G) (w : Fin n) (D : Edge G),
      g ≠ q ∧ v ∈ g.val ∧ x ∈ g.val ∧ g ∈ sides E ∧ sides D = {a,g} ∧
      D ∈ Seam.gateEdges G (highShore P r s h) ∧ atVertex z D ∧ atVertex w D ∧
      Touch g.val x y ∧ Touch g.val z w ∧ Touch a.val z w ∧ highShore P r s h w = true := by
  have adj := touch_adj (List.mem_toFinset.mp q.property) vx
  obtain ⟨g,g',ne,vg,xg,vg',xg'⟩ := edge_faces adj
  have other : ∃ g : Face G, g ≠ q ∧ v ∈ g.val ∧ x ∈ g.val := by
    by_cases eq : g = q
    · exact ⟨g',fun h => ne (eq.trans h.symm),vg',xg'⟩
    · exact ⟨g,eq,vg,xg⟩
  obtain ⟨g,gq,vg,xg⟩ := other
  have gm := List.mem_toFinset.mp g.property
  have zg := other_corners_shared arr.across fan.2.1 arr.leftOld vg gq
  have yg := other_corners_shared xy (touch_ends vx).2 yq xg gq
  have xyg := Disk.facial_induced xy xg yg
  have gE := doubleCut_rim_of_endpoints xyg xE yE
  obtain ⟨w,w',ne,zw,zw'⟩ := two_neighbors gm zg
  have choose : ∃ w, Touch g.val z w ∧ w ≠ v := by
    by_cases ne' : w ≠ v
    · exact ⟨w,zw,ne'⟩
    · exact ⟨w',zw',fun eq => ne ((not_ne_iff.mp ne').trans eq.symm)⟩
  obtain ⟨w,zgw,wv⟩ := choose
  have zwa := external_touch arr.wedge.1 (G.symmetric _ _ arr.across) arr.leftNew
    (touch_adj gm zgw) wv
  obtain ⟨rw,rz⟩ := ear_gate P r cut fan arr qh as zwa
  obtain ⟨D,Dg,eq⟩ := doubleCut_gate_of_rim (R := highShore P r s h) zgw (by simp [rw,rz])
  have ga : g ≠ a := fun e => arr.leftNew (e ▸ vg)
  have aD := touch_of_rim_pair eq zwa
  obtain ⟨f,_,sidesEq⟩ := Disk.face_other_on_edge aD
  have same : g = f := (show g = a ∨ g = f by simpa [sidesEq] using (Finset.mem_filter.mp Dg).2).resolve_left ga
  obtain ⟨zD,wD⟩ := pair_endpoints eq
  exact ⟨g,w,D,gq,vg,xg,gE,by rw [sidesEq,same],(Finset.mem_filter.mp Dg).1,zD,wD,xyg,zgw,zwa,rw⟩

/-- Every gate incident to an old ray tip is one of the two gates at
its actual low white ear. This follows from the two rim incidences. -/
theorem doubleCut_ear_gate_end {s h} (cut : BoundaryAt s (level P r) h)
    {q a : Face G} {v z} (fan : Fan P r q v) (arr : Arrival P r q v a z)
    (qh : height P r (corner q) = 6*h) (as : s a = !s r)
    (width : ((Seam.gateEdges G (highShore P r s h)).filter (fun e => a ∈ sides e)).card ≤ 2)
    {D : Edge G} (Dg : D ∈ Seam.gateEdges G (highShore P r s h)) (aD : a ∈ sides D) :
    ∃ w, Touch a.val z w ∧ atVertex z D ∧ atVertex w D ∧ highShore P r s h w = true := by
  classical
  let R := highShore P r s h
  let U := (Seam.gateEdges G R).filter (fun e => a ∈ sides e)
  obtain ⟨x,y,xy,zx,zy⟩ := two_neighbors (List.mem_toFinset.mp a.property) arr.wedge.1
  obtain ⟨rx,rz⟩ := ear_gate P r cut fan arr qh as zx
  obtain ⟨ry,_⟩ := ear_gate P r cut fan arr qh as zy
  obtain ⟨X,XU,eqX⟩ := doubleCut_gate_of_rim (R := R) zx (by simp [R,rx,rz])
  obtain ⟨Y,YU,eqY⟩ := doubleCut_gate_of_rim (R := R) zy (by simp [R,ry,rz])
  have XnY : X ≠ Y := by
    intro eq
    have pair := Seam.unordered_eq (eqX.symm.trans ((congrArg (fun e : Edge G => e.val.val) eq).trans eqY))
    rcases pair with ⟨_,e⟩|⟨e,_⟩
    · exact xy e
    · exact unequal G (dartOf G (touch_adj (List.mem_toFinset.mp a.property) zy)) e
  have sub : ({X,Y} : Finset (Edge G)) ⊆ U := by
    intro d hd
    rcases (show d = X ∨ d = Y by simpa using hd) with rfl|rfl
    · exact XU
    · exact YU
  have eq : ({X,Y} : Finset (Edge G)) = U :=
    Finset.eq_of_subset_of_card_le sub (by simpa [XnY] using width)
  have DU : D ∈ U := Finset.mem_filter.mpr ⟨Dg,aD⟩
  rw [←eq] at DU
  rcases (show D = X ∨ D = Y by simpa using DU) with rfl|rfl
  · obtain ⟨zX,xX⟩ := pair_endpoints eqX
    exact ⟨x,zx,zX,xX,rx⟩
  · obtain ⟨zY,yY⟩ := pair_endpoints eqY
    exact ⟨y,zy,zY,yY,ry⟩


/-- The flank for a specified direction of travel is read directly
from the other side of a gate at the old ear. -/
theorem doubleCut_lip_side_finds_flank
    {q a g : Face G} {v z x x'} (fan : Fan P r q v) (arr : Arrival P r q v a z)
    (ga : g ≠ a) (zg : z ∈ g.val) (xx' : x ≠ x')
    (vx : Touch q.val v x) (vx' : Touch q.val v x') :
    g ≠ q ∧ ∃ w, (w = x ∨ w = x') ∧ w ∈ g.val := by
  have vg := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg ga
  have gq : g ≠ q := fun e => arr.leftOld (e ▸ zg)
  obtain ⟨w,qw,gw⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp g.property) fan.2.1 vg
  exact ⟨gq,w,Disk.two_rim_options vx vx' xx' qw,(touch_ends gw).2⟩

/-- Once the flank of an old ear is identified, its prescribed
exterior primal edge lies on the specified side. -/
theorem doubleCut_flank_gate_side {q g : Face G} {x y : Fin n} {e : Edge G}
    (gq : g ≠ q) (xq : x ∈ q.val) (xg : x ∈ g.val)
    (xy : y ∈ G.neighbors x) (yq : y ∉ q.val)
    (xE : atVertex x e) (yE : atVertex y e) :
    g ∈ sides e ∧ Touch g.val x y := by
  have yg := other_corners_shared xy xq yq xg gq
  have hit := Disk.facial_induced xy xg yg
  exact ⟨doubleCut_rim_of_endpoints hit xE yE,hit⟩

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_wing_ear_join
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_ear_gate_end

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_lip_side_finds_flank
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_flank_gate_side
