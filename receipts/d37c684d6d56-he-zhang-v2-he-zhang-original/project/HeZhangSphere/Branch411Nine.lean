import HeZhangSphere.Branch411Peak
import HeZhangSphere.Branch411Saddle

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem same_fan_port {p : Face G} (pr : p ≠ r) {u v}
    (a : Fan P r p u) (b : Fan P r p v) : u = v := by
  obtain ⟨z,zp,low⟩ := lower_incident_center P r pr
  have white : P.part z = true := by
    cases c : P.part z with
    | false => have := fan_black_high P r a z zp c; omega
    | true => rfl
  have no {j} (f : Fan P r p j) : j ∉ G.neighbors z := by
    intro zj
    have := fan_neighbor_high P r f zp (G.symmetric _ _ zj)
    omega
  exact (opposite_capacity P zp white a.2.1 b.2.1 a.1 b.1 (no a) (no b)).2

/-- Two different incoming wedges have different previous corners at
every endpoint above the first unit band. -/
theorem distinct_low_tips {q p t : Face G} {u v z w} (high : 6 < height P r (corner q))
    (old : Fan P r p u) (old' : Fan P r t v)
    (a : Arrival P r p u q z) (b : Arrival P r t v q w) (diff : z ≠ w) : p ≠ t := by
  rintro rfl
  have pr : p ≠ r := by
    intro eq; have rise := a.unitRise; rw [eq,root_height] at rise; omega
  obtain rfl := same_fan_port P r pr old old'
  exact diff (next_white_unique old.2.1 a.across b.across a.leftOld b.leftOld)

/-- The endpoint port exclusion for the small high triangle at the saddle.
For any edge out of its high center x, at most one incoming ray has its
lower tip incident to the triangle across that edge. This derives the
choice from actual incidences and the two wedges. -/
theorem one_safe_top_port {q : Face G} {z w x y : Fin n} (diff : z ≠ w)
    (wz : LowWedge P r q z) (ww : LowWedge P r q w) (late : 6 < height P r (corner q))
    (high : height P r (corner q) < height P r (center x)) (xy : y ∈ G.neighbors x) :
    ∃ p u t v, Fan P r p u ∧ Arrival P r p u q z ∧ Fan P r t v ∧ Arrival P r t v q w ∧
      p ≠ t ∧ (y ∉ p.val ∨ y ∉ t.val) := by
  obtain ⟨p,u,fan,a⟩ := low_wedge_predecessor P r wz
  obtain ⟨t,v,fan',b⟩ := low_wedge_predecessor P r ww
  have pt := distinct_low_tips P r late fan fan' a b diff
  refine ⟨p,u,t,v,fan,a,fan',b,pt,?_⟩
  obtain ⟨s,g,sg,xs,ys,xg,yg⟩ := edge_faces xy
  have outside {f : Face G} (rise : height P r (corner q) = height P r (corner f)+6) :
      x ∉ f.val := by
    intro xf
    have tri := height_le_step r (MeshStep.radius (P := P) xf)
    cases c : P.part x <;> simp [phase,c] at tri <;> omega
  by_contra! both
  obtain ⟨yp,yt⟩ := both
  have ps : p ≠ s := fun e => outside a.unitRise (e ▸ xs)
  have pg : p ≠ g := fun e => outside a.unitRise (e ▸ xg)
  rcases triangle_faces yp ys yg ps pg sg yt with e|e|e
  · exact pt e.symm
  · exact outside b.unitRise (e ▸ xs)
  · exact outside b.unitRise (e ▸ xg)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.one_safe_top_port
