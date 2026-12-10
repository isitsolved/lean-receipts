import HeZhangSphere.Branch411DoubleCutWing
import HeZhangSphere.RimMatching

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem rim_same_part_common_neighbor {g : Face G} {x z}
    (xg : x ∈ g.val) (zg : z ∈ g.val) (xs : P.part x = true) (zs : P.part z = true) :
    ∃ m, Touch g.val x m ∧ Touch g.val z m := by
  classical
  have gm := List.mem_toFinset.mp g.property
  obtain ⟨a,b,ab,xa,xb⟩ := two_neighbors gm xg
  obtain ⟨c,d,cd,zc,zd⟩ := two_neighbors gm zg
  by_contra! miss
  have ac : a ≠ c := fun e => miss a xa (e.symm ▸ zc)
  have ad : a ≠ d := fun e => miss a xa (e.symm ▸ zd)
  have bc : b ≠ c := fun e => miss b xb (e.symm ▸ zc)
  have bd : b ≠ d := fun e => miss b xb (e.symm ▸ zd)
  let S := g.val.filter (fun v => !P.part v)
  have read {v w} (white : P.part v = true) (t : Touch g.val v w) : w ∈ S := by
    simp [S,(touch_ends t).2,P.cross _ _ (touch_adj gm t),white]
  have count := packing_length [a,b,c,d] S (by simp [ab,ac,ad,bc,bd,cd]) (by
    simp [read xs xa,read xs xb,read zs zc,read zs zd])
  have size := (List.filter_append_perm P.part g.val).length_eq
  simp only [List.length_append] at size
  change _ + S.length = _ at size
  have balance := face_whites P g
  have len := (G.facial _ gm).2
  simp only [List.length_cons,List.length_nil] at count
  omega

theorem doubleCut_gate_of_rim {R : Fin n → Bool} {g : Face G} {x y}
    (xy : Touch g.val x y) (diff : R x ≠ R y) :
    ∃ e ∈ (Seam.gateEdges G R).filter (fun e => g ∈ sides e), e.val.val = edge x y := by
  classical
  let d := dartOf G (touch_adj (List.mem_toFinset.mp g.property) xy)
  let e := undirected d
  have eq : e.val.val = edge x y := edge_pair d
  have gate : e ∈ Seam.gateEdges G R := by
    apply (Seam.gateEdges_iff e).mpr
    change R e.val.val.1 ≠ R e.val.val.2
    rw [eq]
    unfold edge
    split
    · exact diff
    · exact Ne.symm diff
  have side : g ∈ sides e := by
    apply Disk.touch_has_side
    change Touch g.val e.val.val.1 e.val.val.2
    rw [eq]
    unfold edge
    split
    · exact xy
    · exact xy.symm
  exact ⟨e,Finset.mem_filter.mpr ⟨gate,side⟩,eq⟩

/-- If two rim gates lead from distinct white exterior endpoints to
distinct high endpoints, the exterior endpoints have a common
exterior black rim neighbor. -/
theorem doubleCut_two_rim_gate_bridge {R : Fin n → Bool} {g : Face G} {x y z w}
    (width : ((Seam.gateEdges G R).filter (fun e => g ∈ sides e)).card ≤ 2)
    (xy : Touch g.val x y) (zw : Touch g.val z w)
    (xw : P.part x = true) (zw' : P.part z = true) (xz : x ≠ z) (yw : y ≠ w)
    (rx : R x = false) (ry : R y = true) (rz : R z = false) (rw : R w = true) :
    ∃ m ∈ g.val, Touch g.val x m ∧ Touch g.val z m ∧ R m = false := by
  classical
  obtain ⟨m,xm,zm⟩ := rim_same_part_common_neighbor P (touch_ends xy).1 (touch_ends zw).1 xw zw'
  refine ⟨m,(touch_ends xm).2,xm,zm,?_⟩
  cases mSide : R m
  · rfl
  have mNeX : m ≠ x := fun e => by rw [e,rx] at mSide; contradiction
  have mNeZ : m ≠ z := fun e => by rw [e,rz] at mSide; contradiction
  obtain ⟨a,ag,ea⟩ := doubleCut_gate_of_rim (R := R) xm (by simp [rx,mSide])
  obtain ⟨b,bg,eb⟩ := doubleCut_gate_of_rim (R := R) zm (by simp [rz,mSide])
  have ab : a ≠ b := by
    intro eq
    have pair := Seam.unordered_eq (ea.symm.trans ((congrArg (fun e : Edge G => e.val.val) eq).trans eb))
    rcases pair with ⟨e,_⟩|⟨e,_⟩
    · exact xz e
    · exact mNeX e.symm
  let U := (Seam.gateEdges G R).filter (fun e => g ∈ sides e)
  have sub : ({a,b} : Finset (Edge G)) ⊆ U := by
    intro d hd
    rcases (show d = a ∨ d = b by simpa using hd) with rfl|rfl
    · exact ag
    · exact bg
  have eq : ({a,b} : Finset (Edge G)) = U :=
    Finset.eq_of_subset_of_card_le sub (by simpa [ab] using width)
  have only {u v} (t : Touch g.val u v) (ru : R u = false) (rv : R v = true) : v = m := by
    obtain ⟨e,eg,es⟩ := doubleCut_gate_of_rim (R := R) t (by simp [ru,rv])
    have em : e ∈ U := eg
    rw [←eq] at em
    have samePair : edge u v = edge x m ∨ edge u v = edge z m := by
      rcases (show e = a ∨ e = b by simpa using em) with rfl|rfl
      · exact Or.inl (es.symm.trans ea)
      · exact Or.inr (es.symm.trans eb)
    rcases samePair with h|h <;> rcases Seam.unordered_eq h with ⟨_,h⟩|⟨h,_⟩
    · exact h
    · rw [h,mSide] at ru
      contradiction
    · exact h
    · rw [h,mSide] at ru
      contradiction
  exact False.elim (yw ((only xy rx ry).trans (only zw rz rw).symm))

/-- In the old three-edge arc, the two consecutive rim gates of
its middle non-root-color face have the same high black endpoint. -/
theorem doubleCut_wing_same_high {A : List (List (Fin n))} (ac : CoversOnce A)
    {s h} (cut : BoundaryAt s (level P r) h)
    {q p b g : Face G} (qA : q.val ∈ A) (pA : p.val ∈ A) (ne : q ≠ p)
    {u z x y w : Fin n} (fan : Fan P r p u) (arr : Arrival P r p u b z)
    (ph : height P r (corner p) = 6*h)
    (xq : x ∈ q.val) (yq : y ∉ q.val) (xz : x ≠ z)
    (xw : P.part x = true) (atX : level P r x = h) (atZ : level P r z = h)
    (xy : Touch g.val x y) (zw : Touch g.val z w)
    (yHigh : highShore P r s h y = true) (wHigh : highShore P r s h w = true)
    (width : ((Seam.gateEdges G (highShore P r s h)).filter (fun e => g ∈ sides e)).card ≤ 2) :
    y = w := by
  apply Classical.byContradiction
  intro no
  have xLow : highShore P r s h x = false := by simp [highShore,highPart,atX]
  have zLow : highShore P r s h z = false := by simp [highShore,highPart,atZ]
  have gm := List.mem_toFinset.mp g.property
  obtain ⟨m,mg,xm,zm,ml⟩ := doubleCut_two_rim_gate_bridge P width xy zw xw arr.wedge.2.1
    xz no xLow yHigh zLow wHigh
  exact doubleCut_no_low_bridge P r ac cut qA pA ne fan arr ph xq (touch_adj gm xy) yq
    (touch_adj gm xm) (touch_adj gm zm) (touch_ends xy).2 mg yHigh ml

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_two_rim_gate_bridge
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_wing_same_high
