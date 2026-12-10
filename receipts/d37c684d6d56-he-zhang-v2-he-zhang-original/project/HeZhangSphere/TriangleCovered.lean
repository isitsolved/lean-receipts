import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.TriangleRoot
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- If the unmodified triangle-source support already meets every face,
a failure of forcing produces a nontrivial three-edge cut of the
original graph. Those maps have a separate exact construction. -/
theorem three_cut_of_covered_failure (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (cover : ∀ f : Face G, ∃ e ∈ support P o, f ∈ sides e)
    (failure : ¬forcing G (primalEdges G (support P o))) :
    ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x) := by
  classical
  obtain ⟨s,k,a,oa,root,⟨f,hf⟩,cut,zero⟩ := frame_of_failure P o white failure
  let R := highPart (band P o) s (!s a) k
  have reach {g : Face G} (opp : s g = !s a) : ∃ v ∈ g.val, R v = true := by
    obtain ⟨e,sel,side⟩ := cover g
    obtain ⟨ug,vg⟩ := side_contains side
    have low {v : Fin n} (vIn : v ∈ g.val) : k ≤ band P o v ∧ v ≠ o := by
      constructor
      · apply le_of_not_gt; intro lt
        have bad := (low_center P o cut root lt g vIn).symm.trans opp
        cases c : s a <;> simp [c] at bad
      · intro vo
        have bad := (root g (vo ▸ vIn)).symm.trans opp
        cases c : s a <;> simp [c] at bad
    obtain ⟨lu,nu⟩ := low ug
    obtain ⟨lv,nv⟩ := low vg
    have pos := (Finset.mem_filter.mp sel).2
    rw [unit_load P o white] at pos
    have diff : band P o (src G e) ≠ band P o (dst G e) := by
      intro eq
      have same : triangleLevel P o (src G e) = triangleLevel P o (dst G e) := by
        simpa [triangleLevel,nu,nv,band] using eq
      simp [same] at pos
    have inside {v : Fin n} (vIn : v ∈ g.val) (high : k < band P o v) : R v = true := by
      apply decide_eq_true
      exact ⟨high,opp ▸ strict_off_level cut high.ne' vIn⟩
    rcases lt_or_gt_of_ne diff with lt|gt
    · exact ⟨_,vg,inside vg (lt_of_le_of_lt lu lt)⟩
    · exact ⟨_,ug,inside ug (lt_of_le_of_lt lv gt)⟩
  have dont {v : Fin n} (va : v ∈ a.val) : R v = false := decide_eq_false (fun h => by
    have bad := h.2 a va
    cases c : s a <;> simp [c] at bad)
  obtain ⟨z,w,zw,tz,tw⟩ := two_neighbors (List.mem_toFinset.mp a.property) oa
  have oz : o ≠ z := fun eq => (G.simple _).2 (eq ▸ touch_adj (List.mem_toFinset.mp a.property) tz)
  have other : largeShore (fun x => !R x) :=
    ⟨o,z,by simp [dont oa],by simp [dont (Fold.touch_ends tz).2],oz⟩
  obtain ⟨v,vf,hv⟩ := reach hf
  have lower := at_least_three_crossings (G := G) R ⟨v,hv⟩ ⟨o,dont oa⟩
  have upper := balanced_boundary_three P o white oi oj ij si sj cut root (zero _)
  have three : boundaryLength (G := G) R = 3 := le_antisymm upper lower
  refine ⟨R,three,?_,other⟩
  apply Classical.byContradiction
  intro small
  have uniq {w} (hw : R w = true) : w = v := Classical.byContradiction (fun ne => small ⟨w,v,hw,hv,ne⟩)
  have strict (w) : Strict s (!s a) w ↔ w = v := by
    constructor
    · intro pure
      apply starFaces_unique (G := G)
      intro g wg
      have mem := (Finset.mem_filter.mp wg).2
      obtain ⟨u,ug,hu⟩ := reach (pure g mem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,uniq hu ▸ ug⟩
    · intro eq; exact eq ▸ (of_decide_eq_true hv).2
  have impossible := zero (!s a)
  unfold charge at impossible
  simp_rw [strict] at impossible
  cases b : P.part v <;> simp [b] at impossible

/-- The three-edge-cut construction covers all exceptions to forcing for
this local face-coverage criterion. -/
theorem feasible_of_covered_triangle (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (cover : ∀ f : Face G, ∃ e ∈ support P o, f ∈ sides e) :
    cfSize G (support P o).card ∨ cfSize G G.faces.length := by
  classical
  by_cases yes : forcing G (primalEdges G (support P o))
  · left
    let U := support P o
    refine ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simp [primalEdges,U],?_,yes⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  · obtain ⟨R,h,b,c⟩ := three_cut_of_covered_failure P o white oi oj ij si sj cover yes
    exact Or.inr (Seam.complete_of_three_cut P R h b c)

end HeZhang.FacialMap.Sphere.TriangleRoot
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.feasible_of_covered_triangle
