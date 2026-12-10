import HeZhangSphere.DiskRim

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

/-- Every crossing edge avoids the designated face class. -/
def avoidsClass (R : Fin n → Bool) (A : List (List (Fin n))) :=
  ∀ e ∈ gateEdges G R, (left G e).val ∉ A ∧ (right G e).val ∉ A

theorem avoided_pure {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    {f : Face G} (fa : f.val ∈ A) : f ∉ mixedFaces G R := by
  intro mixed
  obtain ⟨⟨u,v⟩,hd,ru,rv⟩ := mixed_iff_exit.mp mixed
  let d := dartOf G (dart_iff.mpr ⟨f.val,List.mem_toFinset.mp f.property,hd⟩)
  let z : Gate G R := ⟨d,mem_crossings.mpr ⟨ru,rv⟩⟩
  have hit : undirected d ∈ gateEdges G R := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have a := avoid _ hit
  have side : f ∈ sides (undirected d) := by rw [dart_sides,←(faceOf_eq G (d := d)).mpr hd]; simp
  rcases Finset.mem_insert.mp side with l|r
  · exact a.1 (l ▸ fa)
  · exact a.2 (Finset.mem_singleton.mp r ▸ fa)

theorem pure_same {R : Fin n → Bool} {f : Face G} (pure : f ∉ mixedFaces G R)
    {x y : Fin n} (hx : x ∈ f.val) (hy : y ∈ f.val) : R x = R y := by
  have union : f ∈ innerFaces G R ∪ innerFaces G (fun v => !R v) :=
    Classical.byContradiction (fun h => pure (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  rcases Finset.mem_union.mp union with h|h
  · exact ((Finset.mem_filter.mp h).2 x hx).trans ((Finset.mem_filter.mp h).2 y hy).symm
  · have eq := ((Finset.mem_filter.mp h).2 x hx).trans ((Finset.mem_filter.mp h).2 y hy).symm
    simpa using congrArg Bool.not eq

theorem closed_even (M : Perfect G) (T : Finset (Fin n)) (stay : ∀ x ∈ T, M.mate x ∈ T) :
    Even T.card := by
  let H := (GraphModel.graph G).induce (↑T : Set _)
  let m (x : ↥T) : ↥T := ⟨M.mate x,stay _ x.property⟩
  let N : H.Subgraph := {
    verts := Set.univ
    Adj x y := m x = y
    adj_sub := by rintro x _ rfl; exact M.adjacent x
    edge_vert := fun _ => Set.mem_univ _
    symm := by rintro x _ rfl; exact Subtype.ext (M.invol x) }
  have pm : N.IsPerfectMatching := SimpleGraph.Subgraph.isPerfectMatching_iff.2
    (fun x => ⟨m x,rfl,fun y hy => Eq.symm (show m x = y from hy)⟩)
  simpa using pm.even_card

private theorem pair_sector_even (R : Fin n → Bool) (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Face G} (inAB : f.val ∈ A ++ B) : Even (sectors R f) := by
  obtain ⟨M,uses,alts⟩ := color_pair_matching part ac bc cc
  apply closed_even M
  intro x hx
  obtain ⟨xf,rx⟩ := Finset.mem_filter.mp hx
  obtain ⟨d,hd,hit⟩ := alts f.val inAB x (List.mem_toFinset.mp xf)
  have back : M.mate x ∈ f.val := by
    rcases hit with ⟨_,e⟩|⟨_,e⟩
    · exact e ▸ (dart_ends hd).2
    · exact e ▸ (dart_ends hd).1
  obtain ⟨g,ga,t⟩ := (uses x).1
  let q : Face G := ⟨g,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [ga]))⟩
  obtain ⟨xg,yg⟩ := Fold.touch_ends t
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr back,
    (pure_same (avoided_pure (f := q) avoid ga) xg yg).symm.trans rx⟩

theorem even_sectors (R : Fin n → Bool) (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (f : Face G) : Even (sectors R f) := by
  rcases List.mem_append.mp (part.mem_iff.mpr (List.mem_toFinset.mp f.property)) with ab|c
  · exact pair_sector_even R avoid part ac bc cc ab
  · have swap : (A ++ C ++ B).Perm (A ++ B ++ C) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A
    exact pair_sector_even R avoid (swap.trans part) ac cc bc (List.mem_append_right A c)

theorem sector_two_or_four {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Face G} (mixed : f ∈ mixedFaces G R) : sectors R f = 2 ∨ sectors R f = 4 := by
  obtain ⟨d,hd,a,b⟩ := mixed_iff_exit.mp mixed
  obtain ⟨hx,hy⟩ := dart_ends hd
  let S := f.val.toFinset.filter (fun v => R v = true)
  have nonempty : 0 < S.card := Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,a⟩⟩
  have strict : S ⊂ f.val.toFinset := Finset.ssubset_of_subset_of_ssubset (Finset.Subset.refl _) <|
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun eq => by
      have mem : d.2 ∈ S := eq ▸ List.mem_toFinset.mpr hy
      have eq := (Finset.mem_filter.mp mem).2; simp [b] at eq⟩
  have bound := Finset.card_lt_card strict
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp f.property)).1] at bound
  have len := (G.facial _ (List.mem_toFinset.mp f.property)).2
  obtain ⟨k,hk⟩ := even_sectors R avoid part ac bc cc f
  change S.card = _ at hk
  change S.card = 2 ∨ S.card = 4
  omega

/-- On an arbitrary bicolored four-edge cut the number of strictly internal
squares equals one plus the number of four-sector rim faces. -/
theorem four_square_count (R : Fin n → Bool) (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) :
    squaresInside G R = 1 + ((mixedFaces G R).filter (fun f => sectors R f = 4)).card := by
  obtain ⟨cnt,curv⟩ := curvature_of_four R four
  have sum := Finset.sum_congr (rfl (a := mixedFaces G R)) (fun f hf =>
    show sectors R f = 2 + (if sectors R f = 4 then 2 else 0) by
      rcases sector_two_or_four avoid part ac bc cc hf with h|h <;> simp [h])
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,cnt] at sum
  simp only [smul_eq_mul] at sum
  rw [curv] at sum
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.four_square_count
