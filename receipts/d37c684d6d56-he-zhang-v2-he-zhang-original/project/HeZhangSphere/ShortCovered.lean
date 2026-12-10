import HeZhangSphere.SixCovered
import HeZhangSphere.Branch330Shore

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

theorem high_shore_multiple_three (P : Bipartition G) (r : Face G)
    {s k} (cut : BoundaryAt s (level P r) k) :
    3 ∣ boundaryLength (G := G) (highShore P r s k) := by
  classical
  let R := highShore P r s k
  have high (x) (hx : R x = true) : k+1 ≤ level P r x := (of_decide_eq_true hx).1
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (hy : k+1 ≤ level P r y) : R y = true := by
    obtain ⟨f,_,_,xf,yf,_,_⟩ := Fold.edge_faces adj
    have sx := (of_decide_eq_true hx).2 f xf
    have strict := strict_off_level cut (show level P r y ≠ k by omega) (f := f) yf
    exact decide_eq_true ⟨by omega,fun g yg => (strict g yg).trans sx⟩
  have sum := component_mass P r (k+1) R high closed
  let z : ℤ := ∑ x : Fin n, if R x then spin P x else 0
  change 3*z = (boundaryLength (G := G) R : ℤ) at sum
  have nz : 0 ≤ z := by omega
  have cast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg nz
  refine ⟨z.toNat,?_⟩
  change boundaryLength (G := G) R = _
  exact_mod_cast (show (boundaryLength (G := G) R : ℤ) = 3*(z.toNat : ℤ) by omega)

theorem two_touched_faces_of_shore_count {R : Fin n → Bool} {s : Face G → Bool} {side : Bool}
    (faces : ∀ q : Face G, s q = side ↔ ∃ v ∈ q.val, R v = true)
    {X : List (List (Fin n))} (count : 2 ≤ Branch330.shoreCount s side X) :
    ∃ f ∈ X, ∃ g ∈ X, f ≠ g ∧ (∃ u ∈ f, R u = true) ∧ ∃ v ∈ g, R v = true := by
  classical
  let T := Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = side)
  change 2 ≤ T.card at count
  obtain ⟨f,hf,g,hg,fg⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  exact ⟨f.val,(Finset.mem_filter.mp hf).2.1,g.val,(Finset.mem_filter.mp hg).2.1,
    fun eq => fg (Subtype.ext eq),(faces f).1 (Finset.mem_filter.mp hf).2.2,(faces g).1 (Finset.mem_filter.mp hg).2.2⟩

/-- All positive constant levels of the original square point-root
distance are excluded when each class has two faces on the matched high
side. The three-edge case is sent to the actual primal seam. -/
theorem no_balanced_original_level_of_counts (P : Bipartition G) (r : Face G)
    (sq : r.val.length = 4) {s k} (cut : BoundaryAt s (level P r) k)
    (zero : charge P s (!s r) = 0) (pos : 0 < k)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v))
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (faces : ∀ q : Face G, s q = !s r ↔ ∃ v ∈ q.val, highShore P r s k v = true)
    (manyA : 2 ≤ Branch330.shoreCount s (!s r) A) (manyB : 2 ≤ Branch330.shoreCount s (!s r) B)
    (manyC : 2 ≤ Branch330.shoreCount s (!s r) C) : False := by
  classical
  let R := highShore P r s k
  obtain ⟨fa,faA,ga,gaA,ne,⟨u,uf,ru⟩,⟨v,vg,rv⟩⟩ := two_touched_faces_of_shore_count faces manyA
  have distinct : u ≠ v := fun h => ne (common_vertex_unique (cover_separates ac) faA gaA uf (h ▸ vg))
  have outside (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    cases h : R v
    · rfl
    · have e := (faces r).2 ⟨v,vr,h⟩
      cases h' : s r <;> simp [h'] at e
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨y,z,yz,ty,tz⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  have ry := outside y (Fold.touch_ends ty).2
  have rz := outside z (Fold.touch_ends tz).2
  have lo := at_least_three_crossings (G := G) R ⟨_,ru⟩ ⟨_,ry⟩
  have hi : boundaryLength (G := G) R ≤ 6 := balanced_short_boundary P r sq cut zero
  obtain ⟨i,div⟩ := high_shore_multiple_three P r cut
  change boundaryLength (G := G) R = 3*i at div
  rcases (show boundaryLength (G := G) R = 3 ∨ boundaryLength (G := G) R = 6 by omega) with t|t
  · exact noThree ⟨R,t,⟨u,v,ru,rv,distinct⟩,⟨y,z,by simp [ry],by simp [rz],yz⟩⟩
  · apply no_covered_balanced_six P r sq cut zero pos t separate noThree part ac bc cc
    rintro _ (rfl|rfl|rfl)
    · exact two_touched_faces_of_shore_count faces manyA
    · exact two_touched_faces_of_shore_count faces manyB
    · exact two_touched_faces_of_shore_count faces manyC

/-- A high face in the root color above the next corner layer cannot
belong to the only possible square cap of a balanced six-edge level. -/
theorem no_balanced_original_level_of_tall_face (P : Bipartition G) (r : Face G)
    (sq : r.val.length = 4) {s k} (cut : BoundaryAt s (level P r) k)
    (zero : charge P s (!s r) = 0) (pos : 0 < k)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v))
    (large : largeShore (highShore P r s k))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {t : Face G} (tcol : c t = c r) (tall : 6*(k+1) < height P r (Site.corner t))
    (hit : ∃ v ∈ t.val, highShore P r s k v = true) : False := by
  classical
  let R := highShore P r s k
  have outside {v : Fin n} (vr : v ∈ r.val) : R v = false := by
    cases rv : R v
    · rfl
    · have h := (of_decide_eq_true rv).2 r vr
      cases h' : s r <;> simp [h'] at h
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨y,z,yz,ty,tz⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  have ry := outside (Fold.touch_ends ty).2
  have rz := outside (Fold.touch_ends tz).2
  obtain ⟨v,vt,rv⟩ := hit
  have lo := at_least_three_crossings (G := G) R ⟨_,rv⟩ ⟨_,ry⟩
  have hi : boundaryLength (G := G) R ≤ 6 := balanced_short_boundary P r sq cut zero
  obtain ⟨i,div⟩ := high_shore_multiple_three P r cut
  change boundaryLength (G := G) R = 3*i at div
  rcases (show boundaryLength (G := G) R = 3 ∨ boundaryLength (G := G) R = 6 by omega) with b|b
  · exact noThree ⟨R,b,large,⟨y,z,by simp [ry],by simp [rz],yz⟩⟩
  · obtain ⟨q,_,hq,inside,colors⟩ := cap_of_balanced_six P r sq cut zero pos b separate noThree
    have eq := around_distinct G c proper vt (inside _ rv) (tcol.trans (colors c proper).symm)
    rw [eq,hq] at tall
    omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.no_balanced_original_level_of_counts
#print axioms HeZhang.FacialMap.Sphere.Disk.no_balanced_original_level_of_tall_face
