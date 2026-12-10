import HeZhangSphere.LowEars

namespace HeZhang.FacialMap.Sphere.TriangleRoot
open Site
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

theorem incident : ∃ f : Face G, o ∈ f.val := by
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by rw [G.cubic]; decide : 0 < (G.neighbors o).length)
  obtain ⟨f,hf,d⟩ := dart_iff.mp hy
  exact ⟨⟨f,List.mem_toFinset.mpr hf⟩,(dart_ends d).1⟩

private theorem possible (t : Site G) : ∃ k, ∃ f : Face G, o ∈ f.val ∧ height P f t = k := by
  obtain ⟨f,hf⟩ := incident (G := G) o
  exact ⟨_,f,hf,rfl⟩

/-- Distances with the three corners of the root triangle set to zero. -/
noncomputable def dist (t : Site G) : Nat := @Nat.find _ (Classical.decPred _) (possible P o t)

theorem attains (t : Site G) : ∃ f : Face G, o ∈ f.val ∧ height P f t = dist P o t := by
  exact @Nat.find_spec _ (Classical.decPred _) (possible P o t)

theorem dist_le (t : Site G) {f : Face G} (of' : o ∈ f.val) : dist P o t ≤ height P f t := by
  exact @Nat.find_min' _ (Classical.decPred _) (possible P o t) _ ⟨f,of',rfl⟩

theorem triangle_inequality {t u w} (a : MeshStep P t u w) : dist P o u ≤ dist P o t + w := by
  obtain ⟨f,hf,h⟩ := attains P o t
  exact (dist_le P o u hf).trans (h ▸ height_le_step f a)

theorem residue (t : Site G) : dist P o t % 6 = phase P t := by
  obtain ⟨f,_,h⟩ := attains P o t
  rw [← h]
  exact height_mod P f t

theorem at_corner {f : Face G} (hf : o ∈ f.val) : dist P o (corner f) = 0 :=
  Nat.eq_zero_of_le_zero ((dist_le P o _ hf).trans (root_height P f).le)

theorem at_incident_center {x} {f : Face G} (of' : o ∈ f.val) (xf : x ∈ f.val) :
    dist P o (center x) = phase P (center x) := by
  have le := dist_le P o (center x) of'
  rw [incident_height xf] at le
  have hm := residue P o (center x)
  cases b : P.part x <;> simp [phase,b] at * <;> omega

theorem level_pair {x y : Fin n} (xy : y ∈ G.neighbors x) (black : P.part x = false) :
    dist P o (center x)/6 = dist P o (center y)/6 ∨
      dist P o (center x)/6 = dist P o (center y)/6+1 := by
  have white := P.cross _ _ xy
  have lo := triangle_inequality P o (MeshStep.across xy)
  have hi := triangle_inequality P o (MeshStep.across (G.symmetric _ _ xy))
  have hx := residue P o (center x)
  have hy := residue P o (center y)
  simp [phase,white,black] at *; omega

/-- In this normalization all exterior centroids receive an offset of one
whole level; the white root triangle is one level below its neighbors. -/
noncomputable def triangleLevel (x : Fin n) := if x = o then 0 else dist P o (center x)/6 + 1

theorem root_neighbor {x} (xo : x ∈ G.neighbors o) : triangleLevel P o x = 1 := by
  obtain ⟨f,hf,d⟩ := dart_iff.mp xo
  let g : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
  obtain ⟨og,xg⟩ := dart_ends d
  have eq := at_incident_center P o (f := g) og xg
  have ne : x ≠ o := fun e => (G.simple _).2 (e ▸ xo)
  cases b : P.part x <;> simp [triangleLevel,ne,eq,phase,b]

theorem unit_load (white : P.part o = true) (e : Edge G) :
    load P (fun x => (triangleLevel P o x : ℚ)) e = if triangleLevel P o (src G e) = triangleLevel P o (dst G e) then 0 else 1 := by
  have a := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at a
  have neigh {x y} (xy : y ∈ G.neighbors x) (black : P.part x = false) :
      triangleLevel P o x = triangleLevel P o y ∨ triangleLevel P o x = triangleLevel P o y + 1 := by
    have nx : x ≠ o := fun h => by simp [h,white] at black
    by_cases h : y = o
    · subst y
      exact Or.inr (by rw [root_neighbor P o (G.symmetric _ _ xy)]; simp [triangleLevel])
    · simpa [triangleLevel,nx,h] using level_pair P o xy black
  cases c : P.part (src G e) with
  | false => rcases neigh a c with h|h <;> simp [load,c,h]
  | true =>
    have b : P.part (dst G e) = false := by simp [P.cross _ _ a,c]
    rcases neigh (G.symmetric _ _ a) b with h|h <;> simp [load,c,h]

theorem root_edges_selected (white : P.part o = true) {e : Edge G} (inc : atVertex o e) :
    load P (fun x => (triangleLevel P o x : ℚ)) e = 1 := by
  have a := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at a
  rw [unit_load P o white]
  rcases inc with h|h
  · rw [h] at a ⊢; rw [root_neighbor P o a]; simp [triangleLevel]
  · rw [h] at a ⊢; rw [root_neighbor P o (G.symmetric _ _ a)]; simp [triangleLevel]

end HeZhang.FacialMap.Sphere.TriangleRoot
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.root_edges_selected
