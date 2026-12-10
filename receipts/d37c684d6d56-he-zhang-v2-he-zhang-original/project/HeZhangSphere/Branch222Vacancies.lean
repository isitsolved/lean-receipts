import HeZhangSphere.Branch222Pair
import HeZhangSphere.Branch411Transfer

namespace HeZhang.FacialMap.Sphere.Branch222
open Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G)

theorem boundary_occupancy (f : Fin n → ℚ) (g : Face G) :
    Branch411.boundaryLoad P f g = 2 * occupancyQ P f g := by
  rw [Branch411.boundaryLoad_eq,List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp g.property)).1]
  rfl

theorem empty_at_hole (f : Fin n → ℚ) (bin : Binary P f) {g : Face G} (hole : occupancyQ P f g = 0)
    {e : Edge G} (side : left G e = g ∨ right G e = g) : load P f e = 0 := by
  classical
  let val (d : Fin n × Fin n) := if P.part d.1 then f d.2-f d.1 else f d.1-f d.2
  have vo (d : Dart G) : val d.val = load P f (undirected d) := by
    have c := P.cross _ _ (adjacent G d)
    unfold val load src dst
    simp only [edge_pair]
    unfold edge
    by_cases le : d.val.1 ≤ d.val.2 <;> cases h : P.part d.val.1 <;> simp [le,h,c]
  have nonneg (d) (hd : d ∈ (darts g.val).toFinset) : 0 ≤ val d := by
    let dart : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨g.val,List.mem_toFinset.mp g.property,List.mem_toFinset.mp hd⟩)⟩
    have eq := vo dart
    rcases bin (undirected dart) with a|a <;> rw [show val d = _ from eq,a] <;> decide
  have h := boundary_occupancy P f g
  rw [hole,mul_zero] at h
  change ((darts g.val).map val).sum = 0 at h
  have nd := (List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp g.property)
  rw [←List.sum_toFinset _ nd] at h
  have every := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp h
  rcases side with l|r
  · exact every e.val.val (List.mem_toFinset.mpr ((faceOf_eq G).mp l))
  · have z := every (reverseDart G e.val).val (List.mem_toFinset.mpr ((faceOf_eq G).mp r))
    have c := P.cross _ _ (adjacent G e.val)
    change (if P.part e.val.val.2 then f e.val.val.1 - f e.val.val.2 else f e.val.val.2 - f e.val.val.1) = 0 at z
    cases h : P.part e.val.val.1 <;> simpa [load,src,dst,c,h] using z

theorem zero_star_of_holes (f : Fin n → ℚ) (bin : Binary P f) {b : Fin n}
    (holes : ∀ g : Face G, b ∈ g.val → occupancyQ P f g = 0) (e : Edge G) (inc : atVertex b e) :
    load P f e = 0 := by
  obtain ⟨a,z⟩ := dart_ends ((faceOf_eq G (d := e.val)).mp (rfl : faceOf G _ = left G e))
  apply empty_at_hole P f bin (holes (left G e) ?_) (Or.inl rfl)
  rcases inc with h|h
  · exact h ▸ a
  · exact h ▸ z

theorem repaired_occupancy (r : Face G) {k q f} (rep : Branch411.Repaired P r k q f) (g : Face G) :
    occupancyQ P f g = Fold.arity P r g + (if g = r then 1 else 0) - (if g = q then 1 else 0) := by
  have h := rep.transfers P r g
  rw [boundary_occupancy,boundary_occupancy,show occupancyQ P (Branch411.initial P r) g = _ from initial_occ P r g] at h
  split_ifs at * <;> linarith

#print axioms empty_at_hole
#print axioms repaired_occupancy
end HeZhang.FacialMap.Sphere.Branch222
