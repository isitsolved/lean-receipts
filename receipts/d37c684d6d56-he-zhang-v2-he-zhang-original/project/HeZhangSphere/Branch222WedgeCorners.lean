import HeZhangSphere.FoldSaddle

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The three corners of an exposed white wedge all have the same old
height. -/
theorem wedge_level_corners {q g : Face G} {w : Fin n}
    (wedge : LowWedge P r q w) (wg : w ∈ g.val) :
    height P r (corner g) = height P r (corner q) := by
  obtain ⟨wq,white,low,high⟩ := wedge
  obtain ⟨i,ti,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp g.property) wq wg
  have black : P.part i = false :=
    by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) ti),white]
  have a := height_of_radius P r (touch_ends ti).2
  have b := height_of_radius P r (touch_ends tg).2
  have c := height_of_radius P r wg
  have d := height_of_radius P r wq
  have e := high i ti
  simp [phase,black,white] at a b c d
  omega

end HeZhang.FacialMap.Sphere.Branch222
