import HeZhangSphere.Takeover330IntegerSaddleShore

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r : Face G}

/-- The matching on a shore above the low faces sends every strict
vertex below the saddle layer to a strict black vertex on that layer.
The low vertices are exactly the full ears that lie strictly on the shore. -/
theorem saddle_low_vertex_matches_on_layer {s : Face G → Bool} {h : ℕ}
    (below : ∀ g, height P r (corner g) < 6*h → s g = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    {v : Fin n} (strict : Strict s true v) (low : level P r v < h) :
    FullEar P r h v ∧
      Strict s true (M.mate v) ∧ P.part (M.mate v) = false ∧
      level P r v+1 = h ∧ level P r (M.mate v) = h := by
  have blackLevel {x : Fin n} (black : P.part x = false) (pure : Strict s true x) :
      h ≤ level P r x := by
    obtain ⟨g,xg,diff⟩ := black_has_low_corner P r black
    have gh : 6*h ≤ height P r (corner g) :=
      le_of_not_gt (fun lt => Bool.false_ne_true ((below g lt).symm.trans (pure g xg)))
    unfold level
    omega
  cases color : P.part v
  · exact (Nat.not_le_of_gt low (blackLevel color strict)).elim
  have mateBlack : P.part (M.mate v) = false := by simp [P.cross _ _ (M.adjacent v),color]
  have mateStrict := paired v strict
  have step := level_step r (M.adjacent (M.mate v)) mateBlack
  rw [M.invol] at step
  have mateAt : level P r (M.mate v) = h := by
    have ge := blackLevel mateBlack mateStrict
    rcases step with eq|eq <;> omega
  have vAt : level P r v+1 = h := by rcases step with eq|eq <;> omega
  have mod := height_mod P r (center v)
  simp [phase,color] at mod
  have vh : height P r (center v)+2 = 6*h := by unfold level at vAt; omega
  refine ⟨⟨color,vh,?_⟩,mateStrict,mateBlack,vAt,mateAt⟩
  intro g vg
  have ge : 6*h ≤ height P r (corner g) :=
    le_of_not_gt (fun lt => Bool.false_ne_true ((below g lt).symm.trans (strict g vg)))
  have rad := height_of_radius P r vg
  simp [phase,color] at rad
  omega

/-- The full ears retained by a saddle cut contribute distinct strict
black mates in the saddle layer. -/
theorem saddle_low_vertices_card_le_layer_black {s : Face G → Bool} {h : ℕ}
    (below : ∀ g, height P r (corner g) < 6*h → s g = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    (Finset.univ.filter (fun v : Fin n => Strict s true v ∧ level P r v < h)).card ≤
      (Finset.univ.filter (fun v : Fin n =>
        Strict s true v ∧ P.part v = false ∧ level P r v = h)).card := by
  classical
  let mate : Fin n ↪ Fin n :=
    ⟨M.mate,fun x y eq => by simpa only [M.invol] using congrArg M.mate eq⟩
  rw [← Finset.card_map mate]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨_,pure,low⟩ := Finset.mem_filter.mp hw
  obtain ⟨_,strict,black,_,lev⟩ := saddle_low_vertex_matches_on_layer below M paired pure low
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,strict,black,lev⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_low_vertex_matches_on_layer
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_low_vertices_card_le_layer_black
