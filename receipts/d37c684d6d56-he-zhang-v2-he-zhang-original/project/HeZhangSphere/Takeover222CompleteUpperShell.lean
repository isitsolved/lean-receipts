import HeZhangSphere.Takeover222CompleteUpperIndicator
import HeZhangSphere.Takeover222CompleteLateWhiteComponent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_black_path_to_face upper_path_lower_threshold from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private high_join selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private bandBlack above_iff from HeZhangSphere.Sprint222CommonDifferent
open private corner_interior_levels from HeZhangSphere.Takeover222CompleteUpperIndicator

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem face_height_of_high_vertex {j : ℕ} {g : Face G} {x : Fin n}
    (xg : x ∈ g.val) (high : j ≤ level P r x) : 6*j ≤ height P r (corner g) := by
  have rad := height_of_radius P r xg
  have m := height_mod P r (corner g)
  simp [phase] at m
  unfold level at high
  cases col : P.part x <;> simp [phase,col] at rad <;> omega

private theorem shell_faces_join_from_high_vertex {j : ℕ} (pos : 0 < j)
    {g h : Face G} {x : Fin n} (xg : x ∈ g.val) (xh : x ∈ h.val) (high : j ≤ level P r x) :
    Via (fun z => 6*j-2 < height P r z) (corner g) (corner h) := by
  have gh := face_height_of_high_vertex P r xg high
  have hh := face_height_of_high_vertex P r xh high
  have mod := height_mod P r (center x)
  have xh' : 6*j-2 < height P r (center x) := by unfold level at high; omega
  exact ⟨by omega,(Relation.ReflTransGen.single ⟨Spoke.out xg,by omega,xh'⟩).tail
    ⟨Spoke.back xh,xh',by omega⟩⟩

private theorem shell_regular_of_high_vertex {j : ℕ} (pos : 0 < j)
    (none : saddles P r = ∅) {g : Face G} (gh : height P r (corner g) = 6*j)
    {x : Fin n} (xg : x ∈ g.val) (xHigh : j ≤ level P r x) : arity P r g = 1 := by
  have gNot : g ≠ r := by intro eq; rw [eq,root_height] at gh; omega
  have up : arity P r g ≤ 1 := by
    by_contra h
    have ht : 2 ≤ arity P r g := Nat.succ_le_of_lt (lt_of_not_ge h)
    have bad : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    simp [none] at bad
  have low : arity P r g ≠ 0 := by
    intro zero
    have below := zero_arity_centers P r gNot zero x xg
    unfold level at xHigh
    omega
  omega

private theorem shell_old_edge_label {j : ℕ} {z : Site G} {o : Fin n}
    (lo : level P r o < j) (pos : 0 < j) (none : saddles P r = ∅)
    (s : Face G → Bool)
    (cover : ∀ x : Site G, 6*j < height P r x →
      ∃ y : Site G, Via (fun v => 6*j < height P r v) x y ∧
        (Via (fun v => 6*j-2 < height P r v) y z → y = z))
    (closed : ∀ e : Edge G, 0 < load P (layerPotential P r j) e →
      EdgeInUpperComponent P r j z e → s (left G e) = s (right G e))
    {g h : Face G} (gH : height P r (corner g) = 6*j) (hH : height P r (corner h) = 6*j)
    (routeG : Via (fun v => 6*j-2 < height P r v) (corner g) z)
    (routeH : Via (fun v => 6*j-2 < height P r v) (corner h) z)
    (gHi : ∃ x ∈ g.val, j ≤ level P r x) (hHi : ∃ x ∈ h.val, j ≤ level P r x) :
    s g = s h := by
  have supply {g : Face G} (gH : height P r (corner g) = 6*j)
      (routeG : Via (fun v => 6*j-2 < height P r v) (corner g) z)
      (gHi : ∃ x ∈ g.val, j ≤ level P r x) :
      ∃ e, g ∈ sides e ∧ 0 < load P (layerPotential P r j) e ∧ EdgeInUpperComponent P r j z e := by
    obtain ⟨x,xg,high⟩ := gHi
    have reg := shell_regular_of_high_vertex P r pos none gH xg high
    obtain ⟨e,⟨ep,et⟩,_⟩ := (regular_layer_ports P r reg gH).1
    have on : g ∈ sides e := by rw [←et]; cases col : P.part (src G e) <;> simp [tail,sides,col]
    obtain ⟨old,band⟩ := (old_layer_positive_iff P r j e).mp ep
    change oldEdgeLayer P r e = j at band
    have gPath := selected_black_path_to_face P r old (by omega : 6*j-2 < 6*oldEdgeLayer P r e) on
    have hi : 6*j < height P r (center (bandBlack P e)) := by
      have bb : atVertex (bandBlack P e) e ∧ P.part (bandBlack P e) = false := by
        have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
        cases col : P.part (src G e)
        · simp [bandBlack,atVertex,col]
        · simp [bandBlack,atVertex,col,P.cross _ _ adj]
      have atJ := selected_layer_at_black P r old bb.1 bb.2
      exact (above_iff P r).mpr (by omega)
    obtain ⟨peak,strict,pathEq⟩ := cover _ hi
    have toPeak := upper_path_lower_threshold P r (Nat.sub_le (6*j) 2) strict
    have eq := pathEq (high_join (via_symm toPeak) (high_join gPath routeG))
    exact ⟨e,on,ep,eq ▸ strict⟩
  obtain ⟨e,eg,ep,ec⟩ := supply gH routeG gHi
  obtain ⟨d,dh,dp,dc⟩ := supply hH routeH hHi
  exact upper_region_old_layer_label P r lo s closed ep dp ec dc eg dh

/-- A dual walk entering a deep sector from outside has a last shell
face on its way into that sector, incident to a high primal vertex. -/
private theorem shell_before_deep_walk {j : ℕ} (pos : 0 < j) {U : Face G → Prop}
    {a b : Face G} (path : HeZhang.FacialMap.Sphere.Inside U a b) {z : Site G}
    (outside : 6*j < height P r (corner a) → ¬Via (fun v => 6*j-2 < height P r v) (corner a) z)
    (deep : 6*j < height P r (corner b))
    (route : Via (fun v => 6*j-2 < height P r v) (corner b) z) :
    ∃ f, U f ∧ height P r (corner f) = 6*j ∧ Via (fun v => 6*j-2 < height P r v) (corner f) z ∧
      (∃ x ∈ f.val, j ≤ level P r x) ∧
      ∃ d, HeZhang.FacialMap.Sphere.Adjacent f d ∧ 6*j < height P r (corner d) := by
  induction path with
  | nil => exact (outside deep route).elim
  | @snoc f d pre adj mem ih =>
    obtain ⟨dart,ofF,ofD⟩ := adj
    have xF := (dart_ends ((faceOf_eq G).mp ofF)).1
    have xD := (dart_ends ((faceOf_eq G).mp ofD)).2
    have hiX := (corner_interior_levels P r xD).1 deep
    have xLevel : j ≤ level P r dart.val.1 := (above_iff P r).mp hiX
    have fromF := high_join (shell_faces_join_from_high_vertex P r pos xF xD xLevel) route
    by_cases fDeep : 6*j < height P r (corner f)
    · exact ih fDeep fromF
    · have fH := face_height_of_high_vertex P r xF xLevel
      exact ⟨f,pre.last,by omega,fromF,⟨_,xF,xLevel⟩,d,⟨dart,ofF,ofD⟩,deep⟩

end HeZhang.FacialMap.Sphere.Branch222
