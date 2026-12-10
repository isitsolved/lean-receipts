import HeZhangSphere.FoldTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Undirected connectivity restricted to the indicated mesh sites.
All three types of step have a reverse, with a possibly different length. -/
def InRegion (region : Site G → Prop) (x y : Site G) : Prop :=
  region x ∧ Relation.ReflTransGen
    (fun u v => (∃ l, MeshStep P u v l) ∧ region u ∧ region v) x y

private theorem step_pos {x y w} (step : MeshStep P x y w) : 0 < w := by
  cases step with
  | ridge | ridgeRev => decide
  | @radius f x m | @radiusRev f x m => cases h : P.part x <;> simp [phase,h]
  | @across x y adj => cases h : P.part x <;> simp [h]

private theorem reverse_step {x y w} (step : MeshStep P x y w) : ∃ l, MeshStep P y x l := by
  cases step with
  | ridge e => exact ⟨_,.ridgeRev e⟩
  | ridgeRev e => exact ⟨_,.ridge e⟩
  | radius h => exact ⟨_,.radiusRev h⟩
  | radiusRev h => exact ⟨_,.radius h⟩
  | across h => exact ⟨_,.across (G.symmetric _ _ h)⟩

theorem region_symm {D x y} (h : InRegion P D x y) : InRegion P D y x := by
  obtain ⟨root,path⟩ := h
  induction path with
  | refl => exact ⟨root,.refl⟩
  | tail prev last ih =>
    obtain ⟨⟨_,step⟩,_,last⟩ := last
    exact ⟨last,(Relation.ReflTransGen.single ⟨reverse_step P step,last,ih.1⟩).trans ih.2⟩

theorem region_mono {D E : Site G → Prop} (sub : ∀ v, D v → E v) {x y}
    (h : InRegion P D x y) : InRegion P E x y := by
  refine ⟨sub _ h.1,h.2.mono ?_⟩
  intro a b h
  exact ⟨h.1,sub _ h.2.1,sub _ h.2.2⟩

/-- Every occupied strict sublevel of the actual point-source distance is
connected. Each prefix of a path of length less than H also has length < H. -/
theorem low_connected {H : ℕ} {x y : Site G} (hx : height P r x < H) (hy : height P r y < H) :
    InRegion P (fun s => height P r s < H) x y := by
  classical
  have route {v k} (path : MeshPath P (corner r) v k) (low : k < H) :
      InRegion P (fun s => height P r s < H) (corner r) v := by
    induction path with
    | nil =>
      have le : height P r (corner r) ≤ 0 := Nat.find_min' (mesh_reaches P r _) MeshPath.nil
      exact ⟨by omega,.refl⟩
    | @step u i v j path step ih =>
      have pos := step_pos P step
      have prev := ih (by omega)
      have hu := Nat.find_min' (mesh_reaches P r u) path
      have hv := Nat.find_min' (mesh_reaches P r v) (path.step step)
      change height P r u ≤ i at hu
      change height P r v ≤ i+j at hv
      exact ⟨prev.1,prev.2.tail ⟨⟨j,step⟩,by omega,by omega⟩⟩
  have a := region_symm P (route (height_path P r x) hx)
  exact ⟨a.1,a.2.trans (route (height_path P r y) hy).2⟩

/-- If the strict upper components at H distinguish two peaks, no later
saddle can reach both by paths staying at or above its own height.
This covers distinct saddle heights even within one integer band. -/
theorem no_repeated_split {H : ℕ} {s a b : Site G}
    (later : H < height P r s)
    (split : ¬InRegion P (fun t => H < height P r t) a b)
    (arm : InRegion P (fun t => height P r s ≤ height P r t) s a) :
    ¬InRegion P (fun t => height P r s ≤ height P r t) s b := by
  intro second
  have sub : ∀ t : Site G, height P r s ≤ height P r t → H < height P r t := fun _ h => later.trans_le h
  have first := region_symm P (region_mono P sub arm)
  exact split ⟨first.1,first.2.trans (region_mono P sub second).2⟩

#print axioms low_connected
#print axioms no_repeated_split
end HeZhang.FacialMap.Sphere.Branch222
