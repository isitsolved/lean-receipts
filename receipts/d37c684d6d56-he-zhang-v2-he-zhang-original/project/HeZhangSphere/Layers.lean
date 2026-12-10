import HeZhangSphere.Lower

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

/-- After removing edge midpoints, the mesh sites are dual vertices
(original faces) and triangle centroids (original vertices). -/
inductive Site (G : Map n) where
| corner : Face G → Site G
| center : Fin n → Site G

open Site

/-- Weights are six times the triangular lengths. The centroid type of
residue two is labelled false. -/
def phase (P : Bipartition G) : Site G → Nat
| corner _ => 0
| center x => if P.part x then 4 else 2

inductive MeshStep (P : Bipartition G) : Site G → Site G → Nat → Prop
| ridge (e : Edge G) : MeshStep P (corner (left G e)) (corner (right G e)) 6
| ridgeRev (e : Edge G) : MeshStep P (corner (right G e)) (corner (left G e)) 6
| radius {f : Face G} {x} : x ∈ f.val → MeshStep P (corner f) (center x) (phase P (center x))
| radiusRev {f : Face G} {x} : x ∈ f.val → MeshStep P (center x) (corner f) (6-phase P (center x))
| across {x y} : y ∈ G.neighbors x →
    MeshStep P (center x) (center y) (if P.part x then 4 else 2)

inductive MeshPath (P : Bipartition G) (s : Site G) : Site G → Nat → Prop
| nil : MeshPath P s s 0
| step : MeshPath P s t m → MeshStep P t u k → MeshPath P s u (m+k)

theorem mesh_reaches (P : Bipartition G) (root : Face G) (s : Site G) :
    ∃ k, MeshPath P (corner root) s k := by
  have nonemptyFace (f : Face G) : ∃ x, x ∈ f.val := by
    have h := (G.facial _ (List.mem_toFinset.mp f.property)).2
    apply List.length_pos_iff_exists_mem.mp; omega
  obtain ⟨o,ho⟩ := nonemptyFace root
  have reachCenter (x) : ∃ k, MeshPath P (corner root) (center x) k := by
    have walk := G.connected [] (by simp) o x (by simp) (by simp)
    induction walk with
    | start => exact ⟨_,.step .nil (.radius ho)⟩
    | step _ adj _ ih => obtain ⟨_,path⟩ := ih; exact ⟨_,path.step (.across adj)⟩
  cases s with
  | center x => exact reachCenter x
  | corner f =>
    obtain ⟨x,hx⟩ := nonemptyFace f
    obtain ⟨_,p⟩ := reachCenter x
    exact ⟨_,p.step (.radiusRev hx)⟩

noncomputable def height (P : Bipartition G) (root : Face G) (s : Site G) : Nat :=
  @Nat.find _ (Classical.decPred _) (mesh_reaches P root s)

theorem height_path (P : Bipartition G) (r : Face G) (s) :
    MeshPath P (corner r) s (height P r s) := by
  classical
  exact Nat.find_spec (mesh_reaches P r s)

theorem height_le_step {P : Bipartition G} (r : Face G) {s t k} (edge : MeshStep P s t k) :
    height P r t ≤ height P r s + k := by
  classical
  exact Nat.find_min' (mesh_reaches P r t) ((height_path P r s).step edge)

theorem mesh_residue {P : Bipartition G} {r : Face G} {s k} (p : MeshPath P (corner r) s k) :
    k % 6 = phase P s := by
  generalize he : corner r = start at p
  induction p with
  | nil => subst start; rfl
  | step path h ih =>
    cases h with
    | ridge | ridgeRev => change _ % 6 = 0 at ih; change _ % 6 = 0; omega
    | @radius f x hx => change _ % 6 = 0 at ih; simp only [phase]; cases h : P.part x <;> simp [h,phase] <;> omega
    | @radiusRev f x hx => unfold phase at *; cases h : P.part x <;> simp [h] at * <;> omega
    | @across x y adj =>
      have cross := P.cross x y adj
      unfold phase at *
      cases h : P.part x <;> simp [h,cross] at * <;> omega

theorem height_mod (P : Bipartition G) (r : Face G) (s) : height P r s % 6 = phase P s :=
  mesh_residue (height_path P r s)

theorem centroid_gap {P : Bipartition G} (r : Face G) {x y}
    (adj : y ∈ G.neighbors x) (black : P.part x = false) :
    height P r (center y) = height P r (center x)+2 ∨
    height P r (center x) = height P r (center y)+4 := by
  have white := P.cross _ _ adj
  have h₁ := height_le_step r (MeshStep.across (P := P) adj)
  have h₂ := height_le_step r (MeshStep.across (P := P) (G.symmetric _ _ adj))
  have r₁ := height_mod P r (center x)
  have r₂ := height_mod P r (center y)
  simp [phase,white,black] at *
  omega

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.centroid_gap
