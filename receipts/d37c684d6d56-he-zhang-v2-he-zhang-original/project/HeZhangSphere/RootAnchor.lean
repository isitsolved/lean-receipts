import HeZhangSphere.DiskBalance

namespace HeZhang.FacialMap.Sphere
open Site
variable {n : Nat} {G : Map n}

private theorem zero_path {P : Bipartition G} {r : Face G} {s k}
    (path : MeshPath P (corner r) s k) (zero : k = 0) : s = corner r := by
  generalize eq : corner r = start at path
  cases path with
  | nil => rfl
  | step p st =>
    cases st with
    | ridge | ridgeRev => omega
    | @radius f x hx | @radiusRev f x hx =>
      unfold phase at zero; cases h : P.part x <;> simp [h] at zero
    | @across x y adj => cases h : P.part x <;> simp [h] at zero

theorem root_height (P : Bipartition G) (r : Face G) : height P r (corner r) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (mesh_reaches P r _) MeshPath.nil)

theorem incident_height {P : Bipartition G} {r : Face G} {x} (hx : x ∈ r.val) :
    height P r (center x) = phase P (center x) := by
  have le := height_le_step r (MeshStep.radius (P := P) hx)
  rw [root_height] at le
  have := height_mod P r (center x)
  cases hb : P.part x <;> simp [phase,hb] at * <;> omega

private theorem first_black {P : Bipartition G} {r : Face G} {x}
    (black : P.part x = false) (small : height P r (center x) = 2) : x ∈ r.val := by
  have path := height_path P r (center x)
  generalize hk : height P r (center x) = k at path
  generalize stop : center x = dest at path
  cases path with
  | nil => cases stop
  | @step t m u k p step =>
    have two : m+k = 2 := hk.symm.trans small
    cases step with
    | ridge | ridgeRev | radiusRev => cases stop
    | @radius f z mem =>
      cases stop
      simp [phase,black] at two
      have eq := zero_path p (by omega)
      cases eq
      exact mem
    | @across z y adj =>
      cases stop
      have cross := P.cross z x adj
      rw [black] at cross
      cases hz : P.part z <;> simp [hz] at two cross

def atVertex (x : Fin n) (e : Edge G) := src G e = x ∨ dst G e = x

private theorem incident_ends {r : Face G} {e : Edge G} (h : left G e = r ∨ right G e = r) :
    src G e ∈ r.val ∧ dst G e ∈ r.val := by
  rcases h with rfl|rfl
  · exact dart_ends ((faceOf_eq G (d := e.val)).mp rfl)
  · exact (dart_ends ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)).symm

theorem root_missed (P : Bipartition G) (r : Face G) (e : Edge G)
    (hr : left G e = r ∨ right G e = r) : ¬selected P r e := by
  obtain ⟨hu,hv⟩ := incident_ends hr
  have hu' := incident_height (P := P) hu
  have hv' := incident_height (P := P) hv
  unfold selected level
  rw [hu',hv']
  simp only [phase]; split <;> split <;> decide

/-- A white root vertex and any neighbour outside the root give a selected
base edge. This uses the exact length-two paths, not an assumed layer chart. -/
theorem anchor_base {P : Bipartition G} {r : Face G} {x y}
    (white : P.part x = true) (hx : x ∈ r.val) (adj : y ∈ G.neighbors x)
    (outside : y ∉ r.val) : level P r y = level P r x + 1 := by
  have black : P.part y = false := by simp [P.cross _ _ adj,white]
  have old := incident_height (P := P) hx
  have res := height_mod P r (center y)
  simp [phase,white,black] at old res
  have opts := level_step r (G.symmetric _ _ adj) black
  rcases opts with eq|eq
  · unfold level at eq
    exact False.elim (outside (first_black black (by omega)))
  · exact eq

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.anchor_base
