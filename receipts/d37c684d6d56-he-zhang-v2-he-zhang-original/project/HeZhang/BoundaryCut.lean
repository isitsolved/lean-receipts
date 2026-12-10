import HeZhang.SideImbalance
import HeZhang.DiskSum

namespace HeZhang.SideImbalance

/-- A primal vertex is incident with three dual edges, one per corner pair. -/
def cutDegree (side : D → Bool) (t : Corners D) : Nat :=
  (if side t.a = side t.b then 0 else 1) +
  (if side t.b = side t.c then 0 else 1) +
  (if side t.c = side t.a then 0 else 1)

/-- A mixed triangle meets exactly two cut edges; a pure one meets none. -/
theorem triangle_cut_degree (side : D → Bool) (t : Corners D) :
    cutDegree side t = if pureSide side t true || pureSide side t false then 0 else 2 := by
  cases ha : side t.a <;> cases hb : side t.b <;> cases hc : side t.c <;>
    simp [cutDegree, pureSide, ha, hb, hc]

/-- The incidence hypothesis is the topological input: a vertex is on the
specified cycle iff one of its three incident edges crosses this dual cut. -/
theorem delete_boundary_eq (vertices : List V) (corners : V → Corners D)
    (side : D → Bool) (onCycle : V → Bool)
    (incidence : ∀ v ∈ vertices, onCycle v = true ↔ 0 < cutDegree side (corners v)) :
    vertices.filter (fun v => !onCycle v) = offBoundary vertices corners side := by
  unfold offBoundary
  apply List.filter_congr
  intro v hv
  have h := incidence v hv
  rw [triangle_cut_degree] at h
  cases h₁ : onCycle v <;> cases h₂ : (pureSide side (corners v) true || pureSide side (corners v) false) <;>
    simp_all

/-- Nonzero pure-face imbalance precludes matchability of a specified cycle
as soon as its vertices are identified by crossing-edge incidence. -/
theorem cycle_imbalance_excludes_matching (vertices : List V) (adj : V → V → Prop)
    (corners : V → Corners D) (side : D → Bool) (black onCycle : V → Bool) (s : Bool)
    (bipartite : ∀ u v, adj u v → black u ≠ black v)
    (incident : ∀ u v, adj u v → ∃ x, (corners u).has x ∧ (corners v).has x)
    (incidence : ∀ v ∈ vertices, onCycle v = true ↔ 0 < cutDegree side (corners v))
    (imbalance : sideSum (fun v => pureSide side (corners v) s) black
      (offBoundary vertices corners side) ≠ 0) :
    ¬ HasPerfectMatching adj (vertices.filter (fun v => !onCycle v)) := by
  rw [delete_boundary_eq vertices corners side onCycle incidence]
  exact pure_imbalance_excludes_matching vertices adj corners side black s bipartite incident imbalance

/-- Branch-level certificate: a disk decomposition and a bound on all
remaining pure faces suffice to exclude the matching of the cycle exterior. -/
theorem disk_certificate_excludes_matching (vertices : List V) (adj : V → V → Prop)
    (corners : V → Corners D) (side : D → Bool) (black onCycle : V → Bool) (s : Bool)
    (bipartite : ∀ u v, adj u v → black u ≠ black v)
    (incident : ∀ u v, adj u v → ∃ x, (corners u).has x ∧ (corners v).has x)
    (incidence : ∀ v ∈ vertices, onCycle v = true ↔ 0 < cutDegree side (corners v))
    (faces interiors : List Int) (n : Nat) (correction : Int)
    (disk : (DiskSum.faceIncidences faces).Perm
      (DiskSum.interiorIncidences interiors ++ List.replicate n 1))
    (accounting : sideSum (fun v => pureSide side (corners v) s) black
      (offBoundary vertices corners side) = faces.sum + correction)
    (loss : -(n : Int) < 3 * correction) :
    ¬ HasPerfectMatching adj (vertices.filter (fun v => !onCycle v)) := by
  apply cycle_imbalance_excludes_matching vertices adj corners side black onCycle s
    bipartite incident incidence
  rw [accounting]
  have h := DiskSum.corrected_sum_pos faces interiors n correction disk loss
  omega

end HeZhang.SideImbalance

#print axioms HeZhang.SideImbalance.triangle_cut_degree
#print axioms HeZhang.SideImbalance.delete_boundary_eq
#print axioms HeZhang.SideImbalance.cycle_imbalance_excludes_matching

#print axioms HeZhang.SideImbalance.disk_certificate_excludes_matching
