import HeZhangSphere.BondCycle
import HeZhangSphere.Branch600Link
import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere.Branch330
open Branch600
variable {n : ℕ} {G : Map n}

private theorem one_possible_gate_is_sealed (s : Face G → Bool) {x b : Fin n}
    (xb : x ≠ b)
    (legs : ∀ e : Edge G, atVertex x e → ¬atVertex b e → s (left G e) = s (right G e)) :
    ∀ e : Edge G, atVertex x e → s (left G e) = s (right G e) := by
  classical
  have one : (incidentBondEdges s x).card ≤ 1 := Finset.card_le_one.mpr (by
    intro e em d dm
    obtain ⟨_,eb,ex⟩ := Finset.mem_filter.mp em
    obtain ⟨_,db,dx⟩ := Finset.mem_filter.mp dm
    change s (left G e) ≠ s (right G e) at eb
    change s (left G d) ≠ s (right G d) at db
    have eb' : atVertex b e := Classical.byContradiction (fun no => eb (legs e ex no))
    have db' : atVertex b d := Classical.byContradiction (fun no => db (legs d dx no))
    exact primal_pair_unique xb ex eb' dx db')
  have even := even_boundary_degree s x
  have empty : incidentBondEdges s x = ∅ := Finset.card_eq_zero.mp (by omega)
  intro e ex
  apply Classical.byContradiction
  intro cross
  have found : e ∈ incidentBondEdges s x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross,ex⟩
  rw [empty] at found
  exact Finset.not_mem_empty e found

private theorem strict_of_incident_sealed (s : Face G → Bool) {x : Fin n} {q : Face G}
    (xq : x ∈ q.val)
    (sealed : ∀ e : Edge G, atVertex x e → s (left G e) = s (right G e)) : Strict s (s q) x := by
  classical
  intro g xg
  by_cases eq : g = q
  · rw [eq]
  obtain ⟨e,ex,owners⟩ := incident_dual_edge xg xq eq
  have owner (a : Face G) (ha : a ∈ sides e) : s a = s (left G e) := by
    rcases (show a = left G e ∨ a = right G e by simpa [sides] using ha) with rfl|rfl
    · rfl
    · exact (sealed e ex).symm
  exact (owner g (by simp [owners])).trans (owner q (by simp [owners])).symm

/-- At the residue-one installation, the positive non-mate legs of the
two white ports seal both stars. Every face at their shared black mate
then belongs to the same side, including the endpoints of the old removed
edge in the dual. -/
theorem adjacent_high_one_sealed_junction (s : Face G → Bool)
    {q : Face G} {b x y : Fin n} (xy : x ≠ y) (tx : Touch q.val b x) (ty : Touch q.val b y)
    (legsX : ∀ e : Edge G, atVertex x e → ¬atVertex b e → s (left G e) = s (right G e))
    (legsY : ∀ e : Edge G, atVertex y e → ¬atVertex b e → s (left G e) = s (right G e)) :
    Strict s (s q) b ∧ Strict s (s q) x ∧ Strict s (s q) y := by
  have qm := List.mem_toFinset.mp q.property
  have bx := touch_adj qm tx
  have by' := touch_adj qm ty
  have xb : x ≠ b := fun eq => (G.simple b).2 (eq ▸ bx)
  have yb : y ≠ b := fun eq => (G.simple b).2 (eq ▸ by')
  have px := strict_of_incident_sealed s (Fold.touch_ends tx).2
    (one_possible_gate_is_sealed s xb legsX)
  have py := strict_of_incident_sealed s (Fold.touch_ends ty).2
    (one_possible_gate_is_sealed s yb legsY)
  refine ⟨?_,px,py⟩
  intro g bg
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,ig⟩ := L.corners g bg
  obtain ⟨jx,jxx⟩ := L.neighbors x bx
  obtain ⟨jy,jyy⟩ := L.neighbors y by'
  by_cases h : i = jx
  · have ne : i ≠ jy := fun eq => xy (jxx.symm.trans (congrArg L.nbr (h.symm.trans eq) |>.trans jyy))
    exact py g ((ig ▸ jyy ▸ Fold.touch_ends ((L.touches i jy).mpr ne)).2)
  · exact px g ((ig ▸ jxx ▸ Fold.touch_ends ((L.touches i jx).mpr h)).2)

/-- In particular no cut edge can meet any of the three residue-one
junction vertices. -/
theorem adjacent_high_one_no_junction_gate (s : Face G → Bool)
    {q : Face G} {b x y : Fin n} (xy : x ≠ y) (tx : Touch q.val b x) (ty : Touch q.val b y)
    (legsX : ∀ e : Edge G, atVertex x e → ¬atVertex b e → s (left G e) = s (right G e))
    (legsY : ∀ e : Edge G, atVertex y e → ¬atVertex b e → s (left G e) = s (right G e))
    {e : Edge G} (cross : s (left G e) ≠ s (right G e)) :
    ¬atVertex b e ∧ ¬atVertex x e ∧ ¬atVertex y e := by
  obtain ⟨pb,px,py⟩ := adjacent_high_one_sealed_junction s xy tx ty legsX legsY
  have off {v : Fin n} (pure : Strict s (s q) v) : ¬atVertex v e := by
    intro hit
    have l := side_contains (Finset.mem_insert_self _ _ : left G e ∈ sides e)
    have r := side_contains (show right G e ∈ sides e by simp [sides])
    have vl : v ∈ (left G e).val := hit.elim (fun h => h ▸ l.1) (fun h => h ▸ l.2)
    have vr : v ∈ (right G e).val := hit.elim (fun h => h ▸ r.1) (fun h => h ▸ r.2)
    exact cross ((pure _ vl).trans (pure _ vr).symm)
  exact ⟨off pb,off px,off py⟩

#print axioms adjacent_high_one_sealed_junction
#print axioms adjacent_high_one_no_junction_gate
end HeZhang.FacialMap.Sphere.Branch330
