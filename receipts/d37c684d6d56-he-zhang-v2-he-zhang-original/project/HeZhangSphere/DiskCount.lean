import HeZhangSphere.DiskEuler

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

def mixedFaces (G : Map n) (R : Fin n → Bool) : Finset (Face G) :=
  Finset.univ \ (innerFaces G R ∪ innerFaces G (fun x => !R x))

theorem shore_vertex_count (R : Fin n → Bool) :
    (vertices R).card + (vertices (fun x => !R x)).card = n := by
  simpa [vertices] using Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin n))) (fun x => R x = true)

private theorem triple_card {I : Type*} [Fintype I] [DecidableEq I] {A B C : Finset I}
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) (all : A ∪ B ∪ C = Finset.univ) :
    A.card + B.card + C.card = Fintype.card I := by
  rw [← Finset.card_union_of_disjoint ab,← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨ac,bc⟩),
    all,Finset.card_univ]

theorem shore_edge_count (R : Fin n → Bool) :
    (innerEdges G R).card + (innerEdges G (fun x => !R x)).card + boundaryLength (G := G) R =
      Fintype.card (Edge G) := by
  rw [← gateEdges_card_eq]
  apply triple_card
  · apply Finset.disjoint_left.2
    intro e h k
    have a := (Finset.mem_filter.mp h).2.1
    have b := (Finset.mem_filter.mp k).2.1
    simp [a] at b
  · apply Finset.disjoint_left.2
    intro e h he
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp h).2
    exact (gateEdges_iff _).1 he (a.trans b.symm)
  · apply Finset.disjoint_left.2
    intro e h he
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp h).2
    have eq : R (src G e) = R (dst G e) := by simpa using congrArg Bool.not (a.trans b.symm)
    exact (gateEdges_iff _).1 he eq
  · ext e
    cases a : R (src G e) <;> cases b : R (dst G e) <;> simp [innerEdges,gateEdges_iff,a,b]

theorem shore_face_count (R : Fin n → Bool) :
    (innerFaces G R).card + (innerFaces G (fun x => !R x)).card + (mixedFaces G R).card =
      Fintype.card (Face G) := by
  apply triple_card
  · apply Finset.disjoint_left.2
    intro f a b
    have len := (G.facial _ (List.mem_toFinset.mp f.property)).2
    obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (l := f.val) (by omega)
    have h := (Finset.mem_filter.mp a).2 _ hv
    have k := (Finset.mem_filter.mp b).2 _ hv
    simp [h] at k
  · exact Finset.disjoint_left.2 fun _ h hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_left _ h)
  · exact Finset.disjoint_left.2 fun _ h hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_right _ h)
  · ext f
    simp [mixedFaces]

/-- For two connected shores with one mixed face per gate, equality in the
two rank bounds follows from the Euler formula on the whole sphere. -/
theorem euler_of_rim (R : Fin n → Bool) (ins : ∃ u, R u = true) (out : ∃ u, R u = false)
    (conn : (shoreGraph G R).Preconnected) (op : (shoreGraph G (fun x => !R x)).Preconnected)
    (rim : (mixedFaces G R).card = boundaryLength (G := G) R) :
    (vertices R).card + (innerFaces G R).card = (innerEdges G R).card + 1 := by
  have one := euler_le R ins out conn
  have two := euler_le (fun x => !R x) (by simpa using out) (by simpa using ins) op
  have v := shore_vertex_count R
  have e := shore_edge_count (G := G) R
  have f := shore_face_count (G := G) R
  have eu := card_euler G
  omega

theorem euler_of_short_rim (R : Fin n → Bool) (ins : ∃ u, R u = true) (out : ∃ u, R u = false)
    (small : boundaryLength (G := G) R ≤ 5) (rim : (mixedFaces G R).card = boundaryLength (G := G) R) :
    (vertices R).card + (innerFaces G R).card = (innerEdges G R).card + 1 :=
  euler_of_rim R ins out (connected_of_five _ small)
    (connected_of_five _ (by rwa [reverse_boundary])) rim

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.euler_of_rim
#print axioms HeZhang.FacialMap.Sphere.Disk.euler_of_short_rim
