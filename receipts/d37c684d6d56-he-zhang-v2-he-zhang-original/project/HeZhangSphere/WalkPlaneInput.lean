import HeZhangSphere.PlaneInput
import HeZhangSphere.WalkToMap

namespace HeZhang.FacialMap.GraphModel
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Oriented face boundaries recorded as closed walks in a cubic sphere
embedding. A turn is supplied by the cyclic order at a vertex. Face
simplicity and distinct ownership of opposite darts are derived. -/
structure WalkPlaneInput (H : SimpleGraph V) [DecidableRel H.Adj] where
  order : 4 ≤ Fintype.card V
  cubic : ∀ x, H.degree x = 3
  connected : ∀ S : Finset V, S.card ≤ 2 → (H.induce ((↑S : Set V)ᶜ)).Preconnected
  faces : List (List V)
  facialLength : ∀ f ∈ faces, f.length = 4 ∨ f.length = 6
  uniqueDarts : (faces.flatMap boundaryDarts).Nodup
  incidence : ∀ x y, (x,y) ∈ faces.flatMap boundaryDarts ↔ H.Adj x y
  euler : Fintype.card V + faces.length = H.edgeFinset.card + 2
  turn : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ z ≠ y ∧
    ∃ f ∈ faces, (y,x) ∈ boundaryDarts f ∧ (x,z) ∈ boundaryDarts f

namespace WalkPlaneInput
variable (P : WalkPlaneInput H) {n : ℕ}

/-- Relabel the supplied walk presentation on the original graph.
No restriction on the choice of enumeration is needed. -/
noncomputable def numbered (e : V ≃ Fin n) : Sphere.WalkMap n where
  neighbors := neigh H e
  simple x := ⟨nd_neigh e x,fun h => H.loopless _ ((mem_neigh e).1 h)⟩
  symmetric _ _ h := (mem_neigh e).2 ((mem_neigh e).1 h).symm
  cubic x := by simpa [neigh,SimpleGraph.card_neighborFinset_eq_degree] using P.cubic (e.symm x)
  order := by simpa [Fintype.card_congr e] using P.order
  connected := renamed_connected e P.connected
  faces := P.faces.map (List.map e)
  facialLength fs h := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    simpa using P.facialLength f hf
  embedding := renamed_embedding e P.faces P.uniqueDarts P.incidence
  sphere := by
    have hlen := (renamed_embedding e P.faces P.uniqueDarts P.incidence).length_eq
    have cub (l : List (Fin n)) :
        (l.flatMap fun x => (neigh H e x).map (x, ·)).length = 3*l.length := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp [neigh,SimpleGraph.card_neighborFinset_eq_degree,P.cubic] at ih ⊢
        omega
    rw [cub,List.length_finRange] at hlen
    have deg := H.sum_degrees_eq_twice_card_edges
    simp only [P.cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] at deg
    have hcard : Fintype.card V = n := by simpa using Fintype.card_congr e
    have eu := P.euler
    simp only [List.length_map]
    omega
  turn x y h := by
    obtain ⟨z,adj,ne,f,fm,down,up⟩ := P.turn _ _ ((mem_neigh e).1 h)
    refine ⟨e z,(mem_neigh e).2 (by simpa using adj),?_,f.map e,List.mem_map.mpr ⟨f,fm,rfl⟩,?_,?_⟩
    · exact fun eq => ne (e.injective (eq.trans (e.apply_symm_apply y).symm))
    · change (y,x) ∈ boundaryDarts (f.map e)
      rw [map_boundaryDarts]
      exact List.mem_map.mpr ⟨(e.symm y,e.symm x),down,by simp⟩
    · change (x,e z) ∈ boundaryDarts (f.map e)
      rw [map_boundaryDarts]
      exact List.mem_map.mpr ⟨(e.symm x,z),up,by simp⟩

theorem facial_nodup {f : List V} (hf : f ∈ P.faces) : f.Nodup := by
  let e := Fintype.equivFin V
  have mapped : f.map e ∈ (P.numbered e).faces := List.mem_map.mpr ⟨f,hf,rfl⟩
  exact List.Nodup.of_map e ((P.numbered e).face_vertices_nodup mapped)

/-- The graph and its oriented face lists remain the supplied ones
when turning a walk presentation into an input for the original
complete-forcing, Clar, and Fries definitions. -/
def toPlaneInput : PlaneInput H where
  order := P.order
  cubic := P.cubic
  connected := P.connected
  faces := P.faces
  facial f hf := ⟨P.facial_nodup hf,P.facialLength f hf⟩
  uniqueDarts := P.uniqueDarts
  incidence := P.incidence
  euler := P.euler

@[simp] theorem toPlaneInput_faces : P.toPlaneInput.faces = P.faces := rfl

@[simp] theorem numbered_toMap (e : V ≃ Fin n) :
    (P.numbered e).toMap = GraphModel.toMap P.toPlaneInput e := rfl

end WalkPlaneInput

namespace PlaneInput
variable (P : PlaneInput H)

/-- Read the supplied simple facial polygons as closed facial walks on
the same graph. The local turn is recovered from the numbered map. -/
def toWalkPlaneInput : WalkPlaneInput H where
  order := P.order
  cubic := P.cubic
  connected := P.connected
  faces := P.faces
  facialLength f hf := (P.facial f hf).2
  uniqueDarts := P.uniqueDarts
  incidence := P.incidence
  euler := P.euler
  turn x y adj := by
    let e := Fintype.equivFin V
    let W := Sphere.WalkMap.ofMap (GraphModel.toMap P e)
    have adjacent : e y ∈ W.neighbors (e x) := (mem_neigh e).mpr (by simpa using adj)
    obtain ⟨z,hz,ne,f,hf,incoming,outgoing⟩ := W.turn (e x) (e y) adjacent
    change f ∈ P.faces.map (List.map e) at hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have unmapped : ∀ {u v : V}, (e u,e v) ∈ darts (g.map e) →
        (u,v) ∈ boundaryDarts g := by
      intro u v h
      change (e u,e v) ∈ boundaryDarts (g.map e) at h
      rw [map_boundaryDarts] at h
      obtain ⟨⟨a,b⟩,h,he⟩ := List.mem_map.mp h
      have au : a = u := e.injective (congrArg Prod.fst he)
      have bv : b = v := e.injective (congrArg Prod.snd he)
      simpa [au,bv] using h
    exact ⟨e.symm z,by simpa using (mem_neigh e).mp hz,
      fun h => ne (by simpa using congrArg e h),g,hg,unmapped incoming,
      unmapped (by simpa using outgoing)⟩

@[simp] theorem toWalkPlaneInput_toPlaneInput : P.toWalkPlaneInput.toPlaneInput = P := by
  cases P
  rfl

end PlaneInput

@[simp] theorem WalkPlaneInput.toPlaneInput_toWalkPlaneInput (P : WalkPlaneInput H) :
    P.toPlaneInput.toWalkPlaneInput = P := by
  cases P
  rfl

/-- The two plane input types carry the same graph and face lists. -/
def planeWalkEquiv : PlaneInput H ≃ WalkPlaneInput H where
  toFun := PlaneInput.toWalkPlaneInput
  invFun := WalkPlaneInput.toPlaneInput
  left_inv := PlaneInput.toWalkPlaneInput_toPlaneInput
  right_inv := WalkPlaneInput.toPlaneInput_toWalkPlaneInput

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.WalkPlaneInput.facial_nodup
#print axioms HeZhang.FacialMap.GraphModel.WalkPlaneInput.toPlaneInput
#print axioms HeZhang.FacialMap.GraphModel.WalkPlaneInput.numbered_toMap
#print axioms HeZhang.FacialMap.GraphModel.PlaneInput.toWalkPlaneInput_toPlaneInput
#print axioms HeZhang.FacialMap.GraphModel.WalkPlaneInput.toPlaneInput_toWalkPlaneInput
#print axioms HeZhang.FacialMap.GraphModel.planeWalkEquiv
