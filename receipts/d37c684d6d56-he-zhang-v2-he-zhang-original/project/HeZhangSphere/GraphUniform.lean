import HeZhangSphere.GraphStatement
import HeZhangSphere.UniformExtrema

namespace HeZhang.FacialMap.GraphModel
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

private theorem covered_after_numbering (e : V ≃ Fin n) (X : List (List V))
    (nd : X.flatten.Nodup) (all : ∀ v, v ∈ X.flatten) : CoversOnce (X.map (List.map e)) := by
  have h : (X.map (List.map e)).flatten = X.flatten.map e := by
    induction X with
    | nil => rfl
    | cons f fs ih => simp [ih]
  rw [CoversOnce,h]
  exact (List.perm_ext_iff_of_nodup (nd.map e.injective) (List.nodup_finRange n)).mpr (fun v =>
    ⟨fun _ => List.mem_finRange v,fun _ => List.mem_map.mpr ⟨e.symm v,all _,e.apply_symm_apply v⟩⟩)

/-- The complete forcing, Clar and Fries equality on the full width-two
class, expressed on the arbitrary finite vertex type and its actual
unordered graph edges. The supplied lists are the facial color classes. -/
theorem original_r_two (P : PlaneInput H) (A B C : List (List V))
    (part : (A ++ B ++ C).Perm P.faces)
    (an : A.flatten.Nodup) (bn : B.flatten.Nodup) (cn : C.flatten.Nodup)
    (ac : ∀ v, v ∈ A.flatten) (bc : ∀ v, v ∈ B.flatten) (cc : ∀ v, v ∈ C.flatten)
    (ab : B.length ≤ A.length) (cb : C.length ≤ B.length) (wide : A.length - C.length = 2) :
    ∃ cf clar fries, leastSize (completeSize H) cf ∧ greatestSize (packingSize H P.faces true) clar ∧
      greatestSize (packingSize H P.faces false) fries ∧ cf = clar + fries := by
  let e := Fintype.equivFin V
  let G := toMap P e
  let X := A.map (List.map e)
  let Y := B.map (List.map e)
  let Z := C.map (List.map e)
  have p : (X ++ Y ++ Z).Perm G.faces := by
    simpa [G,toMap,X,Y,Z] using part.map (List.map e)
  obtain ⟨k,a,b,hk,ha,hb,eq⟩ := Sphere.original_extrema_r_two p
    (covered_after_numbering e A an ac) (covered_after_numbering e B bn bc) (covered_after_numbering e C cn cc)
    (by simpa [X,Y] using ab) (by simpa [Y,Z] using cb) (by simpa [X,Z] using wide)
  refine ⟨k,a,b,⟨(completeSize_input P k).2 hk.1,fun j hj => hk.2 j ((completeSize_input P j).1 hj)⟩,
    ⟨(packingSize_input P true a).2 ha.1,fun j hj => ha.2 j ((packingSize_input P true j).1 hj)⟩,
    ⟨(packingSize_input P false b).2 hb.1,fun j hj => hb.2 j ((packingSize_input P false j).1 hj)⟩,eq⟩

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.original_r_two
