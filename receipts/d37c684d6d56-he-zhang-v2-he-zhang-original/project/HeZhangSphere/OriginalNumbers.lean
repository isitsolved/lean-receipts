import HeZhangSphere.GraphUniform

namespace HeZhang.FacialMap.GraphModel
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

private theorem has_cf (P : PlaneInput H) : ∃ k, leastSize (completeSize H) k := by
  obtain ⟨k,_,_,hk,_,_,_⟩ := original_lower P
  exact ⟨k,hk⟩

private theorem has_face_maximum (P : PlaneInput H) (clar : Bool) :
    ∃ k, greatestSize (packingSize H P.faces clar) k := by
  obtain ⟨_,a,b,_,ha,hb,_⟩ := original_lower P
  cases clar
  · exact ⟨b,hb⟩
  · exact ⟨a,ha⟩

/-- Minimum cardinality of a complete forcing set of unordered edges. -/
noncomputable def completeForcingNumber (P : PlaneInput H) : ℕ := (has_cf P).choose

/-- Maximum number of pairwise vertex-disjoint alternating faces. -/
noncomputable def clarNumber (P : PlaneInput H) : ℕ := (has_face_maximum P true).choose

/-- Maximum number of faces alternating for a single perfect matching. -/
noncomputable def friesNumber (P : PlaneInput H) : ℕ := (has_face_maximum P false).choose

theorem completeForcingNumber_spec (P : PlaneInput H) :
    leastSize (completeSize H) (completeForcingNumber P) := (has_cf P).choose_spec

theorem clarNumber_spec (P : PlaneInput H) :
    greatestSize (packingSize H P.faces true) (clarNumber P) := (has_face_maximum P true).choose_spec

theorem friesNumber_spec (P : PlaneInput H) :
    greatestSize (packingSize H P.faces false) (friesNumber P) := (has_face_maximum P false).choose_spec

/-- Complete forcing depends only on the underlying simple graph. -/
theorem completeForcingNumber_embedding_independent (P Q : PlaneInput H) :
    completeForcingNumber P = completeForcingNumber Q := by
  have hp := completeForcingNumber_spec P
  have hq := completeForcingNumber_spec Q
  exact le_antisymm (hp.2 _ hq.1) (hq.2 _ hp.1)

/-- Enumeration of the supplied facial boundaries does not affect either
alternating-face maximum. -/
theorem face_numbers_of_same_faces (P Q : PlaneInput H) (perm : P.faces.Perm Q.faces) :
    clarNumber P = clarNumber Q ∧ friesNumber P = friesNumber Q := by
  have preserve (clar : Bool) (k : ℕ) : packingSize H P.faces clar k ↔ packingSize H Q.faces clar k := by
    simp only [packingSize,perm.mem_iff]
  have eq (clar : Bool) (a b : ℕ) (hp : greatestSize (packingSize H P.faces clar) a)
      (hq : greatestSize (packingSize H Q.faces clar) b) : a = b :=
    le_antisymm (hq.2 _ ((preserve clar a).1 hp.1)) (hp.2 _ ((preserve clar b).2 hq.1))
  exact ⟨eq true _ _ (clarNumber_spec P) (clarNumber_spec Q),
    eq false _ _ (friesNumber_spec P) (friesNumber_spec Q)⟩

theorem attained_numbers (P : PlaneInput H) (k a b : ℕ)
    (hk : leastSize (completeSize H) k)
    (ha : greatestSize (packingSize H P.faces true) a)
    (hb : greatestSize (packingSize H P.faces false) b) :
    completeForcingNumber P = k ∧ clarNumber P = a ∧ friesNumber P = b := by
  have c := completeForcingNumber_spec P
  have l := clarNumber_spec P
  have f := friesNumber_spec P
  exact ⟨le_antisymm (c.2 _ hk.1) (hk.2 _ c.1),le_antisymm (ha.2 _ l.1) (l.2 _ ha.1),
    le_antisymm (hb.2 _ f.1) (f.2 _ hb.1)⟩

theorem original_number_lower (P : PlaneInput H) : clarNumber P + friesNumber P ≤ completeForcingNumber P := by
  obtain ⟨k,a,b,hk,ha,hb,le⟩ := original_lower P
  obtain ⟨ck,ca,cb⟩ := attained_numbers P k a b hk ha hb
  rwa [ck,ca,cb]

theorem original_r_two_numbers (P : PlaneInput H) (A B C : List (List V))
    (part : (A ++ B ++ C).Perm P.faces)
    (an : A.flatten.Nodup) (bn : B.flatten.Nodup) (cn : C.flatten.Nodup)
    (ac : ∀ v, v ∈ A.flatten) (bc : ∀ v, v ∈ B.flatten) (cc : ∀ v, v ∈ C.flatten)
    (ab : B.length ≤ A.length) (cb : C.length ≤ B.length) (wide : A.length - C.length = 2) :
    completeForcingNumber P = clarNumber P + friesNumber P := by
  obtain ⟨k,a,b,hk,ha,hb,eq⟩ := original_r_two P A B C part an bn cn ac bc cc ab cb wide
  obtain ⟨ck,ca,cb⟩ := attained_numbers P k a b hk ha hb
  rwa [ck,ca,cb]

/-- The excess of the sum of the original two face maxima over the total
face count. This excess is the width of each ordered facial partition. -/
noncomputable def width (P : PlaneInput H) : ℕ := clarNumber P + friesNumber P - P.faces.length

private theorem original_face_class_lengths (P : PlaneInput H) {A B C : List (List (Fin (Fintype.card V)))}
    (part : (A ++ B ++ C).Perm (toMap P (Fintype.equivFin V)).faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (cb : C.length ≤ B.length) :
    clarNumber P = A.length ∧ friesNumber P = A.length+B.length := by
  obtain ⟨ha,hb⟩ := exact_colored_face_numbers part ac bc cc ab cb
  have ca := clarNumber_spec P
  have fr := friesNumber_spec P
  have ea : clarNumber P = A.length := le_antisymm
    (ha.2 _ ((packingSize_input P true _).1 ca.1))
    (ca.2 _ ((packingSize_input P true _).2 ha.1))
  have eb : friesNumber P = A.length + B.length := le_antisymm
    (hb.2 _ ((packingSize_input P false _).1 fr.1))
    (fr.2 _ ((packingSize_input P false _).2 hb.1))
  exact ⟨ea,eb⟩

theorem width_of_partition (P : PlaneInput H) {A B C : List (List (Fin (Fintype.card V)))}
    (part : (A ++ B ++ C).Perm (toMap P (Fintype.equivFin V)).faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (cb : C.length ≤ B.length) :
    width P = A.length - C.length := by
  obtain ⟨ea,eb⟩ := original_face_class_lengths P part ac bc cc ab cb
  have len := part.length_eq
  change (A ++ B ++ C).length = (P.faces.map (List.map (Fintype.equivFin V))).length at len
  simp only [List.length_append,List.length_map] at len
  unfold width
  rw [ea,eb]
  omega

theorem width_le_two (P : PlaneInput H) : width P ≤ 2 := by
  let G := toMap P (Fintype.equivFin V)
  obtain ⟨A,B,C,part,ac,bc,cc,ab,cb⟩ := Sphere.ordered_classes G
  rw [width_of_partition P part ac bc cc ab cb]
  rcases ordered_face_quotas G A B C part ac bc cc ab cb with
    ⟨_,_,_,h⟩|⟨_,_,_,h⟩|⟨_,_,_,h⟩|⟨_,_,_,h⟩ <;> omega

omit [DecidableEq V] in
theorem face_count (P : PlaneInput H) : P.faces.length = Fintype.card V / 2 + 2 := by
  have degree := H.sum_degrees_eq_twice_card_edges
  simp only [P.cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] at degree
  have euler := P.euler
  omega

/-- The original Clar and Fries maxima determine the exact target in
terms of the actual vertex count and the zero, one, or two excess. -/
theorem original_face_budget (P : PlaneInput H) :
    clarNumber P + friesNumber P = Fintype.card V / 2 + 2 + width P := by
  let G := toMap P (Fintype.equivFin V)
  obtain ⟨A,B,C,part,ac,bc,cc,ab,cb⟩ := Sphere.ordered_classes G
  obtain ⟨ea,eb⟩ := original_face_class_lengths P part ac bc cc ab cb
  have len := part.length_eq
  change (A ++ B ++ C).length = (P.faces.map (List.map (Fintype.equivFin V))).length at len
  simp only [List.length_append,List.length_map] at len
  rw [←face_count P,width_of_partition P part ac bc cc ab cb,ea,eb]
  omega

/-- Transport the attained numerical extrema of the numbered map to
the original graph and its original face boundaries. -/
theorem numbers_of_map_extrema (P : PlaneInput H) {k a b : ℕ}
    (hk : leastSize (cfSize (toMap P (Fintype.equivFin V))) k)
    (ha : greatestSize (faceSize (toMap P (Fintype.equivFin V)) true) a)
    (hb : greatestSize (faceSize (toMap P (Fintype.equivFin V)) false) b) :
    completeForcingNumber P = k ∧ clarNumber P = a ∧ friesNumber P = b :=
  attained_numbers P k a b
    ⟨(completeSize_input P k).2 hk.1,fun j hj => hk.2 j ((completeSize_input P j).1 hj)⟩
    ⟨(packingSize_input P true a).2 ha.1,fun j hj => ha.2 j ((packingSize_input P true j).1 hj)⟩
    ⟨(packingSize_input P false b).2 hb.1,fun j hj => hb.2 j ((packingSize_input P false j).1 hj)⟩

/-- The width-two equality on the input graph, with the width itself
computed from the original Clar and Fries definitions. -/
theorem original_width_two (P : PlaneInput H) (radius : width P = 2) :
    completeForcingNumber P = clarNumber P + friesNumber P := by
  let G := toMap P (Fintype.equivFin V)
  obtain ⟨A,B,C,part,ac,bc,cc,ab,cb⟩ := Sphere.ordered_classes G
  have wide := (width_of_partition P part ac bc cc ab cb).symm.trans radius
  obtain ⟨k,a,b,hk,ha,hb,eq⟩ := Sphere.original_extrema_r_two part ac bc cc ab cb wide
  obtain ⟨ck,ca,cb⟩ := numbers_of_map_extrema P hk ha hb
  rwa [ck,ca,cb]

/-- The attained-extremum statement and the equality of the actual number
functions are equivalent for every finite vertex universe. -/
theorem universal_iff_original_numbers : Universal.{u} ↔
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (P : PlaneInput H), completeForcingNumber P = clarNumber P + friesNumber P := by
  constructor
  · intro h V _ _ H _ P
    obtain ⟨k,a,b,hk,ha,hb,eq⟩ := h V H P
    obtain ⟨ck,ca,cb⟩ := attained_numbers P k a b hk ha hb
    rwa [ck,ca,cb]
  · intro h V _ _ H _ P
    exact ⟨_,_,_,completeForcingNumber_spec P,clarNumber_spec P,friesNumber_spec P,h V H P⟩

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.original_number_lower
#print axioms HeZhang.FacialMap.GraphModel.original_r_two_numbers
#print axioms HeZhang.FacialMap.GraphModel.universal_iff_original_numbers
#print axioms HeZhang.FacialMap.GraphModel.original_width_two
#print axioms HeZhang.FacialMap.GraphModel.face_count
#print axioms HeZhang.FacialMap.GraphModel.original_face_budget
#print axioms HeZhang.FacialMap.GraphModel.numbers_of_map_extrema
#print axioms HeZhang.FacialMap.GraphModel.completeForcingNumber_embedding_independent
#print axioms HeZhang.FacialMap.GraphModel.face_numbers_of_same_faces
