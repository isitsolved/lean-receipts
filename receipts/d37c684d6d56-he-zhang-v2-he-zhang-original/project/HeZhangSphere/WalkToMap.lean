import HeZhangSphere.WalkExact
import HeZhangSphere.ThreeColor

namespace HeZhang.FacialMap.Sphere.WalkMap
variable {n : ℕ} (W : WalkMap n)

theorem no_reverse_on_face {f : List (Fin n)} (fm : f ∈ W.faces) {x y : Fin n}
    (d : (x,y) ∈ darts f) (r : (y,x) ∈ darts f) : False := by
  let g : W.Face := ⟨f,List.mem_toFinset.mpr fm⟩
  have adj := W.mem_dart_iff.mp (List.mem_flatMap.mpr ⟨f,fm,d⟩)
  let a := W.dartOf adj
  have fwd : W.faceOf a = g := W.faceOf_eq.mpr d
  have rev : W.faceOf (W.reverse a) = g := W.faceOf_eq.mpr r
  have different (a : W.Dart) : W.faceOf a ≠ W.faceOf (W.reverse a) := by
    obtain ⟨k,rfl⟩ := W.orientations.surjective a
    cases k with
    | inl k => exact W.sides_distinct k
    | inr k => exact (W.sides_distinct k).symm
  exact different a (fwd.trans rev.symm)

private theorem rotateLeft_perm (f : List (Fin n)) : (f.rotateLeft 1).Perm f := by
  unfold List.rotateLeft
  dsimp only; split
  · rfl
  · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)

private theorem darts_first (f : List (Fin n)) : (darts f).map Prod.fst = f :=
  List.map_fst_zip (rotateLeft_perm f).length_eq.ge

private theorem count_dart_endpoints (f : List (Fin n)) (x : Fin n) :
    (darts f).countP (fun a => a.1 == x) = f.count x ∧
      (darts f).countP (fun a => a.2 == x) = f.count x := by
  have rot := rotateLeft_perm f
  have sp : (darts f).map Prod.snd = f.rotateLeft 1 := List.map_snd_zip rot.length_eq.le
  constructor
  · rw [show (darts f).countP (fun a => a.1 == x) =
      ((darts f).map Prod.fst).count x by simp [List.count,List.countP_map,Function.comp_def],darts_first]
  · rw [show (darts f).countP (fun a => a.2 == x) =
      ((darts f).map Prod.snd).count x by simp [List.count,List.countP_map,Function.comp_def],sp]
    exact rot.count_eq x

/-- An original cubic face walk never repeats a vertex. Each occurrence
would consume two incident edges, all distinct by dart uniqueness and
the preceding exclusion of reverse darts in a face. -/
theorem face_vertices_nodup {f : List (Fin n)} (fm : f ∈ W.faces) : f.Nodup := by
  classical
  apply List.nodup_iff_count_le_one.mpr
  intro x
  let D := (darts f).toFinset
  let O := D.filter (fun d => d.1 = x)
  let I := D.filter (fun d => d.2 = x)
  let S := O.image Prod.snd
  let T := I.image Prod.fst
  have oi : Function.Injective (fun a : ↥O => a.val.2) := by
    intro a b eq
    exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp a.property).2.trans
      (Finset.mem_filter.mp b.property).2.symm) eq)
  have ii : Function.Injective (fun a : ↥I => a.val.1) := by
    intro a b eq
    exact Subtype.ext (Prod.ext eq ((Finset.mem_filter.mp a.property).2.trans
      (Finset.mem_filter.mp b.property).2.symm))
  have Ssize : S.card = f.count x := by
    have he : S.card = O.card := Finset.card_image_iff.mpr (fun a am b bm eq =>
      congrArg Subtype.val (oi (show (⟨a,am⟩ : ↥O).val.2 = (⟨b,bm⟩ : ↥O).val.2 from eq)))
    rw [he,show O = ((darts f).filter fun d => d.1 == x).toFinset by ext d; simp [O,D]]
    rw [List.toFinset_card_of_nodup ((W.face_darts_nodup fm).filter _),←List.countP_eq_length_filter]
    exact (count_dart_endpoints f x).1
  have Tsize : T.card = f.count x := by
    have he : T.card = I.card := Finset.card_image_iff.mpr (fun a am b bm eq =>
      congrArg Subtype.val (ii (show (⟨a,am⟩ : ↥I).val.1 = (⟨b,bm⟩ : ↥I).val.1 from eq)))
    rw [he,show I = ((darts f).filter fun d => d.2 == x).toFinset by ext d; simp [I,D]]
    rw [List.toFinset_card_of_nodup ((W.face_darts_nodup fm).filter _),←List.countP_eq_length_filter]
    exact (count_dart_endpoints f x).2
  have out {v} (hv : v ∈ S) : (x,v) ∈ darts f := by
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨am,ae⟩ := Finset.mem_filter.mp ha
    exact ae ▸ (List.mem_toFinset.mp am)
  have incoming {v} (hv : v ∈ T) : (v,x) ∈ darts f := by
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨am,ae⟩ := Finset.mem_filter.mp ha
    exact ae ▸ (List.mem_toFinset.mp am)
  have sep : Disjoint S T := Finset.disjoint_left.mpr (fun _ hs ht => W.no_reverse_on_face fm (out hs) (incoming ht))
  have sub : S ∪ T ⊆ (W.neighbors x).toFinset := by
    intro t ht
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp ht with h|h
    · exact W.mem_dart_iff.mp (List.mem_flatMap.mpr ⟨f,fm,out h⟩)
    · exact W.symmetric _ _ (W.mem_dart_iff.mp (List.mem_flatMap.mpr ⟨f,fm,incoming h⟩))
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint sep,Ssize,Tsize,List.toFinset_card_of_nodup (W.simple x).1,W.cubic] at le
  omega

/-- A cubic spherical cellular presentation using closed facial walks
constructs the original proof input on exactly the same graph and
faces. Simplicity of the facial walks is derived. -/
def toMap : Map n where
  neighbors := W.neighbors
  simple := W.simple
  symmetric := W.symmetric
  cubic := W.cubic
  order := W.order
  connected := W.connected
  faces := W.faces
  facial f hf := ⟨W.face_vertices_nodup hf,W.facialLength f hf⟩
  embedding := W.embedding
  sphere := W.sphere

/-- Every map with simple polygon boundaries has the prescribed local
turns when read as a closed-walk presentation. -/
def ofMap (G : Map n) : WalkMap n where
  neighbors := G.neighbors
  simple := G.simple
  symmetric := G.symmetric
  cubic := G.cubic
  order := G.order
  connected := G.connected
  faces := G.faces
  facialLength f hf := (G.facial f hf).2
  embedding := G.embedding
  sphere := G.sphere
  turn x y adj := by
    obtain ⟨f,fm,incoming⟩ := dart_iff.mp (G.symmetric _ _ adj)
    have xm := (dart_ends incoming).2
    obtain ⟨⟨a,z⟩,outgoing,hit⟩ := List.mem_map.mp ((darts_first f).symm ▸ xm)
    change a = x at hit
    subst a
    have adj' := dart_iff.mpr ⟨_,fm,outgoing⟩
    refine ⟨z,adj',?_,f,fm,incoming,outgoing⟩
    intro eq
    subst z
    let d := Sphere.dartOf G adj
    let face : Sphere.Face G := ⟨f,List.mem_toFinset.mpr fm⟩
    have de : Sphere.faceOf G d = face := (Sphere.faceOf_eq G).mpr outgoing
    have dr : Sphere.faceOf G (Sphere.reverseDart G d) = face := (Sphere.faceOf_eq G).mpr incoming
    obtain ⟨c,proper⟩ := face_three_color G
    have different (d : Sphere.Dart G) : c (Sphere.faceOf G d) ≠ c (Sphere.faceOf G (Sphere.reverseDart G d)) := by
      obtain ⟨e,rfl⟩ := (Sphere.orientations G).surjective d
      cases e with
      | inl e => exact proper e
      | inr e => exact (proper e).symm
    exact different d (congrArg c (de.trans dr.symm))

@[simp] theorem toMap_ofMap (G : Map n) : (ofMap G).toMap = G := by cases G; rfl

/-- The all-map specification quantifies exactly the same attained
extrema when the input is given by closed facial walks. -/
theorem allClasses_iff_walks :
    AllClasses ↔ ∀ n (W : WalkMap n), ∃ cf clar fries,
      leastSize (cfSize W.toMap) cf ∧ greatestSize (faceSize W.toMap true) clar ∧
        greatestSize (faceSize W.toMap false) fries ∧ cf = clar + fries := by
  constructor
  · intro h n W
    exact h n W.toMap
  · intro h n G
    simpa using h n (ofMap G)

end HeZhang.FacialMap.Sphere.WalkMap
#print axioms HeZhang.FacialMap.Sphere.WalkMap.face_vertices_nodup
#print axioms HeZhang.FacialMap.Sphere.WalkMap.toMap
#print axioms HeZhang.FacialMap.Sphere.WalkMap.toMap_ofMap
#print axioms HeZhang.FacialMap.Sphere.WalkMap.allClasses_iff_walks
