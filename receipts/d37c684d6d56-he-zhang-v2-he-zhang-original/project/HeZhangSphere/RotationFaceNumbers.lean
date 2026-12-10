import HeZhangSphere.RotationReconstruction
import HeZhangSphere.OriginalNumbers

namespace HeZhang.FacialMap.GraphModel

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem vertices_of_boundaryDarts (f : List V) : (boundaryDarts f).map Prod.fst = f := by
  unfold boundaryDarts
  apply List.map_fst_zip
  by_cases h : f.length ≤ 1
  · simp [List.rotateLeft,h]
  · simp [List.rotateLeft,h]
    omega

omit [Fintype V] [DecidableEq V] in
/-- Equal oriented dart sets describe the same underlying boundary
vertices and the same unoriented rim edges. -/
theorem same_boundary_vertices_rim {f g : List V}
    (same : ∀ d, d ∈ boundaryDarts f ↔ d ∈ boundaryDarts g) :
    (∀ x, x ∈ f ↔ x ∈ g) ∧ rimEdges f = rimEdges g := by
  constructor
  · intro x
    rw [←vertices_of_boundaryDarts f,←vertices_of_boundaryDarts g]
    simp only [List.mem_map,same]
  · ext e
    change (∃ d ∈ boundaryDarts f, s(d.1,d.2) = e) ↔
      (∃ d ∈ boundaryDarts g, s(d.1,d.2) = e)
    simp only [same]

omit [Fintype V] [DecidableRel H.Adj] in
private theorem packingSize_transfer {faces faces' : List (List V)}
    (embedding : {f // f ∈ faces} ↪ {f // f ∈ faces'})
    (boundary : ∀ f d, d ∈ boundaryDarts f.val ↔ d ∈ boundaryDarts (embedding f).val)
    {clar : Bool} {k : ℕ} :
    packingSize H faces clar k → packingSize H faces' clar k := by
  classical
  rintro ⟨M,fs,matching,card,alts,sep⟩
  let image (f : ↥fs) : List V := (embedding ⟨f.val,(alts f.val f.property).1⟩).val
  let fs' := fs.attach.image image
  have injective : Function.Injective image := by
    intro f g eq
    have same : (⟨f.val,(alts _ f.property).1⟩ : {f // f ∈ faces}) =
        ⟨g.val,(alts _ g.property).1⟩ := embedding.injective (Subtype.ext eq)
    exact Subtype.ext (congrArg (fun face : {f // f ∈ faces} => face.val) same)
  refine ⟨M,fs',matching,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ injective,Finset.card_attach,card]
  · intro f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
    have input := alts g.val g.property
    have same := same_boundary_vertices_rim (boundary ⟨g.val,input.1⟩)
    refine ⟨(embedding ⟨g.val,input.1⟩).property,?_⟩
    intro x hx
    simpa only [same.2] using input.2 x ((same.1 x).mpr hx)
  · intro clar' f hf g hg ne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hg
    have ab : a.val ≠ b.val :=
      fun eq => ne (congrArg image (Subtype.ext eq))
    have aMem := (same_boundary_vertices_rim (boundary ⟨a.val,(alts _ a.property).1⟩)).1
    have bMem := (same_boundary_vertices_rim (boundary ⟨b.val,(alts _ b.property).1⟩)).1
    intro x hx hy
    exact sep clar' a.val a.property b.val b.property ab x ((aMem x).mpr hx) ((bMem x).mpr hy)

/-- A bijection preserving each oriented boundary preserves both
matching-based packing numbers. -/
theorem face_numbers_of_dart_bijection (P Q : PlaneInput H)
    (equiv : {f // f ∈ P.faces} ≃ {f // f ∈ Q.faces})
    (boundary : ∀ f d, d ∈ boundaryDarts f.val ↔ d ∈ boundaryDarts (equiv f).val) :
    clarNumber P = clarNumber Q ∧ friesNumber P = friesNumber Q := by
  have back (f : {f // f ∈ Q.faces}) (d : V × V) :
      d ∈ boundaryDarts f.val ↔ d ∈ boundaryDarts (equiv.symm f).val := by
    simpa using (boundary (equiv.symm f) d).symm
  have preserve (clar : Bool) (k : ℕ) : packingSize H P.faces clar k ↔ packingSize H Q.faces clar k :=
    ⟨packingSize_transfer equiv.toEmbedding boundary,packingSize_transfer equiv.symm.toEmbedding back⟩
  have eq (clar : Bool) (a b : ℕ) (hp : greatestSize (packingSize H P.faces clar) a)
      (hq : greatestSize (packingSize H Q.faces clar) b) : a = b :=
    le_antisymm (hq.2 _ ((preserve clar a).mp hp.1)) (hp.2 _ ((preserve clar b).mpr hq.1))
  exact ⟨eq true _ _ (clarNumber_spec P) (clarNumber_spec Q),
    eq false _ _ (friesNumber_spec P) (friesNumber_spec Q)⟩

namespace WalkPlaneInput

open private WalkPlaneInput.faceCycles_bijective WalkPlaneInput.recoveredFaceCycle
  WalkPlaneInput.recoveredFaceCycle_factor WalkPlaneInput.same_owner from HeZhangSphere.RotationReconstruction
open private RotationPlaneInput.darts_of_faceBoundary RotationPlaneInput.mem_orbitList
  RotationPlaneInput.faceBoundary RotationPlaneInput.orbitList RotationPlaneInput.orbit_support
  from HeZhangSphere.RotationPlaneInput

variable (P : WalkPlaneInput H)

private noncomputable def faceImage (f : {f // f ∈ P.faces}) :
    {g // g ∈ P.toRotationPlaneInput.toPlaneInput.faces} :=
  let R := P.toRotationPlaneInput
  let c : ↥(faceTurn R.rotate).cycleFactorsFinset :=
    ⟨WalkPlaneInput.recoveredFaceCycle P f,WalkPlaneInput.recoveredFaceCycle_factor P f⟩
  ⟨RotationPlaneInput.faceBoundary R c,
    List.mem_map.mpr ⟨c,RotationPlaneInput.mem_orbitList R c,rfl⟩⟩

private theorem faceImage_darts (f : {f // f ∈ P.faces}) (d : V × V) :
    d ∈ boundaryDarts f.val ↔ d ∈ boundaryDarts (P.faceImage f).val := by
  let R := P.toRotationPlaneInput
  let c : ↥(faceTurn R.rotate).cycleFactorsFinset :=
    ⟨WalkPlaneInput.recoveredFaceCycle P f,WalkPlaneInput.recoveredFaceCycle_factor P f⟩
  change d ∈ boundaryDarts f.val ↔ d ∈ boundaryDarts (RotationPlaneInput.faceBoundary R c)
  have rep (x : H.Dart) :
      x.toProd ∈ boundaryDarts f.val ↔ x ∈ (WalkPlaneInput.recoveredFaceCycle P f).support :=
    (P.recoveredFaceCycle_support f x).symm
  rw [RotationPlaneInput.darts_of_faceBoundary R]
  constructor
  · intro hd
    have adj := (P.incidence d.1 d.2).mp (List.mem_flatMap.mpr ⟨f.val,f.property,hd⟩)
    let x : H.Dart := ⟨d,adj⟩
    have xMem : x ∈ c.val.support := (rep x).mp hd
    exact List.mem_map.mpr ⟨x,(RotationPlaneInput.orbit_support R c x).mpr xMem,rfl⟩
  · rintro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (rep x).mpr ((RotationPlaneInput.orbit_support R c x).mp hx)

private theorem faceImage_bijective : Function.Bijective P.faceImage := by
  constructor
  · intro f g eq
    have h := congrArg Subtype.val eq
    have fLength := P.facialLength f.val f.property
    have nonempty : boundaryDarts f.val ≠ [] := by
      intro nil
      have empty := congrArg (List.map Prod.fst) nil
      rw [vertices_of_boundaryDarts] at empty
      simp [empty] at fLength
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ nonempty
    have dg := (P.faceImage_darts g d).mpr (h ▸ (P.faceImage_darts f d).mp hd)
    exact Subtype.ext (WalkPlaneInput.same_owner P.uniqueDarts f.property g.property hd dg)
  · intro g
    obtain ⟨c,_,hc⟩ := List.mem_map.mp g.property
    obtain ⟨f,eq⟩ := (WalkPlaneInput.faceCycles_bijective P).surjective c
    have valEq := congrArg (RotationPlaneInput.faceBoundary P.toRotationPlaneInput) eq
    exact ⟨f,Subtype.ext (valEq.trans hc)⟩

/-- Rebuilding the spherical rotation preserves all three original
numerical invariants on the same finite simple graph. -/
theorem rotation_recovery_preserves_numbers :
    completeForcingNumber P.toRotationPlaneInput.toPlaneInput = completeForcingNumber P.toPlaneInput ∧
    clarNumber P.toRotationPlaneInput.toPlaneInput = clarNumber P.toPlaneInput ∧
    friesNumber P.toRotationPlaneInput.toPlaneInput = friesNumber P.toPlaneInput := by
  have same := face_numbers_of_dart_bijection P.toPlaneInput P.toRotationPlaneInput.toPlaneInput
    (Equiv.ofBijective P.faceImage P.faceImage_bijective) P.faceImage_darts
  exact ⟨completeForcingNumber_embedding_independent _ _,same.1.symm,same.2.symm⟩

end WalkPlaneInput

#print axioms face_numbers_of_dart_bijection
#print axioms WalkPlaneInput.rotation_recovery_preserves_numbers

end HeZhang.FacialMap.GraphModel
