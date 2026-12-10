import HeZhangSphere.DiskCurvature

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

private theorem has_exit {V : Type} (R : V → Bool) (f : List V)
    (on : ∃ u ∈ f, R u = true) (off : ∃ v ∈ f, R v = false) :
    ∃ d ∈ darts f, R d.1 = true ∧ R d.2 = false := by
  obtain ⟨u,hu,ru⟩ := on
  obtain ⟨v,hv,rv⟩ := off
  obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp hu
  let ring := f.rotate pre.length
  have rot : ring = u :: (post ++ pre) := by simp [ring,split,List.rotate_append_length_eq]
  have vr : v ∈ post ++ pre := by
    have m := (List.rotate_perm f pre.length).mem_iff.mpr hv
    change v ∈ ring at m
    rw [rot] at m
    exact (List.mem_cons.mp m).resolve_left (fun eq => by simp [eq,ru] at rv)
  have path (xs : List V) (a : V) (yes : R a = true) (mem : v ∈ xs) (tail : List V) :
      ∃ d ∈ (a::xs).zip (xs++tail), R d.1 = true ∧ R d.2 = false := by
    induction xs generalizing a with
    | nil => simp at mem
    | cons b bs ih =>
      cases rb : R b
      · exact ⟨(a,b),by simp,yes,rb⟩
      · have inner := (List.mem_cons.mp mem).resolve_left (fun eq => by simp [eq,rb] at rv)
        obtain ⟨d,hd,ok⟩ := ih b rb inner
        exact ⟨d,by simp [hd],ok⟩
  have next (xs : List V) : (u::xs).rotateLeft 1 = xs++[u] := by
    cases xs with
    | nil => rfl
    | cons b bs =>
      have big : 1 < (u::b::bs).length := by simp
      simp [List.rotateLeft,not_le.mpr big,Nat.mod_eq_of_lt big]
  obtain ⟨d,hd,ok⟩ := path _ u ru vr [u]
  have old : d ∈ darts ring := by simpa [rot,darts,next] using hd
  rw [show darts ring = (darts f).rotate pre.length from rotate_darts ..] at old
  exact ⟨d,(List.rotate_perm _ _).mem_iff.mp old,ok⟩

theorem mixed_iff_exit {R : Fin n → Bool} {f : Face G} :
    f ∈ mixedFaces G R ↔ ∃ d ∈ darts f.val, R d.1 = true ∧ R d.2 = false := by
  constructor
  · intro hf
    have sep := (Finset.mem_sdiff.mp hf).2
    have neg (b : Bool) : ¬ ∀ v ∈ f.val, R v = b := by
      intro h
      apply sep
      cases b
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v hv => by simp [h v hv]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have i := neg false
    have o := neg true
    push_neg at i o
    exact has_exit R _ (by simpa using i) (by simpa using o)
  · rintro ⟨d,hd,yes,no⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    obtain ⟨a,b⟩ := dart_ends hd
    rcases Finset.mem_union.mp h with h|h
    · have ht := (Finset.mem_filter.mp h).2 _ b
      simp [no] at ht
    · have ht := (Finset.mem_filter.mp h).2 _ a
      simp [yes] at ht

/-- Assign each mixed face a crossing dart leaving the shore. Two different
faces cannot have the same oriented dart. -/
theorem mixed_le_boundary (R : Fin n → Bool) :
    (mixedFaces G R).card ≤ boundaryLength (G := G) R := by
  classical
  let dart (f : ↥(mixedFaces G R)) := (mixed_iff_exit.mp f.property).choose
  have spec (f : ↥(mixedFaces G R)) := (mixed_iff_exit.mp f.property).choose_spec
  let gate (f : ↥(mixedFaces G R)) : Gate G R :=
    ⟨⟨dart f,List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨_,List.mem_toFinset.mp f.val.property,(spec f).1⟩)⟩,mem_crossings.mpr (spec f).2⟩
  have owner (f : ↥(mixedFaces G R)) : faceOf G (gate f).val = f.val := (faceOf_eq G).2 (spec f).1
  have inj : Function.Injective gate := fun a b eq => Subtype.ext
    ((owner a).symm.trans ((congrArg (fun d : Gate G R => faceOf G d.val) eq).trans (owner b)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective gate inj

/-- A primal bond meets exactly as many distinct faces as it has edges.
Thus the dual rim has one outgoing gate on each mixed face. -/
theorem mixed_eq_boundary (R : Fin n → Bool) (ins : ∃ u, R u = true) (out : ∃ u, R u = false)
    (conn : (shoreGraph G R).Preconnected) (op : (shoreGraph G (fun x => !R x)).Preconnected) :
    (mixedFaces G R).card = boundaryLength (G := G) R := by
  have a := euler_le R ins out conn
  have b := euler_le (fun x => !R x) (by simpa using out) (by simpa using ins) op
  have c := card_euler G
  have v := shore_vertex_count R
  have e := shore_edge_count (G := G) R
  have f := shore_face_count (G := G) R
  have ub := mixed_le_boundary (G := G) R
  omega

theorem curvature_of_bond (R : Fin n → Bool) (ins : ∃ u, R u = true) (out : ∃ u, R u = false)
    (conn : (shoreGraph G R).Preconnected) (op : (shoreGraph G (fun x => !R x)).Preconnected) :
    (∑ f ∈ mixedFaces G R, sectors R f) + 6 =
      3*boundaryLength (G := G) R + 2*squaresInside G R :=
  rim_curvature R ins out conn op (mixed_eq_boundary R ins out conn op)

/-- Genuine four-edge cuts always bound disks. -/
theorem curvature_of_four (R : Fin n → Bool) (four : boundaryLength (G := G) R = 4) :
    (mixedFaces G R).card = 4 ∧
    (∑ f ∈ mixedFaces G R, sectors R f) = 6 + 2*squaresInside G R := by
  have yes : ∃ x, R x = true := by
    by_contra! no; simp_all [boundaryLength]
  have no : ∃ x, R x = false := by
    by_contra! yes; simp_all [boundaryLength]
  have conn := connected_of_five R (by omega : boundaryLength (G := G) R ≤ 5)
  have op := connected_of_five (G := G) (fun x => !R x) (by rw [reverse_boundary]; omega)
  have curve := curvature_of_bond R yes no conn op
  exact ⟨(mixed_eq_boundary R yes no conn op).trans four,by omega⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.curvature_of_bond
#print axioms HeZhang.FacialMap.Sphere.Disk.curvature_of_four
