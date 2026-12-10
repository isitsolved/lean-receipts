import HeZhang.ClarTransport
import HeZhang.FriesPacking

namespace HeZhang.FacialMap

variable {n : Nat} {G : Map n}

def ColorTouch (pool : List (List (Fin n))) (x y : Fin n) :=
  ∃ f ∈ pool, Touch f x y

def ColorPair (A B : List (List (Fin n))) (x y : Fin n) :=
  ColorTouch A x y ∧ ColorTouch B x y

private theorem touch_symm {f : List (Fin n)} {x y} (h : Touch f x y) : Touch f y x := h.symm

private theorem colorTouch_symm {A : List (List (Fin n))} {x y} (h : ColorTouch A x y) :
    ColorTouch A y x := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,touch_symm h⟩

theorem colorPair_symm {A B : List (List (Fin n))} {x y} (h : ColorPair A B x y) :
    ColorPair A B y x := ⟨colorTouch_symm h.1,colorTouch_symm h.2⟩

private theorem pair_at (A B : List (List (Fin n)))
    (aMem : ∀ f ∈ A, f ∈ G.faces) (bMem : ∀ f ∈ B, f ∈ G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (x : Fin n) :
    ∃ y, ColorPair A B x y := by
  have allx : x ∈ List.finRange n := by simp [List.finRange,List.mem_ofFn]
  obtain ⟨f,hf,xf⟩ := List.mem_flatten.mp (ac.mem_iff.mpr allx)
  obtain ⟨g,hg,xg⟩ := List.mem_flatten.mp (bc.mem_iff.mpr allx)
  obtain ⟨y,fy,gy⟩ := common_edge_at_vertex (aMem f hf) (bMem g hg) xf xg
  exact ⟨y,⟨f,hf,fy⟩,⟨g,hg,gy⟩⟩

theorem triple_impossible {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) {x y : Fin n} :
    ¬ (ColorTouch A x y ∧ ColorTouch B x y ∧ ColorTouch C x y) := by
  rintro ⟨⟨f,hf,tf⟩,⟨g,hg,tg⟩,⟨h,hh,th⟩⟩
  have nd := part.nodup_iff.mpr (faces_nodup G)
  obtain ⟨ab,_,apartC⟩ := List.pairwise_append.mp nd
  have fg : f ≠ g := (List.pairwise_append.mp ab).2.2 _ hf _ hg
  have fh : f ≠ h := apartC _ (List.mem_append_left _ hf) _ hh
  have gh : g ≠ h := apartC _ (List.mem_append_right _ hg) _ hh
  have owners {w} (hw : w ∈ G.faces) (t : Touch w x y) :
      w = owner G x y ∨ w = owner G y x := t.imp
        (fun d => (owner_of_mem G hw d).symm) (fun d => (owner_of_mem G hw d).symm)
  have of' := owners (part.mem_iff.mp (by simp [hf])) tf
  have og := owners (part.mem_iff.mp (by simp [hg])) tg
  have oh := owners (part.mem_iff.mp (by simp [hh])) th
  rcases of' with e|e <;> rcases og with d|d <;> rcases oh with t|t <;>
    first | exact fg (e.trans d.symm) | exact fh (e.trans t.symm) | exact gh (d.trans t.symm)

private theorem unique_pair {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {x u v : Fin n} (pu : ColorPair A B x u) (pv : ColorPair A B x v) : u = v := by
  have amem : ∀ f ∈ A, f ∈ G.faces := fun f hf => part.mem_iff.mp (by simp [hf])
  have bmem : ∀ f ∈ B, f ∈ G.faces := fun f hf => part.mem_iff.mp (by simp [hf])
  have cmem : ∀ f ∈ C, f ∈ G.faces := fun f hf => part.mem_iff.mp (by simp [hf])
  obtain ⟨s,as',cs⟩ := pair_at A C amem cmem ac cc x
  obtain ⟨t,bt,ct⟩ := pair_at B C bmem cmem bc cc x
  have ns : ∀ {z}, ColorPair A B x z → z ≠ s := by
    rintro z ⟨az,bz⟩ rfl
    exact triple_impossible part ⟨az,bz,cs⟩
  have nt : ∀ {z}, ColorPair A B x z → z ≠ t := by
    rintro z ⟨az,bz⟩ rfl
    exact triple_impossible part ⟨az,bz,ct⟩
  have st : s ≠ t := fun e => triple_impossible part ⟨e ▸ as',bt,ct⟩
  have neighbor {P z} (pm : ∀ f ∈ P, f ∈ G.faces) (hit : ColorTouch P x z) : z ∈ G.neighbors x := by
    obtain ⟨f,hf,ht⟩ := hit
    exact touch_adj (pm f hf) ht
  apply Classical.byContradiction
  intro uv
  have nd : [u,v,s,t].Nodup := by simp [List.nodup_cons,uv,ns pu,ns pv,nt pu,nt pv,st]
  have cap := packing_length _ (G.neighbors x) nd (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact neighbor amem pu.1
    · exact neighbor amem pv.1
    · exact neighbor amem as'
    · exact neighbor bmem bt)
  simp [G.cubic] at cap

/-- The matching between face classes A and B uses actual graph edges.
Both classes alternate with respect to this one matching. -/
theorem color_pair_matching {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) :
    ∃ M : Perfect G, (∀ x, ColorPair A B x (M.mate x)) ∧
      ∀ f ∈ A ++ B, alternating M f := by
  have aMem : ∀ f ∈ A, f ∈ G.faces := fun f hf => part.mem_iff.mp (by simp [hf])
  have bMem : ∀ f ∈ B, f ∈ G.faces := fun f hf => part.mem_iff.mp (by simp [hf])
  have ex := pair_at A B aMem bMem ac bc
  let mate (x : Fin n) := Classical.choose (ex x)
  have pair (x) : ColorPair A B x (mate x) := Classical.choose_spec (ex x)
  let M : Perfect G := {
    mate := mate
    adjacent := fun x => by
      obtain ⟨f,hf,d⟩ := (pair x).1
      exact touch_adj (aMem f hf) d
    invol := fun x => unique_pair part ac bc cc (pair (mate x)) (colorPair_symm (pair x)) }
  refine ⟨M,pair,?_⟩
  have alt {P : List (List (Fin n))} (pc : CoversOnce P) (uses : ∀ x, ColorTouch P x (mate x))
      {f} (hf : f ∈ P) : alternating M f := by
    intro x hx
    obtain ⟨g,hg,t⟩ := uses x
    have xg : x ∈ g := t.elim (fun h => (dart_ends h).1) (fun h => (dart_ends h).2)
    have eq := common_vertex_unique (cover_separates pc) hf hg hx xg
    subst g
    rcases t with t|t
    · exact ⟨_,t,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,t,Or.inr ⟨rfl,rfl⟩⟩
  intro f hf
  exact (List.mem_append.mp hf).elim (alt ac (fun x => (pair x).1)) (alt bc (fun x => (pair x).2))

theorem clar_fries_attained {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) :
    faceSize G true A.length ∧ faceSize G false (A.length + B.length) := by
  obtain ⟨M,_,alts⟩ := color_pair_matching part ac bc cc
  have aNd := (List.pairwise_append.mp ((List.pairwise_append.mp
    (part.nodup_iff.mpr (faces_nodup G))).1)).1
  have abNd := (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1
  have good {f} (hf : f ∈ A ++ B) := And.intro
    (part.mem_iff.mp (List.mem_append_left C hf)) (alts f hf)
  constructor
  · exact ⟨M,A,aNd,rfl,fun f hf => good (List.mem_append_left B hf),fun _ => cover_separates ac⟩
  · exact ⟨M,A ++ B,abNd,List.length_append,fun _ hf => good hf,by simp⟩

/-- Exact Clar and Fries numbers for any ordered facial three-color partition
of the given map, with neither extremal value supplied as an assumption. -/
theorem exact_colored_face_numbers {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (bc' : C.length ≤ B.length) :
    greatestSize (faceSize G true) A.length ∧
    greatestSize (faceSize G false) (A.length + B.length) := by
  obtain ⟨clar,fries⟩ := clar_fries_attained part ac bc cc
  exact ⟨⟨clar,clar_le_largest_class G A B C part ac bc cc ab bc'⟩,
    ⟨fries,fries_le_two_colors A B C part ac bc cc ab bc'⟩⟩

#print axioms color_pair_matching
#print axioms exact_colored_face_numbers

end HeZhang.FacialMap
