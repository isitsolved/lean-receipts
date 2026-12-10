import HeZhangSphere.Branch330Counts

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n}

private theorem exclusive {A B C : List (List (Fin n))} (p : (A ++ B ++ C).Perm G.faces) :
    (∀ f ∈ A, f ∉ B) ∧ (∀ f ∈ A, f ∉ C) ∧ (∀ f ∈ B, f ∉ C) := by
  have nd := p.nodup_iff.mpr (faces_nodup G)
  obtain ⟨ab,_,ds⟩ := List.pairwise_append.mp nd
  exact ⟨fun f a b => (List.pairwise_append.mp ab).2.2 _ a _ b rfl,
    fun f a c => ds _ (List.mem_append_left _ a) _ c rfl,
    fun f b c => ds _ (List.mem_append_right _ b) _ c rfl⟩

private def label (A B : List (List (Fin n))) (f : Face G) : ZMod 3 :=
  if f.val ∈ A then 0 else if f.val ∈ B then 1 else 2

private theorem label_proper {A B C : List (List (Fin n))} (p : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (e : Edge G) :
    label A B (left G e) ≠ label A B (right G e) := by
  have lx : src G e ∈ (left G e).val :=
    (dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))).1
  have rx : src G e ∈ (right G e).val :=
    (dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))).2
  obtain ⟨col,proper⟩ := face_three_color G
  have apart {X} (cov : CoversOnce X) (hl : (left G e).val ∈ X) (hr : (right G e).val ∈ X) : False :=
    proper e (congrArg col (Subtype.ext (common_vertex_unique (cover_separates cov) hl hr lx rx)))
  have other (f : Face G) (ha : f.val ∉ A) (hb : f.val ∉ B) : f.val ∈ C := by
    have := p.mem_iff.mpr (List.mem_toFinset.mp f.property)
    simpa [ha,hb] using this
  unfold label
  split_ifs <;> first | decide | exact False.elim (apart ac (by assumption) (by assumption)) |
    exact False.elim (apart bc (by assumption) (by assumption)) |
    exact False.elim (apart cc (other _ (by assumption) (by assumption)) (other _ (by assumption) (by assumption)))

noncomputable def valence (P : Bipartition G) (r : Face G) (f : List (Fin n)) : ℕ :=
  if h : f ∈ G.faces then Fold.arity P r ⟨f,List.mem_toFinset.mpr h⟩ else 0

theorem sum_valence (P : Bipartition G) (r : Face G) (X : List (List (Fin n)))
    (mem : ∀ f ∈ X, f ∈ G.faces) (cov : CoversOnce X) :
    ((X.map (valence P r)).sum : ℤ) = ((List.finRange n).map (signedLevel P r)).sum := by
  rw [← class_sum P r X mem cov]
  have eq : ∀ f : {a // a ∈ X}, (Fold.arity P r ⟨f.val,List.mem_toFinset.mpr (mem _ f.property)⟩ : ℤ)
      = (valence P r f.val : ℤ) := by intro f; simp [valence,mem _ f.property]
  simp_rw [eq]
  simp [List.map_map,Function.comp_def]

private theorem slots (xs : List ℕ) (bound : ∀ i ∈ xs, i ≤ 2) :
    xs.sum + xs.count 0 = xs.length + xs.count 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have b := bound x (by simp)
    have rec := ih (fun y hy => bound y (by simp [hy]))
    interval_cases x <;> simp [List.count_cons] <;> omega

/-- z_X counts all zero-arity faces, including the root. The still-free
parameter z_C occurs on every side of the exact balance equations. -/
theorem profile {A B C : List (List (Fin n))} (p : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (P : Bipartition G) (r : Face G) (ar : r.val ∈ A) (sq : r.val.length = 4) :
    let v := valence P r
    (A.map v).count 0 = (C.map v).count 0 + (A.map v).count 2 + 1 ∧
    (B.map v).count 0 = (C.map v).count 0 + 1 ∧
    (B.map v).count 2 = 0 ∧ (C.map v).count 2 = 0 := by
  let v := valence P r
  have memA : ∀ f ∈ A, f ∈ G.faces := fun f hf => p.mem_iff.mp (by simp [hf])
  have memB : ∀ f ∈ B, f ∈ G.faces := fun f hf => p.mem_iff.mp (by simp [hf])
  have memC : ∀ f ∈ C, f ∈ G.faces := fun f hf => p.mem_iff.mp (by simp [hf])
  have sa := sum_valence P r A memA ac
  have sb := sum_valence P r B memB bc
  have sc := sum_valence P r C memC cc
  have va : ∀ f, v f ≤ 2 := by
    intro f; unfold v valence; split
    · exact Fold.arity_le_two P r sq _
    · decide
  have count (X : List (List (Fin n))) := slots (X.map v) (by simpa using fun f (_ : f ∈ X) => va f)
  have no {f} (hf : f ∈ G.faces) (ha : f ∉ A) : v f ≠ 2 := by
    intro e
    let t : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
    have ht : 2 ≤ Fold.arity P r t := by simpa [v,valence,hf,t] using e.ge
    have lab := Fold.saddle_root_color P r (label A B) (label_proper p ac bc cc) ht
    by_cases hb : f ∈ B <;> simp [label,t,ha,hb,ar] at lab
    all_goals revert lab; decide
  obtain ⟨ab,ax,_⟩ := exclusive p
  have zb : (B.map v).count 2 = 0 := List.count_eq_zero.mpr (by
    intro h; obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
    exact no (memB _ hf) (fun h => ab _ h hf) eq)
  have zc : (C.map v).count 2 = 0 := List.count_eq_zero.mpr (by
    intro h; obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
    exact no (memC _ hf) (fun h => ax _ h hf) eq)
  have a := color_incidence G A memA ac
  have b := color_incidence G B memB bc
  have c := color_incidence G C memC cc
  have a' := count A
  have b' := count B
  have c' := count C
  simp only [List.length_map] at a' b' c'
  change (↑(A.map v).sum : ℤ) = _ at sa
  change (↑(B.map v).sum : ℤ) = _ at sb
  change (↑(C.map v).sum : ℤ) = _ at sc
  change (A.map v).count 0 = (C.map v).count 0 + (A.map v).count 2 + 1 ∧ (B.map v).count 0 = (C.map v).count 0 + 1 ∧ _
  exact ⟨by omega,by omega,zb,zc⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.profile
