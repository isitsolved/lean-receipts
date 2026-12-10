import HeZhangSphere.Branch600Anchor

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def signedLevel (x : Fin n) : ℤ :=
  if P.part x then -(level P r x : ℤ) else level P r x

/-- The arity is a sum of values depending only on original vertices.
Thus every face cover has the same total arity. -/
theorem facial_arity (q : Face G) :
    (arity P r q : ℤ) = (q.val.map (signedLevel P r)).sum := by
  let L := level P r
  let w := signedLevel P r
  have step {a b} (adj : b ∈ G.neighbors a) (black : P.part a = false) :
      (if L a ≠ L b then (1 : ℤ) else 0) = w a + w b := by
    have white : P.part b = true := by simp [P.cross _ _ adj,black]
    rcases level_step r adj black with h|h <;> simp [L,w,signedLevel,black,white,h]
  have dart (d : Fin n × Fin n) (hd : d ∈ darts q.val) :
      (if L d.1 ≠ L d.2 then (1 : ℤ) else 0) = w d.1 + w d.2 := by
    have adj := (dart_iff (G := G)).mpr ⟨_,List.mem_toFinset.mp q.property,hd⟩
    cases b : P.part d.1 with
    | false => exact step adj b
    | true =>
      have b' : P.part d.2 = false := by simpa [b] using P.cross _ _ adj
      simpa only [ne_comm (a := L d.2),add_comm (w d.2)] using step (G.symmetric _ _ adj) b'
  have count (ds : List (Fin n × Fin n)) (within : ∀ d ∈ ds, d ∈ darts q.val) :
      ((ds.filter (fun d => decide (L d.1 ≠ L d.2))).length : ℤ) =
        ((ds.map Prod.fst).map w).sum + ((ds.map Prod.snd).map w).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have h := dart d (within _ (by simp))
      have j := ih (fun v hv => within _ (by simp [hv]))
      by_cases same : L d.1 = L d.2 <;> simp [List.filter_cons,same] at j h ⊢ <;> omega
  have rot : (q.val.rotateLeft 1).Perm q.val := by
    dsimp only [List.rotateLeft]; split
    · rfl
    · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
  have cnt := count (darts q.val) (fun _ h => h)
  have first : (darts q.val).map Prod.fst = q.val := List.map_fst_zip rot.length_eq.ge
  have last : (darts q.val).map Prod.snd = q.val.rotateLeft 1 := List.map_snd_zip rot.length_eq.le
  rw [first,last,(rot.map w).sum_eq] at cnt
  have deg := degree_eq_twice_arity P r q
  change ((darts q.val).filter (fun d => decide (L d.1 ≠ L d.2))).length = _ at deg
  change _ = (q.val.map w).sum
  omega

noncomputable def faceArity (f : List (Fin n)) : Nat :=
  if h : f ∈ G.faces then arity P r ⟨f,List.mem_toFinset.mpr h⟩ else 0

theorem cover_arity {X : List (List (Fin n))} (mem : ∀ f ∈ X, f ∈ G.faces) (cov : CoversOnce X) :
    ((X.map (faceArity P r)).sum : ℤ) = ((List.finRange n).map (signedLevel P r)).sum := by
  rw [← (cov.map (signedLevel P r)).sum_eq]
  clear cov
  induction X with
  | nil => simp
  | cons f fs ih =>
    have hf := mem f (by simp)
    have a := facial_arity P r ⟨f,List.mem_toFinset.mpr hf⟩
    have tail := ih (fun t ht => mem t (by simp [ht]))
    simp [faceArity,hf,List.flatten_cons,List.map_append,List.sum_append] at a ⊢
    change _ = (List.map (signedLevel P r) f).sum at a
    rw [a]
    simpa using congrArg ((f.map (signedLevel P r)).sum + ·) tail

variable {A B C : List (List (Fin n))}

def classColor (A B : List (List (Fin n))) (q : Face G) : ZMod 3 :=
  if q.val ∈ A then 0 else if q.val ∈ B then 1 else 2

theorem classColor_proper (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (e : Edge G) :
    classColor A B (left G e) ≠ classColor A B (right G e) := by
  let f := left G e
  let g := right G e
  obtain ⟨col,hcol⟩ := face_three_color G
  have ne : f ≠ g := fun eq => hcol e (congrArg col eq)
  have xf : src G e ∈ f.val := (dart_ends ((faceOf_eq G (f := f) (d := e.val)).mp rfl)).1
  have xg : src G e ∈ g.val := (dart_ends ((faceOf_eq G (f := g) (d := reverseDart G e.val)).mp rfl)).2
  have apart {X} (cov : CoversOnce X) (fm : f.val ∈ X) (gm : g.val ∈ X) : False :=
    ne (Subtype.ext (common_vertex_unique (cover_separates cov) fm gm xf xg))
  have mem (q : Face G) : q.val ∈ A ∨ q.val ∈ B ∨ q.val ∈ C := by
    simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp q.property)
  change classColor A B f ≠ classColor A B g
  unfold classColor
  split_ifs with fa ga gb fb ga gb <;>
    first | decide | exact False.elim (apart ac (by assumption) (by assumption)) |
      exact False.elim (apart bc (by assumption) (by assumption)) |
      exact False.elim (apart cc (by have := mem f; tauto) (by have := mem g; tauto))

theorem quota_geometry (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0) :
    A.length = B.length + 2 ∧ B.length = C.length ∧
      2*A.length + B.length = G.faces.length + 2 ∧
      ∃ r : Face G, r.val ∈ A ∧ r.val.length = 4 := by
  have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have c := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have sizes := part.length_eq
  simp only [List.length_append] at sizes
  obtain ⟨f,hf,sq⟩ := List.countP_pos_iff.mp (show 0 < squares A by omega)
  exact ⟨by omega,by omega,by omega,
    ⟨f,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [hf]))⟩,hf,by simpa using sq⟩

/-- Actual arity-zero corners and actual double corners on a face class. -/
noncomputable def slots (k : Nat) (X : List (List (Fin n))) :=
  X.countP (fun f => faceArity P r f == k)

theorem occupancy {X : List (List (Fin n))} (cap : ∀ f ∈ X, faceArity P r f ≤ 2) :
    (X.map (faceArity P r)).sum + slots P r 0 X = X.length + slots P r 2 X := by
  induction X with
  | nil => simp [slots]
  | cons f rest ih =>
    have tail := ih (fun g hg => cap g (by simp [hg]))
    have h := cap f (by simp)
    unfold slots at *
    interval_cases eq : faceArity P r f <;> simp [eq,List.countP_cons] <;> omega

theorem zero_slot_quota (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    slots P r 0 A = 2 + slots P r 2 A + slots P r 0 B ∧
    slots P r 0 B = slots P r 0 C ∧ slots P r 2 B = 0 ∧ slots P r 2 C = 0 := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have OA {X} (hm : ∀ f ∈ X, f ∈ G.faces) := occupancy P r (X := X) (fun f hf => by
    simpa [faceArity,hm f hf] using arity_le_two P r sq ⟨f,List.mem_toFinset.mpr (hm f hf)⟩)
  have nd := part.nodup_iff.mpr (faces_nodup G)
  obtain ⟨ab,_,sepC⟩ := List.pairwise_append.mp nd
  have notB {f} (hf : f ∈ B) : f ∉ A := fun ha => (List.pairwise_append.mp ab).2.2 f ha f hf rfl
  have notC {f} (hf : f ∈ C) : f ∉ A := fun ha => sepC f (List.mem_append_left _ ha) f hf rfl
  have off {X} (hm : ∀ f ∈ X, f ∈ G.faces) (out : ∀ f ∈ X, f ∉ A) : slots P r 2 X = 0 := by
    apply List.countP_eq_zero.mpr
    intro f hf
    let q : Face G := ⟨f,List.mem_toFinset.mpr (hm f hf)⟩
    have h : arity P r q ≠ 2 := by
      intro eq
      have hcol := saddle_root_color P r (classColor A B) (classColor_proper part ac bc cc) (q := q) (by omega)
      simp [classColor,q,out f hf,ra] at hcol
      split at hcol <;> first | exact (by decide : (1 : ZMod 3) ≠ 0) hcol | exact (by decide : (2 : ZMod 3) ≠ 0) hcol
    simpa [faceArity,hm f hf,q] using h
  have oB := off bm (fun _ => notB)
  have oC := off cm (fun _ => notC)
  obtain ⟨ab',bc',_⟩ := quota_geometry part ac bc cc qa qb qc
  have a := cover_arity P r am ac
  have b := cover_arity P r bm bc
  have c := cover_arity P r cm cc
  have a' := OA am
  have b' := OA bm
  have c' := OA cm
  exact ⟨by omega,by omega,oB,oC⟩

end HeZhang.FacialMap.Sphere.Branch600
