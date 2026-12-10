import HeZhangSphere.Branch600Short

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}
variable {A B C : List (List (Fin n))}

/-- Actual primal shores separated only along BC edges. Both shores
contain more than four original vertices. -/
structure FourSeam (G : Map n) (A : List (List (Fin n))) (S : Fin n → Bool) : Prop where
  four : boundaryLength (G := G) S = 4
  bc : ∀ e ∈ Seam.gateEdges G S, (left G e).val ∉ A ∧ (right G e).val ∉ A
  inside : 4 < (Seam.vertices S).card
  outside : 4 < (Seam.vertices (fun v => !S v)).card

theorem rim_constant {α β : Type} (L : α → β) (f : List α)
    (flat : ∀ d ∈ darts f, L d.1 = L d.2) {a b} (ha : a ∈ f) (hb : b ∈ f) :
    L a = L b := by
  have chain (x t : α) (xs : List α)
      (h : ∀ d ∈ (x :: xs).zip (xs ++ [t]), L d.1 = L d.2) :
      ∀ y ∈ x :: xs, L x = L y := by
    induction xs generalizing x with
    | nil => simp
    | cons v vs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · rfl
      · exact (h (x,v) (by simp [List.zip])).trans
          (ih v (fun d hd => h d (by simpa [List.zip] using Or.inr hd)) y mem)
  cases f with
  | nil => simp at ha
  | cons x xs =>
    have rot : (x::xs).rotateLeft 1 = xs ++ [x] := by cases xs <;> simp [List.rotateLeft,Nat.mod_eq_of_lt]
    rw [darts,rot] at flat
    exact (chain x x xs flat a ha).symm.trans (chain x x xs flat b hb)

theorem class_uniform {S : Fin n → Bool}
    (avoid : ∀ e ∈ Seam.gateEdges G S, (left G e).val ∉ A ∧ (right G e).val ∉ A)
    {g : Face G} (ga : g.val ∈ A) {u v} (ug : u ∈ g.val) (vg : v ∈ g.val) : S u = S v := by
  apply rim_constant S g.val _ ug vg
  intro d dg
  let D : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g.val,List.mem_toFinset.mp g.property,dg⟩)⟩
  have owner : faceOf G D = g := (faceOf_eq G).mpr dg
  by_cases lt : d.1 < d.2
  · let e : Edge G := ⟨D,lt⟩
    exact Classical.byContradiction (fun ne => (avoid e ((Seam.gateEdges_iff e).mpr ne)).1 (by change (faceOf G D).val ∈ A; rw [owner]; exact ga))
  · let e : Edge G := ⟨reverseDart G D,lt_of_le_of_ne (le_of_not_gt lt) (unequal G D).symm⟩
    have rightE : right G e = g := owner
    exact Classical.byContradiction (fun ne => (avoid e ((Seam.gateEdges_iff e).mpr (Ne.symm ne))).2 (rightE ▸ ga))

theorem six_of_small_face (part : (A ++ B ++ C).Perm G.faces) (qb : squares B = 0) (qc : squares C = 0)
    (g : Face G) (out : g.val ∉ A) : g.val.length = 6 := by
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  have not4 {X : List (List (Fin n))} (h : squares X = 0) (m : g.val ∈ X) : g.val.length ≠ 4 := by
    have q := List.countP_eq_zero.mp h _ m
    simpa using q
  have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  rcases List.mem_append.mp mem with ab|c
  · exact len.resolve_left (not4 qb ((List.mem_append.mp ab).resolve_left out))
  · exact len.resolve_left (not4 qc c)

theorem seal_forces_four (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (a : Anchored P r p f x y)
    (h : BalancedLevel P r s f x y k) : FourSeam G A (pureShore s (!s r)) := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  let S := pureShore s (!s r)
  have six := (a.exact_six P r part ac bc cc qa qb qc sq h).1
  obtain ⟨four,avoid⟩ := bicolored_four P r part ac bc cc ra a sq h six
  have am {l} (la : l ∈ A) : l ∈ G.faces := part.mem_iff.mp (by simp [la])
  have count := h.class_corners P r a (fun _ m => am m) ac six
  let T := A.filter (fun l => faceMass P R l == 1)
  obtain ⟨g,t,eq⟩ := List.length_eq_two.mp (show T.length = 2 from count)
  have ndA := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
  have nd : T.Nodup := ndA.filter _
  rw [eq] at nd
  have gt : g ≠ t := by simpa using nd
  have live {l} (lt : l ∈ T) : l ∈ A ∧ l.toFinset ⊆ Seam.vertices S := by
    obtain ⟨la,one⟩ := List.mem_filter.mp lt
    let j : Face G := ⟨l,List.mem_toFinset.mpr (am la)⟩
    have yes : ∃ v ∈ l, R v = true := by
      by_contra! no
      have zero : faceMass P R l = 0 := by
        unfold faceMass
        rw [List.map_congr_left (fun v m => by simp [no v m] : ∀ v ∈ l, (if R v then spin P v else 0) = (fun _ => (0 : ℤ)) v)]
        simp
      simp [zero] at one
    obtain ⟨v,vm,rv⟩ := yes
    have ps : S v = true := decide_eq_true (of_decide_eq_true rv).2
    exact ⟨la,fun w m => Finset.mem_filter.mpr ⟨by simp, (class_uniform (g := j) avoid la (List.mem_toFinset.mp m) vm).trans ps⟩⟩
  have gm := live (show g ∈ T by simp [eq])
  have tm := live (show t ∈ T by simp [eq])
  have dis : Disjoint g.toFinset t.toFinset := Finset.disjoint_left.mpr (fun v vg vt =>
    gt (common_vertex_unique (cover_separates ac) gm.1 tm.1 (List.mem_toFinset.mp vg) (List.mem_toFinset.mp vt)))
  have size := Finset.card_le_card (Finset.union_subset gm.2 tm.2)
  have gl := G.facial _ (am gm.1)
  have tl := G.facial _ (am tm.1)
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup gl.1,List.toFinset_card_of_nodup tl.1] at size
  refine ⟨four,avoid,by change 4 < (Seam.vertices S).card; rcases gl.2 with e|e <;> rcases tl.2 with j|j <;> omega,?_⟩
  let mask (w : Fin n) : Nat := if w = x then 1 else 0
  have bound : BoundaryAt s mask 0 := by
    intro e d
    have exc : ¬atVertex x e := by
      intro inc
      apply d (h.sealed e (Finset.mem_filter.mpr ⟨by simp,?_⟩))
      simp only [anchoredPotential,anchor_load,if_pos inc]
      rcases a.layers.binary e with z|z <;> rw [z] <;> positivity
    have ends := not_or.mp exc
    simp [mask,ends]
  have pure := strict_off_level bound (by simp [mask] : mask x ≠ 0) a.rootVertex
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨i,ri⟩ := L.corners _ a.rootVertex
  obtain ⟨j,ji⟩ := (by decide : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i) i
  let z := L.face j
  have zr : z ≠ r := by rw [←ri]; exact fun e => ji (L.faces e)
  have za : z.val ∉ A := fun m => zr (Subtype.ext (common_vertex_unique (cover_separates ac) m ra (L.incident j) a.rootVertex))
  have zl := six_of_small_face part qb qc z za
  have sub : z.val.toFinset ⊆ Seam.vertices (fun v => !S v) := by
    intro v vm
    have out : S v = false := by
      cases m : S v
      · rfl
      · have bad := (pure z (L.incident j)).symm.trans ((of_decide_eq_true m : Strict s (!s r) v) z (List.mem_toFinset.mp vm))
        cases sr : s r <;> simp [sr] at bad
    simp [Seam.vertices,out]
  have limit := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp z.property)).1,zl] at limit
  change 4 < (Seam.vertices (fun v => !S v)).card
  omega

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.seal_forces_four
