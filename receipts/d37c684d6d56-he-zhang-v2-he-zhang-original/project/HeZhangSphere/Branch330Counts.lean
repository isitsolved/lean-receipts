import HeZhangSphere.FoldSaddle
import HeZhangSphere.RootAnchor

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A selected edge has one unit of height difference from black to white. -/
noncomputable def signedLevel (x : Fin n) : ℤ :=
  if P.part x then -(level P r x : ℤ) else level P r x

private theorem split_weight {x y : Fin n} (adj : y ∈ G.neighbors x) :
    (if level P r x ≠ level P r y then (1 : ℤ) else 0) =
      signedLevel P r x + signedLevel P r y := by
  cases h : P.part x
  · have cross := P.cross _ _ adj
    rcases level_step r adj h with e|e <;> simp [signedLevel,cross,h,e]
  · have hy : P.part y = false := by simp [P.cross _ _ adj,h]
    rcases level_step r (G.symmetric _ _ adj) hy with e|e <;> simp [signedLevel,hy,h,e]

private theorem rotate_perm {α} (l : List α) : (l.rotateLeft 1).Perm l := by
  dsimp only [List.rotateLeft]; split
  · rfl
  · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)

/-- A single actual face contributes precisely its selected arity. -/
theorem face_sum (q : Face G) :
    (q.val.map (signedLevel P r)).sum = (Fold.arity P r q : ℤ) := by
  let ds := darts q.val
  let sel (d : Fin n × Fin n) := decide (level P r d.1 ≠ level P r d.2)
  have sum (xs : List (Fin n × Fin n)) (valid : ∀ d ∈ xs, d ∈ ds) :
      ((xs.filter sel).length : ℤ) =
      ((xs.map Prod.fst).map (signedLevel P r)).sum +
        ((xs.map Prod.snd).map (signedLevel P r)).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      have adj := (dart_iff (G := G)).mpr ⟨q.val,List.mem_toFinset.mp q.property,valid d (by simp)⟩
      have w := split_weight P r adj
      have rec := ih (fun t ht => valid t (by simp [ht]))
      by_cases e : level P r d.1 = level P r d.2 <;>
        simp [sel,List.filter_cons,e] at w rec ⊢ <;> omega
  have both := sum ds (fun _ => id)
  have perm := rotate_perm q.val
  have h₁ : ds.map Prod.fst = q.val := List.map_fst_zip perm.length_eq.ge
  have h₂ : ds.map Prod.snd = q.val.rotateLeft 1 := List.map_snd_zip perm.length_eq.le
  rw [h₁,h₂,(perm.map _).sum_eq] at both
  have degree := Fold.degree_eq_twice_arity P r q
  change (ds.filter sel).length = _ at degree
  omega

/-- CoversOnce directly transports integer-level conservation to the caller's
actual color classes, including when two classes have equal cardinality. -/
theorem class_sum (X : List (List (Fin n))) (mem : ∀ f ∈ X, f ∈ G.faces)
    (cov : CoversOnce X) :
    (X.attach.map (fun f => (Fold.arity P r
      ⟨f.val,List.mem_toFinset.mpr (mem f.val f.property)⟩ : ℤ))).sum =
        ((List.finRange n).map (signedLevel P r)).sum := by
  rw [← (cov.map (signedLevel P r)).sum_eq]
  simp_rw [← face_sum]
  simp [List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.face_sum
#print axioms HeZhang.FacialMap.Sphere.Branch330.class_sum
