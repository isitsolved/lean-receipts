import HeZhangSphere.GraphNumbers

namespace HeZhang.FacialMap.GraphModel

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

def boundaryDarts {W : Type*} (f : List W) := f.zip (f.rotateLeft 1)

/-- An oriented spherical cellular presentation. Face boundaries include the
outer face of a plane drawing. Degrees, deletion connectivity and Euler's
equation use the underlying mathlib simple graph. -/
structure PlaneInput (H : SimpleGraph V) [DecidableRel H.Adj] where
  order : 4 ≤ Fintype.card V
  cubic : ∀ x, H.degree x = 3
  connected : ∀ S : Finset V, S.card ≤ 2 → (H.induce ((↑S : Set V)ᶜ)).Preconnected
  faces : List (List V)
  facial : ∀ f ∈ faces, f.Nodup ∧ (f.length = 4 ∨ f.length = 6)
  uniqueDarts : (faces.flatMap boundaryDarts).Nodup
  incidence : ∀ x y, (x,y) ∈ faces.flatMap boundaryDarts ↔ H.Adj x y
  euler : Fintype.card V + faces.length = H.edgeFinset.card + 2

theorem map_boundaryDarts {U W : Type*} (e : U → W) (f : List U) :
    boundaryDarts (f.map e) = (boundaryDarts f).map (Prod.map e e) := by
  have h : (f.map e).rotateLeft 1 = (f.rotateLeft 1).map e := by
    by_cases short : f.length ≤ 1 <;> simp [List.rotateLeft,short,List.map_drop,List.map_take]
  unfold boundaryDarts
  rw [h,List.zip_map]

variable {n : ℕ} (P : PlaneInput H) (e : V ≃ Fin n)

noncomputable def neigh (H : SimpleGraph V) [DecidableRel H.Adj] (e : V ≃ Fin n)
    (x : Fin n) := (H.neighborFinset (e.symm x)).toList.map e

theorem mem_neigh {x y : Fin n} :
    y ∈ neigh H e x ↔ H.Adj (e.symm x) (e.symm y) := by
  simp [neigh,Equiv.apply_eq_iff_eq_symm_apply]

theorem nd_neigh (x : Fin n) : (neigh H e x).Nodup :=
  List.Nodup.map e.injective (Finset.nodup_toList _)

theorem renamed_connected
    (connected : ∀ S : Finset V, S.card ≤ 2 → (H.induce ((↑S : Set V)ᶜ)).Preconnected)
    (s : List (Fin n)) (hs : s.length ≤ 2)
    (x y : Fin n) (hx : x ∉ s) (hy : y ∉ s) :
    Reach (fun a b => b ∈ neigh H e a) s x y := by
  let S := (s.map e.symm).toFinset
  have avoid (v : V) : v ∈ (↑S : Set V)ᶜ ↔ e v ∉ s := by
    change v ∉ (s.map e.symm).toFinset ↔ _
    simp [Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_apply_eq]
  let a : ↥((↑S : Set V)ᶜ) := ⟨e.symm x,(avoid _).2 (by simpa using hx)⟩
  let b : ↥((↑S : Set V)ᶜ) := ⟨e.symm y,(avoid _).2 (by simpa using hy)⟩
  have small : S.card ≤ 2 := (List.toFinset_card_le _).trans (by simpa using hs)
  obtain ⟨w⟩ := connected S small a b
  have along {u v : ↥((↑S : Set V)ᶜ)} (w : (H.induce ((↑S : Set V)ᶜ)).Walk u v)
      (h : Reach (fun a b => b ∈ neigh H e a) s x (e u)) :
      Reach (fun a b => b ∈ neigh H e a) s x (e v) := by
    induction w with
    | nil => exact h
    | @cons u z v uz _ ih =>
      exact ih (.step h ((mem_neigh e).2 (by simpa using (show H.Adj u.val z.val from uz)))
        ((avoid _).1 z.property))
  simpa [b] using along w (by simpa [a] using
    (Reach.start (adj := fun a b => b ∈ neigh H e a) hx))

theorem renamed_embedding (faces : List (List V))
    (uniqueDarts : (faces.flatMap boundaryDarts).Nodup)
    (incidence : ∀ x y, (x,y) ∈ faces.flatMap boundaryDarts ↔ H.Adj x y) :
    ((faces.map (List.map e)).flatMap darts).Perm
      ((List.finRange n).flatMap fun v => (neigh H e v).map (v, ·)) := by
  have mapped : (faces.map (List.map e)).flatMap darts =
      (faces.flatMap boundaryDarts).map (Prod.map e e) := by
    simp only [List.flatMap_map,List.map_flatMap,Function.comp_def]
    exact List.flatMap_congr (fun f _ => map_boundaryDarts e f)
  rw [mapped]
  apply (List.perm_ext_iff_of_nodup (uniqueDarts.map (e.prodCongr e).injective) ?_).2
  · rintro ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hd,eq⟩ := List.mem_map.mp h
      cases eq
      exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr
        ⟨_,(mem_neigh e).2 (by simpa using (incidence u v).1 hd),rfl⟩⟩
    · intro h
      obtain ⟨_,_,hd⟩ := List.mem_flatMap.mp h
      obtain ⟨_,ha,eq⟩ := List.mem_map.mp hd
      cases eq
      exact List.mem_map.mpr ⟨_,(incidence _ _).2 ((mem_neigh e).1 ha),by simp⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      exact List.Nodup.map (fun a b h => congrArg Prod.snd h) (nd_neigh e v)
    · apply (List.nodup_finRange n).imp
      intro x y ne a ha b hb eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ne (congrArg Prod.fst eq)

/-- Number the arbitrary finite vertex type only after supplying the graph
and its oriented facial embedding. -/
noncomputable def toMap : Map n where
  neighbors := neigh H e
  simple x := ⟨nd_neigh e x,fun h => H.loopless _ ((mem_neigh e).1 h)⟩
  symmetric _ _ h := (mem_neigh e).2 ((mem_neigh e).1 h).symm
  cubic x := by simpa [neigh,SimpleGraph.card_neighborFinset_eq_degree] using P.cubic (e.symm x)
  order := by simpa [Fintype.card_congr e] using P.order
  connected := renamed_connected e P.connected
  faces := P.faces.map (List.map e)
  facial fs h := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact ⟨(P.facial f hf).1.map e.injective,by simpa using (P.facial f hf).2⟩
  embedding := renamed_embedding e P.faces P.uniqueDarts P.incidence
  sphere := by
    have hlen := (renamed_embedding e P.faces P.uniqueDarts P.incidence).length_eq
    have cub (l : List (Fin n)) :
        (l.flatMap fun x => (neigh H e x).map (x, ·)).length = 3*l.length := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp [neigh,SimpleGraph.card_neighborFinset_eq_degree,P.cubic] at ih ⊢
        omega
    rw [cub,List.length_finRange] at hlen
    have deg := H.sum_degrees_eq_twice_card_edges
    simp only [P.cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] at deg
    have hcard : Fintype.card V = n := by simpa using Fintype.card_congr e
    have eu := P.euler
    simp only [List.length_map]
    omega

def graphIso : H ≃g graph (toMap P e) where
  toEquiv := e
  map_rel_iff' := by intro x y; change _ ∈ neigh H e _ ↔ _; simp [mem_neigh]

end HeZhang.FacialMap.GraphModel

#print axioms HeZhang.FacialMap.GraphModel.toMap
#print axioms HeZhang.FacialMap.GraphModel.graphIso
