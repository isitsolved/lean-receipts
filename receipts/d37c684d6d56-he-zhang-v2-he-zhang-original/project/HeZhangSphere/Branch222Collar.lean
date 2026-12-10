import HeZhangSphere.Branch222Seams
import HeZhangSphere.SeamPeel

namespace HeZhang.FacialMap.Sphere.Branch222
open Seam
variable {n : ℕ} {G : Map n}

private theorem propagates (M N : Perfect G) {v e a b : Fin n}
    (opts : ∀ w ∈ G.neighbors v, w = e ∨ w = a ∨ w = b)
    (fixed : M.mate v = e ↔ N.mate v = e) (diff : M.mate v ≠ N.mate v) :
    M.mate a ≠ N.mate a ∧ M.mate b ≠ N.mate b := by
  have l : M.mate (M.mate v) ≠ N.mate (M.mate v) := by
    intro h
    exact diff ((Function.LeftInverse.injective N.invol) (h.symm.trans (M.invol v) |>.trans (N.invol v).symm))
  have r : M.mate (N.mate v) ≠ N.mate (N.mate v) := by
    intro h
    exact diff (((Function.LeftInverse.injective M.invol) ((h.trans (N.invol v)).trans (M.invol v).symm))).symm
  have m := opts _ (M.adjacent v)
  have t := opts _ (N.adjacent v)
  rcases m with hm|hm|hm <;> rcases t with hn|hn|hn <;> simp_all

private theorem rotation_constant {α : Type} [Fintype α] (size : Fintype.card α = 3)
    (rot : α ≃ α) (moves : ∀ i, rot i ≠ i) (bad : α → Prop)
    (fwd : ∀ i, bad i → bad (rot i)) (good : ∃ i, ¬ bad i) : ∀ i, ¬bad i := by
  classical
  let S := Finset.univ.filter bad
  have sub : S.image rot ⊆ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨by simp,fwd _ (Finset.mem_filter.mp hi).2⟩
  have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective S rot.injective).ge
  have inv (i) : bad (rot i) → bad i := by
    intro h
    have hi : rot i ∈ S := Finset.mem_filter.mpr ⟨by simp,h⟩
    rw [←eq] at hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    exact rot.injective he ▸ (Finset.mem_filter.mp hj).2
  intro d hd
  obtain ⟨e,he⟩ := good
  have m (i) := moves i
  have nd : [d,rot d,e,rot e].Nodup := by
    have hd' := fwd _ hd
    have he' : ¬ bad (rot e) := fun h => he (inv _ h)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    exact ⟨⟨(m _).symm,fun h => he (h ▸ hd),fun h => he' (h ▸ hd)⟩,
      ⟨⟨fun h => he (h ▸ hd'),fun h => he' (h ▸ hd')⟩,⟨(m _).symm,id⟩⟩⟩
  have bound := Finset.card_le_univ [d,rot d,e,rot e].toFinset
  rw [List.toFinset_card_of_nodup nd,size] at bound
  exact (by decide : ¬ 4 ≤ 3) bound

/-- Equality across the two bounding three-cuts determines all six
matching partners in the hexagonal collar, for every diameter. -/
theorem collar_agreement (P : Bipartition G) {R : Fin n → Bool} (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (t : ∀ d : Gate G R, Strip d) (M N : Perfect G)
    (outer : ∀ d : Gate G R, M.mate (x d) = y d ↔ N.mate (x d) = y d)
    (inner : ∀ d : Gate G R, M.mate (t d).inner = deepNeighbor t d ↔ N.mate (t d).inner = deepNeighbor t d) :
    ∀ d : Gate G R, M.mate (x d) = N.mate (x d) ∧ M.mate (t d).inner = N.mate (t d).inner := by
  classical
  let bad (d : Gate G R) := M.mate (x d) ≠ N.mate (x d)
  have fromPort (d : Gate G R) (h : bad d) :=
    propagates M N (fun _ a => port_neighbors three t d a) (outer d) h
  have fromInner (d : Gate G R) (h : M.mate (t d).inner ≠ N.mate (t d).inner) :=
    propagates M N (fun _ a => (inner_neighbors P three big t d a).elim (fun z => Or.inr (.inl z))
      (fun hz => hz.elim (fun z => Or.inr (.inr z)) Or.inl)) (inner d) h
  have fwd (d) (h : bad d) : bad (rotation t d) := (fromInner d (fromPort d h).1).2
  have tight := three_cut_tight P R three M
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (matchedPorts M R).card by omega)
  obtain ⟨ru,out⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hu).2
  let d : Gate G R := ⟨dartOf G (M.adjacent u),mem_crossings.mpr ⟨ru,by simpa using out⟩⟩
  have ex : M.mate (x d) = y d := rfl
  have clear := rotation_constant ((Fintype.card_coe _).trans three) (rotation t)
    (fun i => (t i).moved) bad fwd ⟨d,fun h => h (ex.trans ((outer d).mp ex).symm)⟩
  intro i
  exact ⟨not_ne_iff.mp (clear i),not_ne_iff.mp (fun h => clear i (fromInner i h).1)⟩

#print axioms collar_agreement
end HeZhang.FacialMap.Sphere.Branch222
