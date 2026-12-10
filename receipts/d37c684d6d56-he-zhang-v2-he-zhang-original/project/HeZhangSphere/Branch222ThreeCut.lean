import HeZhangSphere.Branch222Peel
import HeZhangSphere.Branch222Profile

namespace HeZhang.FacialMap.Sphere.Branch222
open Seam
variable {n : ℕ} {G : Map n}

private theorem reverse_gates (R : Fin n → Bool) :
    gates G (fun x => !R x) = gates G R := by
  have incl (S : Fin n → Bool) : gates G S ⊆ gates G (fun v => !S v) := by
    intro e he
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
    let d' : Gate G (fun v => !S v) := ⟨reverseDart G d.val,mem_crossings.mpr
      ⟨by change (!S (y d)) = true; simp [y_out d],by change (!S (x d)) = false; simp [x_in d]⟩⟩
    exact Finset.mem_image.mpr ⟨d',Finset.mem_univ _,by change edge (y d) (x d) = edge (x d) (y d); unfold edge; split <;> split <;> simp_all <;> omega⟩
  exact (Finset.eq_of_subset_of_card_le (incl R) (by rw [gates_card,gates_card,reverse_boundary])).symm

/-- Both halves of a nontrivial three-cut peel to a single vertex.
Selecting every new cut and counting the shared initial cut only once gives
exactly one edge per face of the input map. -/
theorem three_cut_face_size (R : Fin n → Bool) (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (other : largeShore (fun v => !R v)) : cfSize G G.faces.length := by
  classical
  let S := fun v => !R v
  obtain ⟨P⟩ := bipartition G
  obtain ⟨U,hU⟩ := peel_inside P R three other
  have tr : boundaryLength (G := G) S = 3 := (reverse_boundary R).trans three
  obtain ⟨V,hV⟩ := peel_inside P S tr (by simpa [S] using big)
  let E := gates G R
  have gc := (gates_card (G := G) R).trans three
  have flip : ∀ v, S v = true → R v = false := by simp [S]
  have uv : Disjoint U V := Finset.disjoint_left.mpr (fun e hu hv => by
    have a := (hU.internal _ hu).2.1
    have b := flip _ (hV.internal _ hv).2.1
    simp [a] at b)
  have separate : Disjoint (U ∪ V) E := by
    apply Finset.disjoint_left.mpr
    intro e h he
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp h with u|v
    · have h := (hU.internal _ u).2
      unfold edge at h; split at h <;> simp [y_out d] at h
    · have h := (hV.internal _ v).2
      unfold edge at h; split at h <;> simp [S,x_in d] at h
  let Uall := (U ∪ V) ∪ E
  have count : Uall.card = G.faces.length := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun x => R x = true)
    simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fin] at h
    have ha : area R + area S = n := by simpa [area,S] using h
    have a := hU.size
    have b := hV.size
    have chi := G.sphere
    rw [dart_count] at chi
    dsimp only [Uall]
    rw [Finset.card_union_of_disjoint separate,Finset.card_union_of_disjoint uv,show E.card = 3 from gc]
    omega
  refine ⟨Uall.toList,Uall.nodup_toList,by simpa using count,?_,?_⟩
  · intro e he
    have mem : e ∈ U ∨ e ∈ V ∨ e ∈ E := by simpa [Uall,or_assoc] using he
    exact mem.elim (fun h => (hU.internal _ h).1)
      (fun h => h.elim (fun hv => (hV.internal _ hv).1) (fun g => by
        obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp g
        have adj := adjacent G d.val
        have ne := unequal G d.val
        change y d ∈ G.neighbors (x d) at adj
        change x d ≠ y d at ne
        unfold edge; split <;> simp_all [G.symmetric _ _ adj] <;> omega))
  · intro M N ag v
    have small {T : Finset (Pair n)} (sub : T ⊆ Uall) : AgreeOn G M N T :=
      fun z h => ag z (Finset.mem_toList.mpr (sub h))
    have g : AgreeOn G M N E := small (Finset.subset_union_right)
    cases c : R v with
    | true => exact hU.fixes M N (small (by intro e he; simp [Uall,he])) (fix_gates P three g) _ c
    | false =>
      have g' : AgreeOn G M N (gates G S) := by rw [reverse_gates]; exact g
      exact hV.fixes M N (small (by intro e he; simp [Uall,he])) (fix_gates P tr g') _ (by simp [S,c])

theorem nontrivial_three_cut {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (R : Fin n → Bool) (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (other : largeShore (fun v => !R v)) : cfSize G (2*A.length+B.length) := by
  rw [←(balanced_sizes part ac bc cc qa qb qc).2.2]
  exact three_cut_face_size R three big other

#print axioms three_cut_face_size
#print axioms nontrivial_three_cut
end HeZhang.FacialMap.Sphere.Branch222
