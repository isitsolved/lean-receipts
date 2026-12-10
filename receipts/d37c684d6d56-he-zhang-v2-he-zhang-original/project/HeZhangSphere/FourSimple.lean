import HeZhangSphere.FourChord

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

theorem adjacent_of_incident_faces {u : Fin n} {a b : Face G}
    (ua : u ∈ a.val) (ub : u ∈ b.val) (ne : a ≠ b) : Adjacent a b := by
  obtain ⟨e,_,h⟩ := incident_dual_edge ua ub ne
  exact adjacent_of_pair ne h

theorem four_chords_absent {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d})
    (hs : sides h = {d,a}) (large : 2 < (vertices R).card)
    (other : 2 < (vertices (fun v => !R v)).card)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) : ¬Adjacent a c ∧ ¬Adjacent b d := by
  constructor
  · intro hit
    rcases chord_four four distinct EG es fs gs hs hit with small|small|h
    · omega
    · omega
    · exact noThree h
  · intro hit
    have rot : [b,c,d,a].Nodup := by
      rw [show [b,c,d,a] = [b,c,d] ++ [a] by rfl]
      apply List.Perm.nodup ((List.perm_append_comm (l₁ := [a]) (l₂ := [b,c,d])))
      exact distinct
    have gates : gateEdges G R = {f,g,h,e} := by
      rw [EG]; ext k; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    rcases chord_four four rot gates fs gs hs es hit with small|small|h
    · omega
    · omega
    · exact noThree h

private theorem incidence_disjoint_of_nondiagonal {x : Fin n} {e f : Edge G} {a b c d : Face G}
    (ac : a ≠ c) (noc : ¬Adjacent a c) (es : sides e = {a,b}) (fs : sides f = {c,d})
    (xe : atVertex x e) (xf : atVertex x f) : False :=
  noc (adjacent_of_incident_faces (end_on_side xe (by simp [es])) (end_on_side xf (by simp [fs])) ac)

theorem gate_matching_of_no_diagonal {R : Fin n → Bool} {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d}) (hs : sides h = {d,a})
    (noAC : ¬Adjacent a c) (noBD : ¬Adjacent b d) :
    ∀ p ∈ gateEdges G R, ∀ q ∈ gateEdges G R, ∀ x : Fin n, atVertex x p → atVertex x q → p = q := by
  have ac : a ≠ c := (List.nodup_cons.mp distinct).1 ∘ (fun h => by simp [h])
  have bd : b ≠ d := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 ∘ (fun h => by simp [h])
  have es' : sides e = {b,a} := es.trans (Finset.pair_comm ..)
  have gs' : sides g = {d,c} := gs.trans (Finset.pair_comm ..)
  have fs' : sides f = {c,b} := fs.trans (Finset.pair_comm ..)
  have hs' : sides h = {a,d} := hs.trans (Finset.pair_comm ..)
  intro p pg q qg x xp xq
  have pp : p = e ∨ p = f ∨ p = g ∨ p = h := by simpa [EG] using pg
  have qq : q = e ∨ q = f ∨ q = g ∨ q = h := by simpa [EG] using qg
  rcases pp with rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl|rfl <;> try rfl
  all_goals
    first
    | exact False.elim (incidence_disjoint_of_nondiagonal ac noAC es fs' xp xq)
    | exact False.elim (incidence_disjoint_of_nondiagonal ac noAC es gs xp xq)
    | exact False.elim (incidence_disjoint_of_nondiagonal bd noBD es' hs xp xq)
    | exact False.elim (incidence_disjoint_of_nondiagonal ac noAC es fs' xq xp)
    | exact False.elim (incidence_disjoint_of_nondiagonal bd noBD fs gs' xp xq)
    | exact False.elim (incidence_disjoint_of_nondiagonal bd noBD fs hs xp xq)
    | exact False.elim (incidence_disjoint_of_nondiagonal ac noAC es gs xq xp)
    | exact False.elim (incidence_disjoint_of_nondiagonal bd noBD fs gs' xq xp)
    | exact False.elim (incidence_disjoint_of_nondiagonal ac noAC hs' gs xq xp)
    | exact False.elim (incidence_disjoint_of_nondiagonal bd noBD es' hs xq xp)
    | exact False.elim (incidence_disjoint_of_nondiagonal bd noBD fs hs xq xp)
    | exact False.elim (incidence_disjoint_of_nondiagonal ac noAC hs' gs xp xq)

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.four_chords_absent
#print axioms HeZhang.FacialMap.Sphere.Disk.gate_matching_of_no_diagonal
