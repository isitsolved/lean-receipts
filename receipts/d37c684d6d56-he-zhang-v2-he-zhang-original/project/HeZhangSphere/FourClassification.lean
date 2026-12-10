import HeZhangSphere.FourSeparated

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

private theorem proper_pair (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {a b : Face G} (h : Adjacent a b) :
    c a ≠ c b := by
  obtain ⟨d,rfl,rfl⟩ := h
  obtain ⟨e,rfl⟩ := (orientations G).surjective d
  cases e with
  | inl e => exact proper e
  | inr e => exact (proper e).symm

private theorem four_repeated_color {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h}) (MF : mixedFaces G R = {a,b,c,d})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d}) (hs : sides h = {d,a})
    (noAC : ¬Adjacent a c) (noBD : ¬Adjacent b d)
    (color : Face G → ZMod 3) (proper : ∀ e : Edge G, color (left G e) ≠ color (right G e))
    (repeated : color a = color c) (ab : color a ≠ color b) (ad : color a ≠ color d)
    (separate : ¬AdjacentSquares G) :
    ∃ q : Face G, q.val.length = 4 ∧
      (vertices R = q.val.toFinset ∨ vertices (fun v => !R v) = q.val.toFinset) := by
  classical
  by_cases bd : color b = color d
  · have existsThird : ∀ a b : ZMod 3, a ≠ b → ∃ j, j ≠ a ∧ j ≠ b := by decide
    obtain ⟨k,ka,kb⟩ := existsThird _ _ ab
    obtain ⟨X,Y,Z,p,xc,yc,zc,mem⟩ := color_classes_from_coloring G color proper k (color a) (color b) ka kb ab
    have avoids : avoidsClass (G := G) R X := by
      intro e eg
      have absent (v : Face G) (h : v ∈ sides e) : v.val ∉ X := by
        intro m
        have wm := (mem v).1.mp m
        have mv := side_mixed eg h
        rw [MF] at mv
        rcases (show v = a ∨ v = b ∨ v = c ∨ v = d by simpa using mv) with rfl|rfl|rfl|rfl
        · exact ka wm.symm
        · exact kb wm.symm
        · exact ka (wm.symm.trans repeated.symm)
        · exact kb (wm.symm.trans bd.symm)
      exact ⟨absent _ (by simp [sides]),absent _ (by simp [sides])⟩
    obtain ⟨q,_,sq,cap⟩ := square_cap_of_bicolored_four p xc yc zc separate R four avoids
    exact ⟨q,sq,cap⟩
  · obtain ⟨X,Y,Z,p,xc,yc,zc,mem⟩ := color_classes_from_coloring G color proper
      (color a) (color b) (color d) ab ad bd
    exact False.elim (no_three_colors_of_separation four distinct EG MF es fs gs hs noAC noBD p xc yc zc
      ((mem a).1.mpr rfl) ((mem b).2.1.mpr rfl) ((mem c).1.mpr repeated.symm) ((mem d).2.2.mpr rfl) separate)

/-- If neither shore is a two-vertex edge, every four-edge cut in a map
without adjacent squares or nontrivial three-edge cuts has a square cap. -/
theorem square_cap_of_four_of_separation {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (large : 2 < (vertices R).card) (other : 2 < (vertices (fun v => !R v)).card)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    ∃ q : Face G, q.val.length = 4 ∧
      (vertices R = q.val.toFinset ∨ vertices (fun v => !R v) = q.val.toFinset) := by
  classical
  obtain ⟨a,b,c,d,e,f,g,h,nd,EG,MF,es,fs,gs,hs⟩ := dual_rim_four four
  obtain ⟨noc,nod⟩ := four_chords_absent four nd EG es fs gs hs large other noThree
  obtain ⟨col,pr⟩ := face_three_color G
  have abs : a ≠ b := fun j => (List.nodup_cons.mp nd).1 (by simp [j])
  have bcs : b ≠ c := fun j => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [j])
  have cds : c ≠ d := fun j => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1 (by simp [j])
  have das : d ≠ a := fun j => (List.nodup_cons.mp nd).1 (by simp [j])
  have cab := proper_pair col pr (adjacent_of_pair abs es)
  have cbc := proper_pair col pr (adjacent_of_pair bcs fs)
  have ccd := proper_pair col pr (adjacent_of_pair cds gs)
  have cda := proper_pair col pr (adjacent_of_pair das hs)
  have two : ∀ a b c d : ZMod 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a → a = c ∨ b = d := by decide
  rcases two _ _ _ _ cab cbc ccd cda with ac|bd
  · exact four_repeated_color four nd EG MF es fs gs hs noc nod col pr ac cab cda.symm separate
  · have rotate : [b,c,d,a].Nodup := (List.perm_append_comm (l₁ := [a]) (l₂ := [b,c,d])).nodup nd
    have eg : gateEdges G R = {f,g,h,e} := by
      rw [EG]; ext k; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have mix : mixedFaces G R = {b,c,d,a} := by
      rw [MF]; ext k; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    exact four_repeated_color four rotate eg mix fs gs hs es nod (fun ac => noc (adjacent_symm ac))
      col pr bd cbc cab.symm separate

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.square_cap_of_four_of_separation
