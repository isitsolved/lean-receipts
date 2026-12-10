import HeZhangSphere.FourRemove

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem disjoint_of_not_adjacent {p q : Face G} (ne : p ≠ q) (no : ¬Adjacent p q) :
    Disjoint p.val.toFinset q.val.toFinset :=
  Finset.disjoint_left.mpr (fun _ hp hq =>
    no (adjacent_of_incident_faces (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) ne))

private theorem two_three_size {R : Fin n → Bool} (ac : CoversOnce A)
    {a c : Face G} (ha : a.val ∈ A) (hc : c.val ∈ A) (ne : a ≠ c)
    (aa : sectors R a = 3) (cc : sectors R c = 3) : 6 ≤ (vertices R).card := by
  let U := a.val.toFinset.filter (fun v => R v)
  let V := c.val.toFinset.filter (fun v => R v)
  have disj : Disjoint U V := Finset.disjoint_left.mpr (fun v hu hv =>
    ne (Subtype.ext (common_vertex_unique (cover_separates ac) ha hc
      (List.mem_toFinset.mp (Finset.mem_filter.mp hu).1) (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1))))
  have sub : U ∪ V ⊆ vertices R := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_union.mp hv).elim
      (fun h => (Finset.mem_filter.mp h).2) (fun h => (Finset.mem_filter.mp h).2)⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,show U.card = 3 from aa,show V.card = 3 from cc] at count
  exact count

private theorem two_squares_at_six {R : Fin n → Bool} (small : (vertices R).card ≤ 6)
    (two : 2 ≤ squaresInside G R) : AdjacentSquares G := by
  classical
  let S := (innerFaces G R).filter (fun f => f.val.length = 4)
  obtain ⟨f,ff⟩ := Finset.card_pos.mp (show 0 < S.card by change 0 < squaresInside G R; omega)
  have more : 0 < (S.erase f).card := by
    have eq := Finset.card_erase_of_mem ff
    change 2 ≤ S.card at two
    omega
  obtain ⟨g,gg⟩ := Finset.card_pos.mp more
  have neq : f ≠ g := Ne.symm (Finset.mem_erase.mp gg).1
  have sizes {p} (hp : p ∈ S) : p.val.toFinset.card = 4 :=
    (List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp p.property)).1).trans (Finset.mem_filter.mp hp).2
  have inside {p} (hp : p ∈ S) : p.val.toFinset ⊆ vertices R := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 w (List.mem_toFinset.mp hw)⟩
  have memg := (Finset.mem_erase.mp gg).2
  by_contra not
  have sep : Disjoint f.val.toFinset g.val.toFinset := Finset.disjoint_left.mpr (fun v vf vg =>
    not ⟨f,g,v,neq,(Finset.mem_filter.mp ff).2,(Finset.mem_filter.mp memg).2,
      List.mem_toFinset.mp vf,List.mem_toFinset.mp vg⟩)
  have count := Finset.card_le_card (Finset.union_subset (inside ff) (inside memg))
  rw [Finset.card_union_of_disjoint sep,sizes ff,sizes memg] at count
  omega

private theorem remove_thin_class {R : Fin n → Bool} {b : Face G} (bc : CoversOnce B) (hb : b.val ∈ B)
    (outside : ∀ f : Face G, f.val ∈ B → f ∈ mixedFaces G R → f = b) :
    avoidsClass (G := G) (removedSide R (b.val.toFinset.filter (fun v => R v))) B := by
  apply avoid_of_uniform
  intro p pb u up v vp
  by_cases eq : p = b
  · subst p
    simp [removedSide,up,vp,Bool.and_not_self]
  · have no {w : Fin n} (wp : w ∈ p.val) : w ∉ b.val := fun wb =>
      eq (Subtype.ext (common_vertex_unique (cover_separates bc) pb hb wp wb))
    have flat := pure_same (fun h => eq (outside p pb h)) up vp
    simp [removedSide,no up,no vp,flat]

/-- Under the absence of adjacent squares, a three-color chordless rim
cannot have a two-sector face on a side with the two three-sector faces. -/
theorem no_thin_three_color {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h}) (MF : mixedFaces G R = {a,b,c,d})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d}) (hs : sides h = {d,a})
    (noAC : ¬Adjacent a c) (noBD : ¬Adjacent b d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ha : a.val ∈ A) (hb : b.val ∈ B) (hc : c.val ∈ A) (hd : d.val ∈ C)
    (separate : ¬AdjacentSquares G) (thin : sectors R b = 2) : False := by
  classical
  have ⟨a3,c3,_,d24⟩ := three_color_sectors four distinct EG MF es fs gs hs noAC noBD part ac bc cc ha hb hc hd
  have ne : a ≠ c := fun e => (List.nodup_cons.mp distinct).1 (by simp [e])
  have bd : b ≠ d := fun e => (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [e])
  have disjoint {p q : Face G} (pA : p.val ∈ A) (qB : q.val ∈ B) : p ≠ q :=
    fun e => (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr
      (faces_nodup G))).1).2.2 _ pA _ qB (congrArg Subtype.val e)
  have splitBC {p : Face G} (b : p.val ∈ B) (c : p.val ∈ C) : False :=
    (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2 _
      (List.mem_append_right A b) _ c rfl
  have a' : sectors (fun v => !R v) a = 3 := by
    have tot := reverse_sectors R a
    have len := (G.facial _ (List.mem_toFinset.mp a.property)).2
    have revCut : boundaryLength (G := G) (fun v => !R v) = 4 := (reverse_boundary R).trans four
    have revEG : gateEdges G (fun v => !R v) = {e,f,g,h} := by
      rw [←EG]; ext z
      simp only [gateEdges_iff]
      cases R (src G z) <;> cases R (dst G z) <;> decide
    have mix : a ∈ mixedFaces G (fun v => !R v) := by simp [reverse_mixed,MF]
    have rev := two_to_four_sectors ((curvature_of_four _ revCut).1.trans revCut.symm)
      (gate_matching_of_no_diagonal distinct revEG es fs gs hs noAC noBD) mix
    omega
  have c' : sectors (fun v => !R v) c = 3 := by
    have tot := reverse_sectors R c
    have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
    have revCut : boundaryLength (G := G) (fun v => !R v) = 4 := (reverse_boundary R).trans four
    have revEG : gateEdges G (fun v => !R v) = {e,f,g,h} := by
      rw [←EG]; ext z; simp only [gateEdges_iff]; cases R (src G z) <;> cases R (dst G z) <;> decide
    have mix : c ∈ mixedFaces G (fun v => !R v) := by simp [reverse_mixed,MF]
    have rev := two_to_four_sectors ((curvature_of_four _ revCut).1.trans revCut.symm)
      (gate_matching_of_no_diagonal distinct revEG es fs gs hs noAC noBD) mix
    omega
  have room := two_three_size ac ha hc ne a3 c3
  have other := two_three_size ac ha hc ne a' c'
  let U := b.val.toFinset.filter (fun v => R v)
  let T := removedSide R U
  have ⟨fourT,drop,sub⟩ := remove_two_inside four
    (gate_matching_of_no_diagonal distinct EG es fs gs hs noAC noBD) (show b ∈ mixedFaces G R by simp [MF]) thin
  change boundaryLength (G := G) T = 4 at fourT
  change (vertices R).card = (vertices T).card + 2 at drop
  change vertices (fun v => !R v) ⊆ vertices (fun v => !T v) at sub
  have avoids : avoidsClass (G := G) T B := remove_thin_class bc hb (fun p pb pm => by
    rw [MF] at pm
    rcases (show p = a ∨ p = b ∨ p = c ∨ p = d by simpa using pm) with rfl|rfl|rfl|rfl
    · exact False.elim (disjoint ha pb rfl)
    · rfl
    · exact False.elim (disjoint hc pb rfl)
    · exact False.elim (splitBC pb hd))
  have rot : (B ++ C ++ A).Perm G.faces := by
    apply List.Perm.trans _ part
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := B ++ C) (l₂ := A))
  obtain ⟨q,_,ql,eq|eq⟩ := square_cap_of_bicolored_four rot bc cc ac separate T fourT avoids
  swap
  · have cap := Finset.card_le_card sub
    rw [eq,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,ql] at cap
    omega
  have tc : (vertices T).card = 4 := by rw [eq,List.toFinset_card_of_nodup
    (G.facial _ (List.mem_toFinset.mp q.property)).1,ql]
  rcases d24 with d2|d4
  · have curve := (curvature_of_four R four).2
    have nd := List.nodup_cons.mp distinct
    have bc' : b ≠ c := fun e => (List.nodup_cons.mp nd.2).1 (by simp [e])
    have cd' : c ≠ d := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd.2).2).1 (by simp [e])
    have ad' : a ≠ d := fun e => nd.1 (by simp [e])
    rw [MF,Finset.sum_insert (by simp [disjoint ha hb,ne,ad']),
      Finset.sum_insert (by simp [bc',bd]),Finset.sum_insert (by simp [cd']),Finset.sum_singleton] at curve
    exact separate (two_squares_at_six (R := R) (by omega) (by omega))
  · have s := disjoint_of_not_adjacent bd noBD
    have Dsubset : d.val.toFinset.filter (fun v => R v) ⊆ vertices T := by
      intro v hv
      obtain ⟨vd,rv⟩ := Finset.mem_filter.mp hv
      have no : v ∉ U := fun h => Finset.disjoint_left.mp s (Finset.mem_filter.mp h).1 vd
      simp [vertices,T,removedSide,rv,no]
    have same := Finset.eq_of_subset_of_card_le Dsubset (by rw [tc]; exact d4.ge)
    have dNe : d ≠ q := by
      intro e
      have rev := reverse_sectors R d
      have hex : d.val.length = 6 := by
        obtain ⟨p,hp,h1,h2⟩ := mixed_iff_exit.mp (show d ∈ mixedFaces G R by simp [MF])
        have nonempty : 0 < sectors (fun v => !R v) d := Finset.card_pos.mpr
          ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (dart_ends hp).2,by simp [h2]⟩⟩
        have ll := (G.facial _ (List.mem_toFinset.mp d.property)).2
        omega
      have hq := congrArg (fun f : Face G => f.val.length) e
      change d.val.length = q.val.length at hq
      omega
    have overlap : q.val.toFinset ⊆ d.val.toFinset := by
      rw [←eq,←same]
      exact Finset.filter_subset _ _
    obtain ⟨k,kk⟩ : ∃ k : Edge G, sides k = {d,q} := by
      obtain ⟨v,vq⟩ := Finset.card_pos.mp (show 0 < q.val.toFinset.card by
        rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,ql]; decide)
      obtain ⟨k,_,s⟩ := incident_dual_edge (List.mem_toFinset.mp (overlap vq)) (List.mem_toFinset.mp vq) dNe
      exact ⟨k,s⟩
    have bound : q.val.toFinset ⊆ {src G k,dst G k} := by
      intro v vq
      have hi := shared_vertex_ends dNe kk (List.mem_toFinset.mp (overlap vq)) (List.mem_toFinset.mp vq)
      simpa [atVertex,eq_comm] using hi
    have lb := Finset.card_le_card bound
    rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,ql] at lb
    have non : src G k ≠ dst G k := unequal G k.val
    simp [non] at lb

theorem no_three_colors_of_separation {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h}) (MF : mixedFaces G R = {a,b,c,d})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d}) (hs : sides h = {d,a})
    (noAC : ¬Adjacent a c) (noBD : ¬Adjacent b d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ha : a.val ∈ A) (hb : b.val ∈ B) (hc : c.val ∈ A) (hd : d.val ∈ C)
    (separate : ¬AdjacentSquares G) : False := by
  let T (v : Fin n) := !R v
  have fourT : boundaryLength (G := G) T = 4 := (reverse_boundary R).trans four
  have EG' : gateEdges G T = {e,f,g,h} := by
    rw [←EG]
    ext z
    simp only [gateEdges_iff]
    cases hu : R (src G z) <;> cases hv : R (dst G z) <;> simp [T,hu,hv]
  have MF' : mixedFaces G T = {a,b,c,d} := (reverse_mixed R).trans MF
  have ⟨_,_,bsize,_⟩ := three_color_sectors four distinct EG MF es fs gs hs noAC noBD part ac bc cc ha hb hc hd
  rcases bsize with b2|b4
  · exact no_thin_three_color four distinct EG MF es fs gs hs noAC noBD part ac bc cc ha hb hc hd separate b2
  have ⟨_,_,bsize',_⟩ := three_color_sectors fourT distinct EG' MF' es fs gs hs noAC noBD part ac bc cc ha hb hc hd
  have tot := reverse_sectors R b
  change sectors R b + sectors T b = _ at tot
  have len := (G.facial _ (List.mem_toFinset.mp b.property)).2
  have b2 : sectors T b = 2 := by omega
  exact no_thin_three_color fourT distinct EG' MF' es fs gs hs noAC noBD part ac bc cc ha hb hc hd separate b2

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.no_thin_three_color
