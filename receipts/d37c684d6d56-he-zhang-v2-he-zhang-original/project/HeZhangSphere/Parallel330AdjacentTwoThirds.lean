import HeZhangSphere.Parallel330AdjacentTwoThirdsCut
import HeZhangSphere.Parallel330AdjacentFill
import HeZhangSphere.Parallel330AdjacentPortsRepair
import HeZhangSphere.Parallel330AdjacentSize

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (P : Bipartition G) (o : Fin n) (white : P.part o = true)
variable {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)

include part ac bc cc qa qb qc white oi oj ij si sj in
/-- A white fractional stop closes the adjacent-square branch at the target
budget whenever the original profile has just the two large-class vacancies. -/
theorem adjacent_white_stop_forcing {x : Fin n} (stop : WhiteFaceStop P o x)
    {a d : Face G} (aa : a.val ∈ A) (dd : d.val ∈ B)
    (reg : ∀ g, faceDegree P o g ≤ 2)
    (holes : ∀ g, flatFace P o g ↔ g = a ∨ g = d) :
    cfSize G (2*A.length+B.length) := by
  classical
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have ad : a ≠ d := fun e => (List.pairwise_append.mp nd.1).2.2 _ aa _ dd (congrArg Subtype.val e)
  have size := adjacent_regular_two_flats_size P o white oi oj ij si sj ad reg holes
  have peaks := (adjacent_deficit_two_centroid_index P o white oi oj ij si sj size).2
  obtain ⟨p,c,u,v,b,last,low,uv,bu,xu,bv,xv,uh,vh,⟨t,path⟩,⟨w,other⟩⟩ :=
    adjacent_two_thirds_ports P o white peaks stop
  have split := adjacent_two_thirds_ports_split P o last low white uv bu xu bv xv
  have ph := residue P o (corner p)
  simp only [phase] at ph
  let m := dist P o (corner p)/6
  have pm : dist P o (corner p) = 6*m := by unfold m; omega
  have xh := (adjacent_two_thirds_height P o last low).2
  have xHigh := adjacent_two_thirds_above_root P o white last low
  have oz : dist P o (center o) = 4 := by simp [at_incident_center P o oi oi,phase,white]
  have mp : 0 < m := by omega
  have qcm : c.val ∈ C := by
    have pp := adjacent_fan_in_small_class part ac bc cc qc P o white oi oj ij si sj last.fan
    exact of_class_two part c ((adjacent_last_band_color P o last _ (classColor_proper part ac bc cc)).symm.trans
      (class_two_of_mem part p pp))
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨tFlat,tColor⟩ := path.endpoint P o col proper
  obtain ⟨wFlat,wColor⟩ := other.endpoint P o col proper
  have tw : t ≠ w := fun eq => uv (around_distinct G col proper xu xv (tColor.trans ((congrArg col eq).trans wColor.symm)))
  have uc : u ≠ c := fun e => last.leftNew (e ▸ bu)
  have vc : v ≠ c := fun e => last.leftNew (e ▸ bv)
  have star (g : Face G) : x ∈ g.val ↔ g = u ∨ g = v ∨ g = c := by
    constructor
    · exact Fold.triangle_faces xu xv last.zq uv uc vc
    · rintro (rfl|rfl|rfl)
      · exact xu
      · exact xv
      · exact last.zq
  have fullC (g : Face G) (gc : g.val ∈ C) (flat : flatFace P o g) : False := by
    rcases (holes g).mp flat with rfl|rfl
    · exact nd.2.2 _ (List.mem_append_left _ aa) _ gc rfl
    · exact nd.2.2 _ (List.mem_append_right _ dd) _ gc rfl
  have flatTW (g : Face G) : flatFace P o g ↔ g = t ∨ g = w := by
    refine ⟨fun gf => ?_,?_⟩
    · rcases (holes t).mp tFlat with rfl|rfl <;> rcases (holes w).mp wFlat with rfl|rfl
      all_goals
        first
          | contradiction
          | exact (holes g).mp gf
          | rcases (holes g).mp gf with e|e
            · exact .inr e
            · exact .inl e
    · rintro (rfl|rfl) <;> assumption
  have profile (g : Face G) : faceValue P o g.val = 1 -
      (if g = t then 1 else 0) - (if g = w then 1 else 0) := by
    by_cases gt : g = t
    · subst g; simp [tw,(flat_value P o white t).mp tFlat]
    by_cases gw : g = w
    · subst g; simp [tw.symm,(flat_value P o white w).mp wFlat]
    have z : faceValue P o g.val ≠ 0 := fun e =>
      ((flatTW g).mp ((flat_value P o white g).mpr e)).elim gt gw
    have d := reg g
    have e := degree_signed P o white g
    change (faceDegree P o g : ℤ) = 2*faceValue P o g.val at e
    simp [gt,gw]
    omega
  obtain ⟨f,one,fLoc,_⟩ := face_strand_repair_localized P o path white
    (show dist P o (center x) < dist P o (corner u) by omega)
  obtain ⟨h,two,hLoc,_⟩ := face_strand_repair_localized P o other white
    (show dist P o (center x) < dist P o (corner v) by omega)
  have disjoint := adjacent_localized_repairs_disjoint P o split fLoc hLoc
  have vertexDisjoint (z : Fin n) : f z = trianglePotential P o z ∨ h z = trianglePotential P o z := by
    by_cases hf : f z = trianglePotential P o z
    · exact .inl hf
    · apply Or.inr
      apply Classical.byContradiction
      intro hh
      have uPath := fLoc z hf
      have vPath := via_symm (hLoc z hh)
      exact split ⟨uPath.1,uPath.2.trans vPath.2⟩
  have fixF : f x = trianglePotential P o x := by
    apply Classical.byContradiction
    intro e
    exact (Nat.lt_irrefl _) (via_symm (fLoc x e)).1
  have fixH : h x = trianglePotential P o x := by
    apply Classical.byContradiction
    intro e
    exact (Nat.lt_irrefl _) (via_symm (hLoc x e)).1
  let F := anchorPotential P (fun z => f z + h z - trianglePotential P o z) x
  obtain ⟨unit,card,_,occ⟩ := adjacent_fill_joined_ports P o white one two disjoint uv uc vc star profile
  obtain ⟨atX,shape,values⟩ := adjacent_two_thirds_join_values P o one.cuts two.cuts vertexDisjoint fixF fixH stop.white
  have combine (z : Fin n) (zx : z ≠ x) : F z = f z + h z - trianglePotential P o z := by
    simp [F,anchorPotential,zx]
  have forcing' := adjacent_two_thirds_cut_forcing part ac bc cc qa qb qc P o white oi oj ij si sj last m mp
    pm (low.trans pm) (by omega) (by omega) (by omega) one.cuts two.cuts split fLoc hLoc
    atX shape combine values unit qcm fullC occ
  have ai := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
  have bi := color_incidence G B (fun l h => part.mem_iff.mp (by simp [h])) bc
  have ci := color_incidence G C (fun l h => part.mem_iff.mp (by simp [h])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  let U := supp P F
  have cost : U.card = 2*A.length+B.length := by
    change U.card = (TriangleRoot.support P o).card + 3 at card
    omega
  exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ e => Subtype.ext (Subtype.ext e)),
    by simpa [primalEdges] using cost,fun _ e => by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp e
      exact ⟨k.property,adjacent G k.val⟩,forcing'⟩

#print axioms adjacent_white_stop_forcing
end HeZhang.FacialMap.Sphere.Branch330
