import HeZhangSphere.Parallel330AdjacentSize
import HeZhangSphere.Parallel330AdjacentPortCut
import HeZhangSphere.Parallel330AdjacentFill
import HeZhangSphere.Parallel330AdjacentPortsRepair
import HeZhangSphere.Parallel330AdjacentPortsThirdFill
import HeZhangSphere.Parallel330AdjacentPortsThirdLegs
import HeZhangSphere.Parallel330AdjacentPortsThirdSplit
import HeZhangSphere.Parallel330AdjacentHighOneGuard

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
/-- A black fractional stop closes the adjacent-square branch using the
two inward strands and the three-vertex residue-one splice. -/
theorem adjacent_black_stop_forcing {b : Fin n} (defect : b ∈ faceDefects P o)
    (stop : BlackFaceStop P o b) {a d : Face G} (aa : a.val ∈ A) (dd : d.val ∈ B)
    (reg : ∀ g, faceDegree P o g ≤ 2)
    (holes : ∀ g, flatFace P o g ↔ g = a ∨ g = d) :
    cfSize G (2*A.length+B.length) := by
  classical
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have ad : a ≠ d := fun e => (List.pairwise_append.mp nd.1).2.2 _ aa _ dd (congrArg Subtype.val e)
  have size := adjacent_regular_two_flats_size P o white oi oj ij si sj ad reg holes
  have peaks := (adjacent_deficit_two_centroid_index P o white oi oj ij si sj size).2
  obtain ⟨p,c,u,v,t,w,z,r,x,y,arrival,bc',plateau,xy,tx,ty,xu,yv,bu,bv,uh,vh,path,other⟩ :=
    adjacent_one_third_ports P o white oi oj ij si sj reg peaks defect stop
  have rise := arrival.rise
  let m := dist P o (corner c)/6
  have cmh : dist P o (corner c) = 6*m := by
    have r := residue P o (corner c)
    simp only [phase] at r
    unfold m
    omega
  have mp : 0 < m := by omega
  have pos : 0 < dist P o (corner c) := by omega
  have dead : ∀ w, ¬Fan P o c w := by
    intro w fan
    have hw := stop.terminal
    obtain ⟨p',c',z',r',arr',halt,bIn,_,_⟩ := hw
    have arrivalRise := arr'.rise
    have a := arr'.lastBand P o halt
    have h' := last_face_band_height P o white oi oj ij si sj a fan
    -- The defect plateau face is uniquely determined by any incident corner.
    have cc' : dist P o (corner c') = dist P o (corner c) := plateau c' bIn
    omega
  have last := arrival.lastBand P o dead
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pp := adjacent_fan_in_small_class part ac bc cc qc P o white oi oj ij si sj arrival.fan
  have qcm := of_class_two part c ((arrival.color col proper).trans (class_two_of_mem part p pp))
  obtain ⟨tFlat,tColor⟩ := path.endpoint P o col proper
  obtain ⟨wFlat,wColor⟩ := other.endpoint P o col proper
  have colors := third_port_colors bc' tx ty xy xu yv bu bv col proper
  have tw : t ≠ w := fun eq => colors.1 (tColor.trans ((congrArg col eq).trans wColor.symm))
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
  have bx := touch_adj (List.mem_toFinset.mp c.property) tx
  have by' := touch_adj (List.mem_toFinset.mp c.property) ty
  have xw : P.part x = true := by simp [P.cross _ _ bx,stop.black]
  have yw : P.part y = true := by simp [P.cross _ _ by',stop.black]
  have xHeight : dist P o (center x) = 6*m+4 := by
    have r := triangle_radius P o (Fold.touch_ends tx).2
    have s := triangle_radius P o xu
    simp [phase,xw] at r s
    omega
  have yHeight : dist P o (center y) = 6*m+4 := by
    have r := triangle_radius P o (Fold.touch_ends ty).2
    have s := triangle_radius P o yv
    simp [phase,yw] at r s
    omega
  have bHeight : dist P o (center b) = 6*m+2 := by
    have r := triangle_radius P o bc'
    have s := triangle_gap P o bx stop.black
    simp [phase,stop.black] at r
    omega
  have xb : band P o x = m := by unfold band; omega
  have yb : band P o y = m := by unfold band; omega
  have bb : band P o b = m := by unfold band; omega
  have split := adjacent_one_third_ports_split P o white stop.black pos plateau tx ty xy xu yv uh vh
  obtain ⟨f,one,fLoc,_⟩ := face_strand_repair_localized P o path white
    (show dist P o (center b) < dist P o (corner u) by omega)
  obtain ⟨h,two,hLoc,_⟩ := face_strand_repair_localized P o other white
    (show dist P o (center b) < dist P o (corner v) by omega)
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
  let J := fun z => f z + h z - trianglePotential P o z
  have jVal (z : Fin n) : J z = f z ∨ J z = h z := by
    dsimp only [J]
    rcases vertexDisjoint z with ff|hh
    · exact .inr (by rw [ff,add_comm,add_sub_cancel_right])
    · exact .inl (by rw [hh,add_sub_cancel_right])
  have fFixed (z : Fin n) (low : dist P o (center z) ≤ 6*m+4) : f z = trianglePotential P o z := by
    apply Classical.byContradiction
    intro e
    have ht := adjacent_repair_moved_band P o one.cuts e
    unfold band at ht
    omega
  have hFixed (z : Fin n) (low : dist P o (center z) ≤ 6*m+4) : h z = trianglePotential P o z := by
    apply Classical.byContradiction
    intro e
    have ht := adjacent_repair_moved_band P o two.cuts e
    unfold band at ht
    omega
  have fixed (z : Fin n) (low : dist P o (center z) ≤ dist P o (corner c)+4) : J z = trianglePotential P o z := by
    simp [J,fFixed z (by omega),hFixed z (by omega)]
  obtain ⟨bin,jCard,jOcc⟩ := adjacent_join_face_repairs P o white one two disjoint
  obtain ⟨middle,outside⟩ := adjacent_one_third_splice_legs P o white oi oj ij si sj stop.black pos
    plateau tx ty xy xu yv uh vh J fixed
  let F := thirdPortPotential P J b x y
  obtain ⟨unit,fCard⟩ := third_port_binary_budget P J b x y bin xy xw yw middle outside
  have occ (g : Face G) : occupancyQ P F g = 1 + (if g = c then 1 else 0) := by
    change occupancyQ P (thirdPortPotential P J b x y) g = _
    rw [third_port_three_face_gain P J bc' tx ty xy xu yv bu bv g,show occupancyQ P J g = _ from jOcc g]
    have old : (faceValue P o g.val : ℚ) = 1 - (if g = t then 1 else 0) - (if g = w then 1 else 0) := by
      exact_mod_cast profile g
    rw [old]
    ring
  have bz : b ≠ x := fun e => by have r := stop.black; rw [e,xw] at r; contradiction
  have bw : b ≠ y := fun e => by have r := stop.black; rw [e,yw] at r; contradiction
  have atB : F b = trianglePotential P o b - 1 := by
    simp [F,thirdPortPotential,anchorPotential,bz,bw,signed,stop.black,fixed b (by omega)]
  have atX : F x = trianglePotential P o x - 1 := by
    simp [F,thirdPortPotential,anchorPotential,bz.symm,xy,signed,xw,fixed x (by omega),sub_eq_add_neg]
  have atY : F y = trianglePotential P o y - 1 := by
    simp [F,thirdPortPotential,anchorPotential,bw.symm,xy.symm,signed,yw,fixed y (by omega),sub_eq_add_neg]
  have comb (z : Fin n) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) : F z = J z := by
    simp [F,thirdPortPotential,anchorPotential,zb,zx,zy]
  have source (z : Fin n) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) : F z = f z ∨ F z = h z :=
    (comb z zb zx zy).symm ▸ jVal z
  have shape (z : Fin n) : F z = trianglePotential P o z ∨ F z = trianglePotential P o z - 1 := by
    by_cases eb : z = b
    · exact .inr (eb ▸ atB)
    by_cases ex : z = x
    · exact .inr (ex ▸ atX)
    by_cases ey : z = y
    · exact .inr (ey ▸ atY)
    rcases source z eb ex ey with ef|eh
    · rw [ef]; exact one.cuts.value P o z
    · rw [eh]; exact two.cuts.value P o z
  have drop {z : Fin n} (moved : F z ≠ trianglePotential P o z) :
      ∃ g : Face G, z ∈ g.val ∧ dist P o (corner g) ≤ 6*band P o z := by
    by_cases eb : z = b
    · subst z; exact ⟨c,bc',by omega⟩
    by_cases ex : z = x
    · subst z; exact ⟨c,(Fold.touch_ends tx).2,by omega⟩
    by_cases ey : z = y
    · subst z; exact ⟨c,(Fold.touch_ends ty).2,by omega⟩
    rcases source z eb ex ey with ef|eh
    · obtain ⟨g,zg,eq⟩ := adjacent_changed_touches_low P o one.cuts (fun e => moved (ef.trans e))
      exact ⟨g,zg,eq.le⟩
    · obtain ⟨g,zg,eq⟩ := adjacent_changed_touches_low P o two.cuts (fun e => moved (eh.trans e))
      exact ⟨g,zg,eq.le⟩
  have dropPos {z : Fin n} (moved : F z ≠ trianglePotential P o z) : 0 < band P o z := by
    by_cases eb : z = b
    · rw [eb,bb]; exact mp
    by_cases ex : z = x
    · rw [ex,xb]; exact mp
    by_cases ey : z = y
    · rw [ey,yb]; exact mp
    rcases source z eb ex ey with ef|eh
    · have ht := adjacent_repair_moved_band P o one.cuts (fun e => moved (ef.trans e))
      omega
    · have ht := adjacent_repair_moved_band P o two.cuts (fun e => moved (eh.trans e))
      omega
  have top (z : Fin n) (hi : m+1 ≤ band P o z) : F z = J z :=
    comb z (fun e => by rw [e,bb] at hi; omega) (fun e => by rw [e,xb] at hi; omega)
      (fun e => by rw [e,yb] at hi; omega)
  have forcing' : forcing G (primalEdges G (supp P F)) := by
    refine adjacent_port_cut_forcing part ac bc cc qa qb qc P o white oi oj ij si sj last m _
      (by omega) (by omega) (.inr (by omega)) one.cuts two.cuts split fLoc hLoc shape dropPos
      (fun _ => drop) top (fun z hz => (top z hz).symm ▸ jVal z) ?_ unit qcm fullC occ
    intro s K flat ⟨e,mem,cross⟩
    have sealedEdge (d : Edge G) (be : ¬atVertex b d) (xd : atVertex x d ∨ atVertex y d) :
        s (left G d) = s (right G d) := by
      by_contra bad
      have fs := flat d bad
      have zero : load P F d = 0 := by simp [load,fs.1,fs.2]
      change load P (thirdPortPotential P J b x y) d = 0 at zero
      rw [third_port_load,outside d be xd,if_neg be] at zero
      rcases xd with xd|yd
      · rw [if_pos xd] at zero
        split_ifs at zero <;> norm_num at zero
      · rw [if_pos yd] at zero
        split_ifs at zero <;> norm_num at zero
    exact adjacent_high_one_guard P o white xy tx ty one.cuts two.cuts (by omega) (by omega) shape source
      (fun d xd db => sealedEdge d db (.inl xd)) (fun d yd db => sealedEdge d db (.inr yd)) flat mem cross
  have ai := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
  have bi := color_incidence G B (fun l h => part.mem_iff.mp (by simp [h])) bc
  have ci := color_incidence G C (fun l h => part.mem_iff.mp (by simp [h])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  let U := supp P F
  have cost : U.card = 2*A.length+B.length := by
    have card : U.card = (TriangleRoot.support P o).card + 3 := fCard.trans (congrArg (·+3) jCard)
    omega
  exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ e => Subtype.ext (Subtype.ext e)),
    by simpa [primalEdges] using cost,fun _ e => by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp e
      exact ⟨k.property,adjacent G k.val⟩,forcing'⟩

#print axioms adjacent_black_stop_forcing
end HeZhang.FacialMap.Sphere.Branch330
