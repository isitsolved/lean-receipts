import HeZhangSphere.Branch411NineStartModel
import HeZhangSphere.Branch411DoubleCutSweep

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n}

theorem sides_of_two_touch {x y : Fin n} (xy : y ∈ G.neighbors x)
    {g k : Face G} (gk : g ≠ k) (gt : Touch g.val x y) (kt : Touch k.val x y) :
    sides (undirected (dartOf G xy)) = {g,k} := by
  rw [dart_sides]
  have atSide {f : Face G} (t : Touch f.val x y) :
      faceOf G (dartOf G xy) = f ∨ faceOf G (reverseDart G (dartOf G xy)) = f :=
    t.imp (fun h => (faceOf_eq G).mpr h) (fun h => (faceOf_eq G).mpr h)
  rcases atSide gt with a|a <;> rcases atSide kt with b|b
  · exact False.elim (gk (a.symm.trans b))
  · rw [a,b]
  · rw [a,b,Finset.pair_comm]
  · exact False.elim (gk (a.symm.trans b))

theorem gate_of_two_ends {R : Fin n → Bool} {e : Edge G} {x y : Fin n}
    (xe : atVertex x e) (ye : atVertex y e) (diff : R x ≠ R y) :
    e ∈ Seam.gateEdges G R := by
  apply (Seam.gateEdges_iff e).mpr
  rcases xe with xe|xe <;> rcases ye with ye|ye
  · exact False.elim (diff (by rw [←xe,←ye]))
  · rwa [xe,ye]
  · exact fun h => diff (by rwa [←xe,←ye,eq_comm])
  · exact False.elim (diff (by rw [←xe,←ye]))

variable (P : Bipartition G) (r : Face G)

theorem rim_two_gates {U : Finset (Edge G)} {g : Face G}
    (deg : (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1)
    {a b e : Edge G} (ab : a ≠ b) (au : a ∈ U) (bu : b ∈ U) (eu : e ∈ U)
    (ag : g ∈ sides a) (bg : g ∈ sides b) (eg : g ∈ sides e) :
    e = a ∨ e = b := by
  classical
  have ot {i j : Edge G} (iu : i ∈ U) (ju : j ∈ U) (ig : tail P i = g) (jg : tail P j = g) : i = j :=
    Finset.card_le_one_iff.mp deg.2 (Finset.mem_filter.mpr ⟨iu,ig⟩)
      (Finset.mem_filter.mpr ⟨ju,jg⟩)
  have oh {i j : Edge G} (iu : i ∈ U) (ju : j ∈ U) (ig : head P i = g) (jg : head P j = g) : i = j :=
    Finset.card_le_one_iff.mp (deg.1 ▸ deg.2) (Finset.mem_filter.mpr ⟨iu,ig⟩)
      (Finset.mem_filter.mpr ⟨ju,jg⟩)
  simp only [main_sides P,Finset.mem_insert,Finset.mem_singleton] at ag bg eg
  rcases ag with ag|ag <;> rcases bg with bg|bg <;> rcases eg with eg|eg
  all_goals first
    | exact Or.inl (ot eu au eg.symm ag.symm)
    | exact Or.inl (oh eu au eg.symm ag.symm)
    | exact Or.inr (ot eu bu eg.symm bg.symm)
    | exact Or.inr (oh eu bu eg.symm bg.symm)
    | exact False.elim (ab (ot au bu ag.symm bg.symm))
    | exact False.elim (ab (oh au bu ag.symm bg.symm))

theorem rim_width {U : Finset (Edge G)} {g : Face G}
    (deg : (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1) :
    (U.filter (fun e => g ∈ sides e)).card ≤ 2 := by
  classical
  let T := U.filter (fun e => tail P e = g)
  let H := U.filter (fun e => head P e = g)
  have sub : U.filter (fun e => g ∈ sides e) ⊆ T ∪ H := by
    intro e he
    simpa [T,H,main_sides P,eq_comm,and_or_left] using he
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le T H)
  change T.card = H.card ∧ T.card ≤ 1 at deg
  omega

/-- For an old upper ear both boundary gates have its arrival white as
the low endpoint. The actual opposite endpoint touches it on the tip. -/
theorem arrival_rim_gates {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) {base p a u z} (arm : Arm P r base h p u)
    (arr : Arrival P r p u a z) (opp : s a = !s r)
    (deg : let U := Seam.gateEdges G (highShore P r s h)
      (U.filter (fun e => tail P e = a)).card = (U.filter (fun e => head P e = a)).card ∧
      (U.filter (fun e => tail P e = a)).card ≤ 1) :
    let R := highShore P r s h
    (∃ e ∈ Seam.gateEdges G R, a ∈ sides e) ∧
      (∀ e ∈ Seam.gateEdges G R, a ∈ sides e →
        ∃ y, atVertex z e ∧ atVertex y e ∧ R z = false ∧ R y = true ∧ Touch a.val z y) := by
  classical
  let R := highShore P r s h
  let U := Seam.gateEdges G R
  have ph := doubleCut_arm_height P r arm
  have lev := arrival_levels P r (arm.fan P r) arr
  have hu : level P r u = h := by rw [lev.1,ph]; omega
  have hz : level P r z = h := by rw [lev.2.1,ph]; omega
  have rz : R z = false := by simp [R,highShore,highPart,hz]
  have am := List.mem_toFinset.mp a.property
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors am arr.wedge.1
  let ex := undirected (dartOf G (touch_adj am tx))
  let ey := undirected (dartOf G (touch_adj am ty))
  have info (j : Fin n) (t : Touch a.val z j) :
      let e := undirected (dartOf G (touch_adj am t))
      e ∈ U ∧ a ∈ sides e ∧ atVertex z e ∧ atVertex j e ∧ R j = true := by
    dsimp only
    let d := dartOf G (touch_adj am t)
    have ju : j ≠ u := fun eq => arr.leftNew (eq ▸ (touch_ends t).2)
    have jl := lev.2.2.2 j (touch_adj am t) ju
    have jh : h < level P r j := by rw [ph] at jl; omega
    have jr : R j = true := decide_eq_true ⟨jh,opp ▸ strict_off_level cut jh.ne' (touch_ends t).2⟩
    have inc : atVertex z (undirected d) ∧ atVertex j (undirected d) := dart_incident d
    refine ⟨gate_of_two_ends inc.1 inc.2 (by rw [rz,jr]; decide),?_,inc.1,inc.2,jr⟩
    rw [dart_sides]
    exact t.elim (fun a => Finset.mem_insert.mpr (Or.inl ((faceOf_eq G).mpr a).symm))
      (fun a => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((faceOf_eq G).mpr a).symm)))
  have ix := info x tx
  have iy := info y ty
  have ne : ex ≠ ey := by
    intro eq
    have both : atVertex y ex := eq ▸ iy.2.2.2.1
    obtain ⟨j,_,_,uniq⟩ := Disk.inner_endpoint ix.1
    exact xy ((uniq _ ix.2.2.2.1 ix.2.2.2.2).trans (uniq _ both iy.2.2.2.2).symm)
  refine ⟨⟨ex,ix.1,ix.2.1⟩,?_⟩
  intro e eu ea
  rcases rim_two_gates P deg ne ix.1 iy.1 eu ix.2.1 iy.2.1 ea with rfl|rfl
  · exact ⟨x,ix.2.2.1,ix.2.2.2.1,rz,ix.2.2.2.2,tx⟩
  · exact ⟨y,iy.2.2.1,iy.2.2.2.1,rz,iy.2.2.2.2,ty⟩

/-- A genuine old ear provides a rim face which cannot lie on a rim
triangle. Its two neighboring corners share the flat incoming edge. -/
theorem arrival_rim_nontri {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) {base p a u z} (arm : Arm P r base h p u)
    (arr : Arrival P r p u a z) (opp : s a = !s r)
    (deg : let U := Seam.gateEdges G (highShore P r s h)
      (U.filter (fun e => tail P e = a)).card = (U.filter (fun e => head P e = a)).card ∧
      (U.filter (fun e => tail P e = a)).card ≤ 1) :
    let U := Seam.gateEdges G (highShore P r s h)
    (∃ g, RimAdj P U a g) ∧
      (∀ g k, g ≠ k → RimAdj P U a g → RimAdj P U a k → ¬ RimAdj P U g k) := by
  classical
  let R := highShore P r s h
  let U := Seam.gateEdges G R
  obtain ⟨⟨e,eu,ea⟩,gates⟩ := arrival_rim_gates P r cut arm arr opp deg
  refine ⟨?_,?_⟩
  · obtain ⟨b,ab,eq⟩ := Disk.face_other_on_edge ea
    apply Exists.intro b
    exact (rimAdj_iff_sides P).mpr ⟨ab,e,eu,ea,by simp [eq]⟩
  intro g k gk ag ak no
  obtain ⟨ag',eg,egu,ega,egg⟩ := (rimAdj_iff_sides P).mp ag
  obtain ⟨ak',ek,eku,eka,ekk⟩ := (rimAdj_iff_sides P).mp ak
  obtain ⟨_,zg,_,rz,_,_⟩ := gates eg egu ega
  obtain ⟨_,zk,_,_,_,_⟩ := gates ek eku eka
  have gz := Disk.end_on_side zg egg
  have kz := Disk.end_on_side zk ekk
  have zu := G.symmetric _ _ arr.across
  have gu := other_corners_shared zu arr.wedge.1 arr.leftNew gz ag'.symm
  have ku := other_corners_shared zu arr.wedge.1 arr.leftNew kz ak'.symm
  have ph := doubleCut_arm_height P r arm
  have lev := arrival_levels P r (arm.fan P r) arr
  have hu : level P r u = h := by rw [lev.1,ph]; omega
  have ru : R u = false := by simp [R,highShore,highPart,hu]
  have edgeSides := sides_of_two_touch zu gk (Disk.facial_induced zu gz gu) (Disk.facial_induced zu kz ku)
  obtain ⟨_,e',e'u,e'g,e'k⟩ := (rimAdj_iff_sides P).mp no
  have eq : sides e' = {g,k} := by
    obtain ⟨b,gb,eq⟩ := Disk.face_other_on_edge e'g
    have kb : k = b := by simpa [eq,Ne.symm gk] using e'k
    simpa [kb] using eq
  have ids := sides_injective (eq.trans edgeSides.symm)
  have diff := (Seam.gateEdges_iff e').mp e'u
  change R z = false at rz
  rw [ids] at diff
  change R ((undirected (dartOf G zu)).val.val.1) ≠ R ((undirected (dartOf G zu)).val.val.2) at diff
  rw [show (undirected (dartOf G zu)).val.val = edge z u from edge_pair (dartOf G zu)] at diff
  unfold edge at diff
  split at diff <;> simp [rz,ru] at diff

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.arrival_rim_nontri
