import HeZhangSphere.Parallel330AdjacentBond
import HeZhangSphere.Branch411FaceRepair

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

private theorem joined_occupancy (f h : Fin n → ℚ) (g : Face G) :
    occupancyQ P (fun v => f v + h v - trianglePotential P o v) g =
      occupancyQ P f g + occupancyQ P h g - occupancyQ P (trianglePotential P o) g := by
  unfold occupancyQ
  induction g.val with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold signedValue
    split <;> ring

/-- Edge-disjoint changes in the two inward strands can be joined at no cost.
Disjointness is needed only for the changes in edge loads. -/
theorem adjacent_join_face_repairs {u v a b : Face G} {f h : Fin n → ℚ}
    (white : P.part o = true) (one : FaceStrandRepair P o u a f) (two : FaceStrandRepair P o v b h)
    (disjoint : ∀ e : Edge G, load P f e = load P (trianglePotential P o) e ∨
      load P h e = load P (trianglePotential P o) e) :
    let F := fun x => f x + h x - trianglePotential P o x
    Binary P F ∧ (supp P F).card = (TriangleRoot.support P o).card ∧
      ∀ g, occupancyQ P F g = (faceValue P o g.val : ℚ) +
        (if g = a then 1 else 0) + (if g = b then 1 else 0) -
        (if g = u then 1 else 0) - (if g = v then 1 else 0) := by
  classical
  let p := trianglePotential P o
  let F := fun x => f x + h x - p x
  have eq (e : Edge G) : load P F e = load P f e + load P h e - load P p e := by
    unfold load F
    split <;> ring
  have binF : Binary P F := by
    intro e
    rw [eq]
    rcases disjoint e with hf|hh
    · rw [hf,add_comm,add_sub_cancel_right]
      exact two.cuts.binary e
    · rw [hh,add_sub_cancel_right]
      exact one.cuts.binary e
  have binP : Binary P p := by
    intro e
    rw [show load P p e = _ from unit_load P o white e]
    split <;> simp
  have mass (q : Fin n → ℚ) (hq : Binary P q) :
      (∑ e : Edge G, load P q e) = ((supp P q).card : ℚ) := by
    have per (e : Edge G) : load P q e = if 0 < load P q e then 1 else 0 := by
      rcases hq e with z|one
      · simp [z]
      · simp [one]
    rw [Finset.sum_congr rfl (fun e _ => per e)]
    simp [supp,Finset.sum_boole]
  have total := congrArg (fun z : Edge G → ℚ => ∑ e, z e) (funext eq)
  change (∑ e : Edge G, load P F e) = ∑ e : Edge G, (load P f e + load P h e - load P p e) at total
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,mass F binF,mass f one.cuts.binary,
    mass h two.cuts.binary,mass p binP] at total
  change ((supp P F).card : ℚ) = (supp P f).card + (supp P h).card -
    (TriangleRoot.support P o).card at total
  rw [one.card,two.card] at total
  refine ⟨binF,by exact_mod_cast (show ((supp P F).card : ℚ) = (TriangleRoot.support P o).card by linarith),?_⟩
  intro g
  rw [joined_occupancy P o,one.occupancy,two.occupancy,triangle_occupancy P o]
  ring

/-- For the residue-two port, the two vacated faces meet at an actual primal
vertex. Filling its empty star restores all face occupancy and adds exactly
three selected edges. The third incident face is the unique extra unit. -/
theorem adjacent_fill_joined_ports {u v a b c : Face G} {x : Fin n} {f h : Fin n → ℚ}
    (white : P.part o = true) (one : FaceStrandRepair P o u a f) (two : FaceStrandRepair P o v b h)
    (disjoint : ∀ e : Edge G, load P f e = load P (trianglePotential P o) e ∨
      load P h e = load P (trianglePotential P o) e)
    (uv : u ≠ v) (uc : u ≠ c) (vc : v ≠ c)
    (star : ∀ g : Face G, x ∈ g.val ↔ g = u ∨ g = v ∨ g = c)
    (profile : ∀ g : Face G, faceValue P o g.val =
      1 - (if g = a then 1 else 0) - (if g = b then 1 else 0)) :
    let F := anchorPotential P (fun v => f v + h v - trianglePotential P o v) x
    Binary P F ∧ (supp P F).card = (TriangleRoot.support P o).card + 3 ∧
      (∀ e : Edge G, atVertex x e → load P F e = 1) ∧
      ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0) := by
  classical
  let F := fun v => f v + h v - trianglePotential P o v
  obtain ⟨bin,cost,occ⟩ := adjacent_join_face_repairs P o white one two disjoint
  have original (g : Face G) : occupancyQ P F g = 1 - (if g = u then 1 else 0) - (if g = v then 1 else 0) := by
    rw [show occupancyQ P F g = _ from occ g]
    have old : (faceValue P o g.val : ℚ) = 1 - (if g = a then 1 else 0) - (if g = b then 1 else 0) := by
      exact_mod_cast profile g
    rw [old]
    ring
  have xu := (star u).mpr (.inl rfl)
  have xv := (star v).mpr (.inr (.inl rfl))
  have empty (e : Edge G) (xe : atVertex x e) : load P F e = 0 :=
    empty_star_of_two_holes P xu xv uv (f := F) bin
      (by norm_num [original,uv]) (by norm_num [original,uv.symm]) xe
  obtain ⟨newBin,addThree⟩ := Branch222.fill_triangle P F bin x empty
  refine ⟨newBin,addThree.trans (congrArg (·+3) cost),fun e he => ?_,?_⟩
  · simp [F,anchor_load,he,empty e he]
  · intro g
    change occupancyQ P (anchorPotential P F x) g = _
    rw [Branch222.anchor_occupancy P F x g,original]
    simp only [star]
    by_cases gu : g = u
    · subst g; simp [uv,uc]
    by_cases gv : g = v
    · subst g; simp [uv.symm,vc]
    by_cases gc : g = c <;> simp [gu,gv,gc,uc.symm,vc.symm]

#print axioms adjacent_join_face_repairs
#print axioms adjacent_fill_joined_ports
end HeZhang.FacialMap.Sphere.Branch330
