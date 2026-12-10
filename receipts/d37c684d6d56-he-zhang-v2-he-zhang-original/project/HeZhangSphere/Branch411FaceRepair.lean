import HeZhangSphere.Branch411FaceCut
import HeZhangSphere.Branch411TriangleSplice
import HeZhangSphere.Branch411FaceRoutes

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

theorem triangle_occupancy (g : Face G) :
    occupancyQ P (trianglePotential P o) g = (faceValue P o g.val : ℚ) := by
  have point (v : Fin n) : signedValue P (trianglePotential P o) v = (faceSigned P o v : ℚ) := by
    cases c : P.part v <;> simp [signedValue,trianglePotential,faceSigned,c]
  have sum (xs : List (Fin n)) :
      (xs.map (fun v => (faceSigned P o v : ℚ))).sum = ((xs.map (faceSigned P o)).sum : ℚ) := by
    induction xs with
    | nil => simp
    | cons v l ih => simp [ih]
  unfold occupancyQ faceValue
  rw [List.map_congr_left (fun v _ => point v)]
  exact sum _

private theorem FaceHighWedge.not_flat {q b} (wedge : FaceHighWedge P o q b) (white : P.part o = true) :
    ¬flatFace P o q := by
  intro flat
  obtain ⟨w,_,_,bw,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) wedge.onFace
  have low := wedge.low w bw
  have hi := wedge.high
  have wq := (Fold.touch_ends bw).2
  have wc : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) bw),wedge.black]
  have bRad := triangle_radius P o wedge.onFace
  have wRad := triangle_radius P o wq
  have mod := residue P o (corner q)
  simp [phase,wedge.black] at bRad mod
  simp [phase,wc] at wRad
  have bo : b ≠ o := fun eq => by have black := wedge.black; simp [eq,white] at black
  have eq := flat _ wedge.onFace _ wq
  by_cases wo : w = o
  · simp [triangleLevel,bo,wo] at eq
  · simp [triangleLevel,bo,wo] at eq
    omega

private theorem FaceStrand.flat_source_end {q t} (path : FaceStrand P o q t) (white : P.part o = true)
    (flat : flatFace P o q) : q = t := by
  cases path with
  | peak => rfl
  | extend move _ => exact False.elim (move.start.not_flat P o white flat)

structure FaceStrandRepair (q t : Face G) (f : Fin n → ℚ) : Prop where
  cuts : FaceCutRepair P o q f
  card : (supp P f).card = (TriangleRoot.support P o).card
  low : ∀ v, band P o v < dist P o (corner q)/6 → f v = trianglePotential P o v
  occupancy : ∀ g : Face G, occupancyQ P f g = (faceValue P o g.val : ℚ) +
      (if g = t then 1 else 0) - (if g = q then 1 else 0)
  spare : ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) →
      ∀ g : Face G, g ≠ t → flatFace P o g → c g = c q →
      ∀ v ∈ g.val, ∀ e : Edge G, atVertex v e → load P f e = load P (trianglePotential P o) e

/-- Process the higher suffix before changing the lower rhombus. Every
recorded pair then retains its exact displacement and preserves the
entire star of any other plateau of the path's color. -/
theorem FaceStrand.repair {q t} (path : FaceStrand P o q t) (white : P.part o = true)
    (high : 0 < dist P o (corner q)) : ∃ f, FaceStrandRepair P o q t f := by
  classical
  induction path with
  | @peak q flat =>
    have bin : Binary P (trianglePotential P o) := by
      intro e
      unfold trianglePotential
      rw [unit_load P o white]
      split <;> simp
    refine ⟨trianglePotential P o,⟨bin,fun _ => Or.inl rfl,fun _ _ _ _ _ diff _ => False.elim (diff rfl)⟩,
      rfl,fun _ _ => rfl,?_,fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro g
    rw [triangle_occupancy]
    ring
  | @extend q p t b w move suffix ih =>
    have rise := move.rise
    obtain ⟨f,rep⟩ := ih (by omega)
    obtain ⟨bin,size⟩ := move.splice P o f rep.cuts.binary white high rep.low
    obtain ⟨lb,lw,lp⟩ := move.band P o
    let F := inwardPotential f b w
    have bw : b ≠ w := unequal G (dartOf G move.across)
    have fb := rep.low b (by omega)
    have fw := rep.low w (by omega)
    have Fb : F b = trianglePotential P o b - 1 := by simp [F,inwardPotential,fb,bw]
    have Fw : F w = trianglePotential P o w - 1 := by simp [F,inwardPotential,fw,bw.symm]
    have kept {v} (nb : v ≠ b) (nw : v ≠ w) : F v = f v := by simp [F,inwardPotential,nb,nw]
    have cuts : FaceCutRepair P o q F := by
      refine ⟨bin,?_,?_⟩
      · intro v
        by_cases vb : v = b
        · subst v
          exact Or.inr ⟨q,p,b,w,move,le_rfl,fun _ => rfl,Or.inl rfl,Fb,Fw⟩
        by_cases vw : v = w
        · subst v
          exact Or.inr ⟨q,p,b,w,move,le_rfl,fun _ => rfl,Or.inr rfl,Fb,Fw⟩
        rcases rep.cuts.history v with unchanged|⟨g,s,B,W,a,up,_,which,fB,fW⟩
        · exact Or.inl ((kept vb vw).trans unchanged)
        have preserve {v} (m : f v = trianglePotential P o v - 1) : F v = f v := by
          apply kept
          · intro h; subst v; linarith
          · intro h; subst v; linarith
        exact Or.inr ⟨g,s,B,W,a,by omega,fun h => by omega,which,(preserve fB).trans fB,(preserve fW).trans fW⟩
      · intro v z vW zW eq vMoved zMoved
        have vb : v ≠ b := fun h => by rw [h,move.start.black] at vW; contradiction
        have zb : z ≠ b := fun h => by rw [h,move.start.black] at zW; contradiction
        by_cases vw : v = w
        · subst v
          by_cases zw : z = w
          · exact zw.symm
          · exact False.elim (zMoved ((kept zb zw).trans (rep.low z (by omega))))
        by_cases zw : z = w
        · subst z
          exact False.elim (vMoved ((kept vb vw).trans (rep.low v (by omega))))
        exact rep.cuts.one_white v z vW zW eq
          (fun h => vMoved ((kept vb vw).trans h)) (fun h => zMoved ((kept zb zw).trans h))
    refine ⟨F,cuts,size.trans rep.card,?_,?_,?_⟩
    · intro v low
      have vb : v ≠ b := fun h => by subst v; omega
      have vw : v ≠ w := fun h => by subst v; omega
      exact (kept vb vw).trans (rep.low v (by omega))
    · intro g
      rw [show F = _ from rfl,move.transfers P o,rep.occupancy]
      ring
    · intro c proper g gt flat same x xg e inc
      have qp := move.same_color P o c proper
      have old := rep.spare c proper g gt flat (same.trans qp) x xg e inc
      suffices load P F e = load P f e from this.trans old
      apply Classical.byContradiction
      intro ne
      rcases move.changed_side P o f ne with qe|pe
      · have ends := side_contains qe
        have xq : x ∈ q.val := inc.elim (fun h => h ▸ ends.1) (fun h => h ▸ ends.2)
        have eq := around_distinct G c proper xg xq same
        exact move.start.not_flat P o white (eq ▸ flat)
      · have ends := side_contains pe
        have xp : x ∈ p.val := inc.elim (fun h => h ▸ ends.1) (fun h => h ▸ ends.2)
        have eq := around_distinct G c proper xg xp (same.trans qp)
        exact gt (eq.trans (suffix.flat_source_end P o white (eq ▸ flat)))

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceStrand.repair
