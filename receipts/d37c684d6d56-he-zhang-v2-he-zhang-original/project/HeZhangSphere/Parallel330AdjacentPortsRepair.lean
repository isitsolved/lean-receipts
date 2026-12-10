import HeZhangSphere.Parallel330AdjacentPortsSplit
import HeZhangSphere.Branch411FaceRepair

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

private theorem switch_wedge_not_flat {q b} (wedge : FaceHighWedge P o q b) (white : P.part o = true) :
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

private theorem switch_flat_source_end {q t} (path : FaceStrand P o q t) (white : P.part o = true)
    (flat : flatFace P o q) : q = t := by
  cases path with
  | peak => rfl
  | extend move _ => exact False.elim (switch_wedge_not_flat P o move.start white flat)

/-- Inward repair preserves all original vertex potentials outside the
strict upper component of its initial face. The same potential carries
the full splice occupancy, budget and level-cut certificates. -/
theorem face_strand_repair_localized {H : ℕ} {q t : Face G} (path : FaceStrand P o q t)
    (white : P.part o = true) (high : H < dist P o (corner q)) :
    ∃ f, FaceStrandRepair P o q t f ∧
      (∀ x, f x ≠ trianglePotential P o x →
        Via (fun z => H < dist P o z) (corner q) (center x)) ∧
      (∀ x y, P.part x = false → P.part y = false → band P o x = band P o y →
        f x ≠ trianglePotential P o x → f y ≠ trianglePotential P o y → x = y) := by
  classical
  induction path with
  | @peak q flat =>
    have bin : Binary P (trianglePotential P o) := by
      intro e
      unfold trianglePotential
      rw [unit_load P o white]
      split <;> simp
    refine ⟨trianglePotential P o,
      ⟨⟨bin,fun _ => Or.inl rfl,fun _ _ _ _ _ diff _ => False.elim (diff rfl)⟩,
        rfl,fun _ _ => rfl,?_,fun _ _ _ _ _ _ _ _ _ _ => rfl⟩,
      fun _ ne => False.elim (ne rfl),fun _ _ _ _ _ ne _ => False.elim (ne rfl)⟩
    intro g
    rw [triangle_occupancy]
    ring
  | @extend q p t b w move suffix ih =>
    have rise := move.rise
    obtain ⟨f,rep,localize,oneBlack⟩ := ih (by omega)
    obtain ⟨bin,size⟩ := move.splice P o f rep.cuts.binary white (by omega) rep.low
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
    refine ⟨F,⟨cuts,size.trans rep.card,?_,?_,?_⟩,?_,?_⟩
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
        exact switch_wedge_not_flat P o move.start white (eq ▸ flat)
      · have ends := side_contains pe
        have xp : x ∈ p.val := inc.elim (fun h => h ▸ ends.1) (fun h => h ▸ ends.2)
        have eq := around_distinct G c proper xg xp (same.trans qp)
        exact gt (eq.trans (switch_flat_source_end P o suffix white (eq ▸ flat)))

    · intro x changed
      obtain ⟨bb,ww,pp⟩ := face_inward_upper_paths P o high move
      by_cases xb : x = b
      · exact xb.symm ▸ bb
      by_cases xw : x = w
      · exact xw.symm ▸ ww
      have inPart := localize x (fun eq => changed ((kept xb xw).trans eq))
      exact ⟨pp.1,pp.2.trans inPart.2⟩

    · intro x y xB yB eq xMoved yMoved
      have xw : x ≠ w := fun h => by rw [h,move.white] at xB; contradiction
      have yw : y ≠ w := fun h => by rw [h,move.white] at yB; contradiction
      by_cases xb : x = b
      · subst x
        by_cases yb : y = b
        · exact yb.symm
        · exact False.elim (yMoved ((kept yb yw).trans (rep.low y (by omega))))
      by_cases yb : y = b
      · subst y
        exact False.elim (xMoved ((kept xb xw).trans (rep.low x (by omega))))
      exact oneBlack x y xB yB eq
        (fun h => xMoved ((kept xb xw).trans h)) (fun h => yMoved ((kept yb yw).trans h))

/-- Repairs supported in different strict upper components cannot
change the same edge load, even when its two endpoints are different. -/
theorem adjacent_localized_repairs_disjoint {H : ℕ} {u v : Face G} {f h : Fin n → ℚ}
    (separate : ¬Via (fun z => H < dist P o z) (corner u) (corner v))
    (one : ∀ x, f x ≠ trianglePotential P o x →
      Via (fun z => H < dist P o z) (corner u) (center x))
    (two : ∀ x, h x ≠ trianglePotential P o x →
      Via (fun z => H < dist P o z) (corner v) (center x)) :
    ∀ e : Edge G, load P f e = load P (trianglePotential P o) e ∨
      load P h e = load P (trianglePotential P o) e := by
  classical
  intro e
  by_contra! conflict
  have endpoint {q : Fin n → ℚ} (changed : load P q e ≠ load P (trianglePotential P o) e) :
      ∃ x, atVertex x e ∧ q x ≠ trianglePotential P o x := by
    by_contra! no
    have s := no _ (Or.inl rfl)
    have d := no _ (Or.inr rfl)
    exact changed (by simp [load,s,d])
  obtain ⟨x,xe,xf⟩ := endpoint conflict.1
  obtain ⟨y,ye,yh⟩ := endpoint conflict.2
  have vx := one x xf
  have vy := via_symm (two y yh)
  have bridge : Relation.ReflTransGen
      (fun a b => Spoke a b ∧ H < dist P o a ∧ H < dist P o b) (center x) (center y) := by
    rcases xe with s|s <;> rcases ye with d|d
    · rw [s.symm.trans d]
    · have adj : y ∈ G.neighbors x := s.symm ▸ d.symm ▸ adjacent G e.val
      exact .single ⟨.across adj,(via_symm vx).1,vy.1⟩
    · have adj : y ∈ G.neighbors x := s.symm ▸ d.symm ▸ G.symmetric _ _ (adjacent G e.val)
      exact .single ⟨.across adj,(via_symm vx).1,vy.1⟩
    · rw [s.symm.trans d]
  exact separate ⟨vx.1,(vx.2.trans bridge).trans vy.2⟩

#print axioms face_strand_repair_localized
#print axioms adjacent_localized_repairs_disjoint
end HeZhang.FacialMap.Sphere.Branch330
