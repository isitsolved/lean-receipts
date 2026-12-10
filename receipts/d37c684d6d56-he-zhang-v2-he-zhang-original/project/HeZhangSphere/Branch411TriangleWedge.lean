import HeZhangSphere.Branch411FaceQuota

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- An integer low wedge of the distance from the three root corners. -/
def faceLowWedge (q : Face G) (z : Fin n) : Prop :=
  z ∈ q.val ∧ P.part z = true ∧ dist P o (center z) < dist P o (corner q) ∧
  ∀ b, Touch q.val z b → dist P o (corner q) < dist P o (center b)

structure FaceArrival (p q : Face G) (u z : Fin n) : Prop where
  fan : TriangleRoot.Fan P o p u
  wedge : faceLowWedge P o q z
  across : z ∈ G.neighbors u
  leftOld : z ∉ p.val
  leftNew : u ∉ q.val
  rise : dist P o (corner p) + 6 = dist P o (corner q)
  color : ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c q = c p

/-- Lift at the white tip to an attaining point source and transfer the
preceding fan back to the minimum of the three source distances. -/
theorem face_wedge_predecessor {q : Face G} {z : Fin n} (wedge : faceLowWedge P o q z) :
    ∃ p u, FaceArrival P o p q u z := by
  obtain ⟨zq,wz,low,blackHigh⟩ := wedge
  obtain ⟨a,oa,az⟩ := attains P o (center z)
  have uz := triangle_inequality P o (MeshStep.radiusRev (P := P) zq)
  have dz := triangle_inequality P o (MeshStep.radius (P := P) zq)
  have r_z := residue P o (center z)
  have r_q := residue P o (corner q)
  simp only [phase,wz,if_true] at uz dz r_z r_q
  have sh : dist P o (center z) + 2 = dist P o (corner q) := by omega
  have qa := height_le_step a (MeshStep.radiusRev (P := P) zq)
  simp only [phase,wz,if_true] at qa
  have att : height P a (corner q) = dist P o (corner q) := by have := dist_le P o (corner q) oa; omega
  have onPoint : Fold.LowWedge P a q z := by
    refine ⟨zq,wz,by omega,?_⟩
    intro b touch
    have hi := blackHigh b touch
    have le := dist_le P o (center b) oa
    omega
  obtain ⟨p,u,fan,ar⟩ := Fold.low_wedge_predecessor P a onPoint
  have tgt (f : Face G) (zf : z ∈ f.val) : dist P o (corner q) ≤ dist P o (corner f) := by
    obtain ⟨i,t,t'⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
      (List.mem_toFinset.mp f.property) zq zf
    have bi : P.part i = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),wz]
    have hi := blackHigh i t
    have rad := triangle_inequality P o (MeshStep.radius (P := P) (Fold.touch_ends t').2)
    have mf := residue P o (corner f)
    simp [phase,bi] at rad mf
    omega
  have start := triangle_inequality P o (MeshStep.radius (P := P) fan.2.1)
  have cross := triangle_inequality P o (MeshStep.across (P := P) ar.across)
  have stop := triangle_inequality P o (MeshStep.radiusRev (P := P) zq)
  simp [phase,fan.1,wz] at start cross stop
  have pb := dist_le P o (corner p) oa
  have rise := ar.unitRise
  have ph : dist P o (corner p)+6 = dist P o (corner q) := by omega
  refine ⟨p,u,⟨fan.1,fan.2.1,?_⟩,⟨zq,wz,low,blackHigh⟩,ar.across,ar.leftOld,ar.leftNew,ph,?_⟩
  · intro f uf fp
    have lb := tgt f (other_corners_shared ar.across fan.2.1 ar.leftOld uf fp)
    have ub := dist_le P o (corner f) oa
    rw [fan.2.2 f uf fp] at ub
    omega
  · intro c proper
    exact (arrival_color P a c proper fan ar).trans (Fold.fan_root_color P a c proper fan).symm

theorem unique_face_off_edge {u z : Fin n} (adj : z ∈ G.neighbors u)
    {q t : Face G} (zq : z ∈ q.val) (zt : z ∈ t.val) (uq : u ∉ q.val) (ut : u ∉ t.val) : q = t := by
  obtain ⟨a,b,ab,ua,za,ub,zb⟩ := Fold.edge_faces adj
  have aq : a ≠ q := fun e => uq (e ▸ ua)
  have bq : b ≠ q := fun e => uq (e ▸ ub)
  rcases Fold.triangle_faces za zb zq ab aq bq zt with h|h|h
  · exact False.elim (ut (h.symm ▸ ua))
  · exact False.elim (ut (h.symm ▸ ub))
  · exact h.symm

/-- The sole outgoing ray permits only one white low wedge in an integer
band, even if the two alleged wedges lie on different faces. -/
theorem one_face_wedge_at_height (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q t : Face G} {z w : Fin n} (a : faceLowWedge P o q z) (b : faceLowWedge P o t w)
    (heightEq : dist P o (corner q) = dist P o (corner t)) : q = t ∧ z = w := by
  obtain ⟨p,u,pa⟩ := face_wedge_predecessor P o a
  obtain ⟨g,v,gb⟩ := face_wedge_predecessor P o b
  obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj pa.fan gb.fan (by
    have x := pa.rise
    have y := gb.rise
    omega)
  have zw := Fold.next_white_unique pa.fan.2.1 pa.across gb.across pa.leftOld gb.leftOld
  subst w
  exact ⟨unique_face_off_edge pa.across a.1 b.1 pa.leftNew gb.leftNew,rfl⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_wedge_predecessor
#print axioms HeZhang.FacialMap.Sphere.Branch411.one_face_wedge_at_height
