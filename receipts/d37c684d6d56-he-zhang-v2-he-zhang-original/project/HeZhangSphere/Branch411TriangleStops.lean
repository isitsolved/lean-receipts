import HeZhangSphere.Branch411TriangleSaddle

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

theorem triangle_corner_zero (q : Face G) : dist P o (corner q) = 0 ↔ o ∈ q.val := by
  refine ⟨fun h => ?_, at_corner P o⟩
  obtain ⟨a,oa,att⟩ := attains P o (corner q)
  by_cases eq : q = a
  · exact eq ▸ oa
  · obtain ⟨_,_,lo⟩ := Fold.lower_incident_center P a eq
    omega

theorem face_fan_neighbor_high {q : Face G} {b z : Fin n}
    (fan : TriangleRoot.Fan P o q b) (zq : z ∈ q.val) (bz : z ∈ G.neighbors b) :
    dist P o (corner q) < dist P o (center z) := by
  obtain ⟨a,oa,att⟩ := attains P o (center z)
  have white : P.part z = true := by simp [P.cross _ _ bz,fan.1]
  have modZ := residue P o (center z)
  have modQ := residue P o (corner q)
  simp [phase,white] at modZ modQ
  apply lt_of_not_ge
  intro low
  have eq : height P a (corner q) = dist P o (corner q) := by
    have lo := dist_le P o (corner q) oa
    have hi := height_le_step a (MeshStep.radiusRev (P := P) zq)
    simp [phase,white] at hi
    omega
  have lift : Fold.Fan P a q b := by
    refine ⟨fan.1,fan.2.1,fun g bg gq => ?_⟩
    have lower := dist_le P o (corner g) oa
    rw [fan.2.2 g bg gq,←eq] at lower
    have toB := height_le_step a (MeshStep.radius (P := P) fan.2.1)
    have fromB := height_le_step a (MeshStep.radiusRev (P := P) bg)
    simp [phase,fan.1] at toB fromB
    omega
  have hi := Fold.fan_neighbor_high P a lift zq bz
  omega

/-- A face with two high white vertices is all high on its black
vertices. Away from the root it has a white low wedge. -/
theorem two_high_face_wedge {q : Face G} (no : o ∉ q.val) {x y : Fin n}
    (xq : x ∈ q.val) (yq : y ∈ q.val) (xy : x ≠ y) (wx : P.part x = true) (wy : P.part y = true)
    (hx : dist P o (corner q) < dist P o (center x)) (hy : dist P o (corner q) < dist P o (center y)) :
    ∃ z, faceLowWedge P o q z := by
  obtain ⟨a,oa,att⟩ := attains P o (corner q)
  obtain ⟨z,zq,lo⟩ := Fold.lower_incident_center P a (q := q) (fun eq => no (eq ▸ oa))
  have low := dist_le P o (center z) oa
  have blackHigh {u : Fin n} (uq : u ∈ q.val) (uB : P.part u = false) :=
    all_black_above P o xq yq xy wx wy hx hy uq uB
  have wz : P.part z = true := by
    cases e : P.part z
    · have := blackHigh zq e
      omega
    · rfl
  exact ⟨z,zq,wz,by omega,fun b bz => blackHigh (Fold.touch_ends bz).2
    (by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) bz),wz])⟩

/-- The beginning of a terminating band, together with its actual
predecessor fan and its white endpoint. -/
structure LastFaceBand (p q : Face G) (u z : Fin n) : Prop where
  fan : TriangleRoot.Fan P o p u
  zq : z ∈ q.val
  across : z ∈ G.neighbors u
  leftOld : z ∉ p.val
  leftNew : u ∉ q.val
  stopped : dist P o (corner q) ≠ dist P o (corner p)+6 ∨ ∀ b, ¬TriangleRoot.Fan P o q b

theorem FaceArrival.lastBand {p q u z} (a : FaceArrival P o p q u z)
    (dead : ∀ b, ¬TriangleRoot.Fan P o q b) : LastFaceBand P o p q u z :=
  ⟨a.fan,a.wedge.1,a.across,a.leftOld,a.leftNew,Or.inr dead⟩

theorem last_face_band_height (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {p q u z} (stop : LastFaceBand P o p q u z) {a b} (live : TriangleRoot.Fan P o a b) :
    dist P o (corner a) ≤ dist P o (corner p) := by
  apply le_of_not_gt
  intro tall
  let k := dist P o (corner p)/6
  have mod := residue P o (corner p)
  simp only [phase] at mod
  have pk : dist P o (corner p) = 6*k := by unfold k; omega
  obtain ⟨s,t,v,w,d,fan,next,sk,tk,across,old,new,wt⟩ := face_fan_prefix P o live k (by omega)
  obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj stop.fan fan (pk.trans sk.symm)
  have zw := Fold.next_white_unique stop.fan.2.1 stop.across across stop.leftOld old
  subst w
  have eq := unique_face_off_edge across stop.zq wt stop.leftNew new
  rcases stop.stopped with no|dead
  · exact no (by rw [eq,tk]; omega)
  · exact dead d (eq.symm ▸ next)

theorem last_face_band_unique (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {p q u z a b v w} (one : LastFaceBand P o p q u z) (two : LastFaceBand P o a b v w) :
    p = a ∧ q = b ∧ u = v ∧ z = w := by
  have hi := last_face_band_height P o white oi oj ij si sj one two.fan
  have lo := last_face_band_height P o white oi oj ij si sj two one.fan
  obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj one.fan two.fan (le_antisymm lo hi)
  have zw := Fold.next_white_unique one.fan.2.1 one.across two.across one.leftOld two.leftOld
  subst w
  exact ⟨rfl,unique_face_off_edge one.across one.zq two.zq one.leftNew two.leftNew,rfl,rfl⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.last_face_band_unique
