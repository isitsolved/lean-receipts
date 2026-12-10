import HeZhangSphere.Branch411TriangleDegree
import HeZhangSphere.Branch600Bands

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

theorem face_fan_no_lower_black {q : Face G} {b w : Fin n} (fan : TriangleRoot.Fan P o q b)
    (wq : w ∈ q.val) (black : P.part w = false) :
    dist P o (corner q) < dist P o (center w) := by
  obtain ⟨a,oa,att⟩ := attains P o (center w)
  have le := dist_le P o (corner q) oa
  by_cases eq : height P a (corner q) = dist P o (corner q)
  · have lift : Fold.Fan P a q b := by
      refine ⟨fan.1,fan.2.1,fun g bg gq => ?_⟩
      have lower := dist_le P o (corner g) oa
      rw [fan.2.2 g bg gq,←eq] at lower
      have toB := height_le_step a (MeshStep.radius (P := P) fan.2.1)
      have fromB := height_le_step a (MeshStep.radiusRev (P := P) bg)
      simp [phase,fan.1] at toB fromB
      omega
    have hi := Fold.fan_black_high P a lift w wq black
    omega
  · have h0 := height_mod P a (corner q)
    have d0 := residue P o (corner q)
    have rad := height_le_step a (MeshStep.radiusRev (P := P) wq)
    simp only [phase] at h0 d0
    simp [phase,black] at rad
    omega

private theorem face_fan_transfer {a p q : Face G} {u b} (oa : o ∈ a.val)
    (att : height P a (corner q) = dist P o (corner q)) (f : TriangleRoot.Fan P o q b)
    (old : Fold.Fan P a p u) (step : Fold.Follows P a p u q b) :
    height P a (corner p) = dist P o (corner p) ∧ TriangleRoot.Fan P o p u := by
  obtain ⟨z,zq,uz,zp,uq,wz,low,far⟩ := step.witness
  have first := triangle_inequality P o (MeshStep.radius (P := P) old.2.1)
  have mid := triangle_inequality P o (MeshStep.across (P := P) uz)
  have last := triangle_inequality P o (MeshStep.radiusRev (P := P) zq)
  simp [phase,old.1,wz] at first mid last
  have le := dist_le P o (corner p) oa
  have rise := step.unitRise
  have pa : height P a (corner p) = dist P o (corner p) := by omega
  refine ⟨pa,old.1,old.2.1,fun g ug gp => ?_⟩
  have zg := other_corners_shared uz old.2.1 zp ug gp
  obtain ⟨i,qi,gi⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp g.property) zq zg
  have bl : P.part i = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) qi),wz]
  have ih := face_fan_no_lower_black P o f (Fold.touch_ends qi).2 bl
  have ri := triangle_inequality P o (MeshStep.radius (P := P) (f := g) (Fold.touch_ends gi).2)
  simp [phase,bl] at ri
  have lo := residue P o (corner g)
  have hi := residue P o (corner q)
  simp only [phase] at lo hi
  have upper := dist_le P o (corner g) oa
  rw [old.2.2 g ug gp] at upper
  omega

/-- Every earlier band of a triangular fan trace still uses actual
triangular fans in both adjacent bands. -/
theorem face_fan_prefix {q : Face G} {b : Fin n} (f : TriangleRoot.Fan P o q b)
    (k : ℕ) (before : 6*k < dist P o (corner q)) :
    ∃ (p t : Face G) (u z w : Fin n), TriangleRoot.Fan P o p u ∧ TriangleRoot.Fan P o t w ∧
      dist P o (corner p) = 6*k ∧ dist P o (corner t) = 6*(k+1) ∧ z ∈ G.neighbors u ∧ z ∉ p.val ∧ u ∉ t.val ∧ z ∈ t.val := by
  obtain ⟨a,base,l,oa,_,trace,eq⟩ := traces_to_root P o f
  have earlier {l q b} (trace : Fold.Arm P a base l q b) (f : TriangleRoot.Fan P o q b)
      (exactHeight : dist P o (corner q) = 6*l) (lt : k < l) :
      ∃ (p t : Face G) (u z w : Fin n), TriangleRoot.Fan P o p u ∧ TriangleRoot.Fan P o t w ∧
        dist P o (corner p) = 6*k ∧ dist P o (corner t) = 6*(k+1) ∧ z ∈ G.neighbors u ∧ z ∉ p.val ∧ u ∉ t.val ∧ z ∈ t.val := by
    induction trace with
    | start => omega
    | @step j p u q b prev step next ih =>
      have aq := Branch600.arm_height P a (prev.step step next)
      have atQ : height P a (corner q) = dist P o (corner q) := aq.trans exactHeight.symm
      obtain ⟨oldExact,old⟩ := face_fan_transfer P o oa atQ f (prev.fan P a) step
      have oldBand : dist P o (corner p) = 6*j := oldExact.symm.trans (Branch600.arm_height P a prev)
      by_cases atK : k = j
      · obtain ⟨z,zq,uz,zp,uq,_,_,_⟩ := step.witness
        exact ⟨p,q,u,z,b,old,f,by omega,by omega,uz,zp,uq,zq⟩
      · exact ih old oldBand (by omega)
  exact earlier trace f eq (by omega)

theorem no_three_touches {q : Face G} {b u v w : Fin n}
    (bq : b ∈ q.val) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (bu : Touch q.val b u) (bv : Touch q.val b v) (bw : Touch q.val b w) : False := by
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,rfl⟩ := L.corners q bq
  have adj {x y : Fin n} (h : Touch (L.face i).val x y) := touch_adj (List.mem_toFinset.mp (L.face i).property) h
  obtain ⟨j,rfl⟩ := L.neighbors u (adj bu)
  obtain ⟨k,rfl⟩ := L.neighbors v (adj bv)
  obtain ⟨l,rfl⟩ := L.neighbors w (adj bw)
  have ij := (L.touches i j).mp bu
  have ik := (L.touches i k).mp bv
  have il := (L.touches i l).mp bw
  have jk : j ≠ k := fun e => uv (congrArg L.nbr e)
  have jl : j ≠ l := fun e => uw (congrArg L.nbr e)
  have kl : k ≠ l := fun e => vw (congrArg L.nbr e)
  omega

/-- A face-root saddle is a hexagon with a black low corner and a unique
incoming white wedge. A continuation of the outgoing ray is impossible
at such a face because every black on a fan is above its corner. -/
theorem face_saddle_geometry (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (saddle : 2 < faceDegree P o q) :
    q.val.length = 6 ∧ (faceLows P o q false).Nonempty ∧ (∃ z, faceLowWedge P o q z) ∧
      ∀ b, ¬TriangleRoot.Fan P o q b := by
  classical
  have noRoot : o ∉ q.val := fun oq => (by rw [root_corner_degree P o white oq] at saddle; omega)
  have dif := face_degree_low_difference P o white q
  simp only [if_neg noRoot,add_zero] at dif
  have cap := face_low_cap P o q true
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have bad : (faceLows P o q false).card ≠ 0 := by
    intro zero
    have empty := Finset.card_eq_zero.mp zero
    obtain ⟨z,m,w,n,zw⟩ := Finset.one_lt_card.mp (show 1 < (faceLows P o q true).card by omega)
    have one {x} (h : x ∈ faceLows P o q true) : faceLowWedge P o q x :=
      wedge_of_no_low_neighbor P o h (fun _ _ => by simp [empty])
    exact zw (one_face_wedge_at_height P o white oi oj ij si sj (one m) (one n) rfl).2
  have one : (faceLows P o q false).card = 1 := by omega
  have three : (faceLows P o q true).card = 3 := by omega
  obtain ⟨b,single⟩ := Finset.card_eq_one.mp one
  have bm : b ∈ faceLows P o q false := by rw [single]; simp
  obtain ⟨bq,black,low⟩ := (face_low_mem P o).mp bm
  have dead (u) (f : TriangleRoot.Fan P o q u) : False :=
    Nat.lt_asymm low (face_fan_no_lower_black P o f bq black)
  refine ⟨by omega,⟨b,bm⟩,?_,dead⟩
  have tip : ∃ z ∈ faceLows P o q true, ¬Touch q.val b z := by
    apply Classical.byContradiction
    intro none
    have all (z) (zm : z ∈ faceLows P o q true) : Touch q.val b z :=
      Classical.byContradiction (fun out => none ⟨z,zm,out⟩)
    obtain ⟨x,mx,y,my,z,mz,xy,xz,yz⟩ := Finset.two_lt_card.mp (show 2 < (faceLows P o q true).card by omega)
    exact no_three_touches bq xy xz yz (all x mx) (all y my) (all z mz)
  obtain ⟨z,mz,notTouch⟩ := tip
  refine ⟨z,wedge_of_no_low_neighbor P o mz ?_⟩
  intro t zt mt
  have e := Finset.mem_singleton.mp (single ▸ mt)
  exact notTouch (e ▸ zt.symm)

theorem only_one_face_saddle (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q t : Face G} (qs : 2 < faceDegree P o q) (ts : 2 < faceDegree P o t) : q = t := by
  obtain ⟨_,_,⟨z,zw⟩,deadQ⟩ := face_saddle_geometry P o white oi oj ij si sj qs
  obtain ⟨_,_,⟨w,ww⟩,deadT⟩ := face_saddle_geometry P o white oi oj ij si sj ts
  have below {q t : Face G} {z w : Fin n} (zw : faceLowWedge P o q z) (ww : faceLowWedge P o t w)
      (dead : ∀ u, ¬TriangleRoot.Fan P o q u) (lt : dist P o (corner q) < dist P o (corner t)) : False := by
    obtain ⟨a,u,arrival⟩ := face_wedge_predecessor P o zw
    obtain ⟨b,v,next⟩ := face_wedge_predecessor P o ww
    have ahead : dist P o (corner a) < dist P o (corner b) := by
      have old := arrival.rise
      have new := next.rise
      omega
    have mod := residue P o (corner a)
    simp only [phase] at mod
    let k := dist P o (corner a)/6
    have ah : dist P o (corner a) = 6*k := by unfold k; omega
    obtain ⟨p,g,s,y,c,fan,nextFan,pHeight,_,across,outOld,outNew,yg⟩ :=
      face_fan_prefix P o next.fan k (by omega)
    obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj arrival.fan fan (by omega)
    have zy := Fold.next_white_unique arrival.fan.2.1 arrival.across across arrival.leftOld outOld
    subst y
    have qg := unique_face_off_edge across zw.1 yg arrival.leftNew outNew
    exact dead c (qg.symm ▸ nextFan)
  rcases lt_trichotomy (dist P o (corner q)) (dist P o (corner t)) with lt|eq|gt
  · exact False.elim (below zw ww deadQ lt)
  · exact (one_face_wedge_at_height P o white oi oj ij si sj zw ww eq).1
  · exact False.elim (below ww zw deadT gt)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_saddle_geometry
#print axioms HeZhang.FacialMap.Sphere.Branch411.only_one_face_saddle
