import HeZhangSphere.TriangleRoot

namespace HeZhang.FacialMap.Sphere.TriangleRoot
open Site
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

def Fan (q : Face G) (b : Fin n) : Prop := P.part b = false ∧ b ∈ q.val ∧
  ∀ f : Face G, b ∈ f.val → f ≠ q → dist P o (corner f) = dist P o (corner q) + 6

private theorem lift_fan {q a : Face G} {b} (f : Fan P o q b) (oa : o ∈ a.val)
    (att : height P a (corner q) = dist P o (corner q)) : Fold.Fan P a q b := by
  refine ⟨f.1,f.2.1,fun g bg gq => ?_⟩
  have lb := dist_le P o (corner g) oa
  rw [f.2.2 g bg gq,← att] at lb
  have ab := height_le_step a (MeshStep.radius (P := P) f.2.1)
  have ba := height_le_step a (MeshStep.radiusRev (P := P) bg)
  simp [phase,f.1] at ab ba
  omega

private theorem black_high {q : Face G} {b} (fan : Fan P o q b) {i} (iq : i ∈ q.val)
    (black : P.part i = false) : dist P o (corner q) < dist P o (center i) := by
  obtain ⟨a,oa,att⟩ := attains P o (center i)
  by_cases eq : height P a (corner q) = dist P o (corner q)
  · have h := Fold.fan_black_high P a (lift_fan P o fan oa eq) i iq black
    rwa [eq,att] at h
  have lo := dist_le P o (corner q) oa
  have a0 := height_mod P a (corner q)
  have d0 := residue P o (corner q)
  have rad := height_le_step a (MeshStep.radiusRev (P := P) iq)
  simp only [phase] at a0 d0 rad
  simp [black] at rad
  omega

/-- A point-source predecessor of an attained fan remains a fan of the
minimum distance. All of its upper corners are incident to the intervening
white centroid and bounded from below by black neighbors at the new corner. -/
private theorem transfer {a p q : Face G} {u b} (oa : o ∈ a.val)
    (att : height P a (corner q) = dist P o (corner q)) (f : Fan P o q b)
    (old : Fold.Fan P a p u) (step : Fold.Follows P a p u q b) :
    height P a (corner p) = dist P o (corner p) ∧ Fan P o p u := by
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
  have ih := black_high P o f (Fold.touch_ends qi).2 bl
  have ri := triangle_inequality P o (MeshStep.radius (P := P) (f := g) (Fold.touch_ends gi).2)
  simp [phase,bl] at ri
  have lo := residue P o (corner g)
  have hi := residue P o (corner q)
  simp only [phase] at lo hi
  have upper := dist_le P o (corner g) oa
  rw [old.2.2 g ug gp] at upper
  omega

private theorem origin {a q : Face G} {base b k} (oa : o ∈ a.val)
    (arm : Fold.Arm P a base k q b) (att : height P a (corner q) = dist P o (corner q))
    (fan : Fan P o q b) : Fan P o a base := by
  induction arm with
  | start f => exact fan
  | step prev step f ih =>
    obtain ⟨eq,old⟩ := transfer P o oa att fan (prev.fan P a) step
    exact ih eq old

/-- Every triangle-source fan traces to an actual root corner and an
admissible black starting triangle there. The point-source arm encodes the
entire trace, with unchanged integer heights. -/
theorem traces_to_root {q : Face G} {b} (fan : Fan P o q b) :
    ∃ a : Face G, ∃ base k, o ∈ a.val ∧ Fan P o a base ∧ Fold.Arm P a base k q b ∧
      dist P o (corner q) = 6*k := by
  obtain ⟨a,oa,att⟩ := attains P o (corner q)
  obtain ⟨base,k,path,len⟩ := Fold.every_fan_on_arm P a (lift_fan P o fan oa att)
  exact ⟨a,base,k,oa,origin P o oa path att fan,path,by omega⟩

theorem origin_not_adjacent {a : Face G} {b} (fan : Fan P o a b)
    (oa : o ∈ a.val) : b ∉ G.neighbors o := by
  intro adj
  obtain ⟨f,g,fg,of',bf,og,bg⟩ := Fold.edge_faces adj
  have no {t : Face G} (ot : o ∈ t.val) (bt : b ∈ t.val) : t = a := by
    by_contra ne
    have h := fan.2.2 t bt ne
    rw [at_corner P o ot,at_corner P o oa] at h
    omega
  exact fg ((no of' bf).trans (no og bg).symm)

private theorem black_neighbors (white : P.part o = true) {a : Face G} (oa : o ∈ a.val) :
    ∃ i j, i ≠ j ∧ i ∈ a.val ∧ j ∈ a.val ∧ P.part i = false ∧ P.part j = false ∧
      i ∈ G.neighbors o ∧ j ∈ G.neighbors o := by
  have am := List.mem_toFinset.mp a.property
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors am oa
  have ai := touch_adj am ti
  have aj := touch_adj am tj
  exact ⟨i,j,ij,(Fold.touch_ends ti).2,(Fold.touch_ends tj).2,
    by simp [P.cross _ _ ai,white],by simp [P.cross _ _ aj,white],ai,aj⟩

theorem no_square_origin (white : P.part o = true) {a : Face G} (oa : o ∈ a.val)
    (sq : a.val.length = 4) (b : Fin n) : ¬ Fan P o a b := by
  intro f
  have out := origin_not_adjacent P o f oa
  obtain ⟨i,j,ij,ia,ja,bi,bj,io,jo⟩ := black_neighbors P o white oa
  let blacks := a.val.filter (fun x => !P.part x)
  have nd : [b,i,j].Nodup := by simp [List.nodup_cons,ij,show b ≠ i from fun e => out (e ▸ io),
      show b ≠ j from fun e => out (e ▸ jo)]
  have count := packing_length _ blacks nd (by
    simp [blacks,f.1,f.2.1,ia,ja,bi,bj])
  have w := Fold.face_whites P a
  have size := (List.filter_append_perm P.part a.val).length_eq
  simp only [List.length_append] at size
  change 3 ≤ (a.val.filter (fun x => !P.part x)).length at count
  omega

theorem no_fans_three_squares (white : P.part o = true) (squares : ∀ a : Face G, o ∈ a.val → a.val.length = 4)
    (q : Face G) (b : Fin n) : ¬Fan P o q b := by
  intro f
  obtain ⟨a,base,_,oa,old,_⟩ := traces_to_root P o f
  exact no_square_origin P o white oa (squares a oa) base old

private theorem one_origin_at_corner (white : P.part o = true) {a : Face G} (oa : o ∈ a.val)
    {u v : Fin n} (f : Fan P o a u) (g : Fan P o a v) : u = v := by
  by_contra uv
  obtain ⟨i,j,ij,ia,ja,bi,bj,io,jo⟩ := black_neighbors P o white oa
  have nu := origin_not_adjacent P o f oa
  have nv := origin_not_adjacent P o g oa
  let blacks := a.val.filter (fun x => !P.part x)
  have nd : [u,v,i,j].Nodup := by
    simp [List.nodup_cons,uv,ij,show u ≠ i from fun e => nu (e ▸ io),
      show u ≠ j from fun e => nu (e ▸ jo),show v ≠ i from fun e => nv (e ▸ io),
      show v ≠ j from fun e => nv (e ▸ jo)]
  have count := packing_length _ blacks nd (by simp [blacks,f.1,g.1,f.2.1,g.2.1,ia,ja,bi,bj])
  have w := Fold.face_whites P a
  have size := (List.filter_append_perm P.part a.val).length_eq
  have len := (G.facial _ (List.mem_toFinset.mp a.property)).2
  simp only [List.length_append] at size
  change 4 ≤ (a.val.filter (fun x => !P.part x)).length at count
  omega

/-- Two square corners of a root triangle leave at most one outgoing
convex-fold fan at each height everywhere on the sphere. -/
theorem one_fan_at_height (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q t : Face G} {u v : Fin n} (f : Fan P o q u) (g : Fan P o t v)
    (same : dist P o (corner q) = dist P o (corner t)) : q = t ∧ u = v := by
  obtain ⟨a,x,k,oa,ax,arm,ak⟩ := traces_to_root P o f
  obtain ⟨b,y,l,ob,by',arm',bl⟩ := traces_to_root P o g
  have ai : i ≠ a := fun e => no_square_origin P o white oi si x (e ▸ ax)
  have aj : j ≠ a := fun e => no_square_origin P o white oj sj x (e ▸ ax)
  have ba : b = a := by
    rcases Fold.triangle_faces oi oj oa ij ai aj ob with h|h|h
    · exact False.elim (no_square_origin P o white oi si y (h ▸ by'))
    · exact False.elim (no_square_origin P o white oj sj y (h ▸ by'))
    · exact h
  subst b
  have xy := one_origin_at_corner P o white oa ax by'
  have kl : k = l := by omega
  subst y; subst l
  exact arm.deterministic P a arm'

end HeZhang.FacialMap.Sphere.TriangleRoot
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.no_fans_three_squares
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.one_fan_at_height
