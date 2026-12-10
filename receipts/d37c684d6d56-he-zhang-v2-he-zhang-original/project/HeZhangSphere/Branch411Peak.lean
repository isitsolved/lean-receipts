import HeZhangSphere.TriangleFan
import HeZhangSphere.Branch411Descent

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- At an unselected black star every neighboring white center is high
relative to any lowest incident corner. The corrected source level
excludes the white root itself from such a star. -/
private theorem flat_star {b} (black : P.part b = false)
    (flat : ∀ w ∈ G.neighbors b, triangleLevel P o w = triangleLevel P o b)
    (white : P.part o = true) :
    ∃ g : Face G, b ∈ g.val ∧ dist P o (corner g)+2 = dist P o (center b) ∧
      o ∉ G.neighbors b ∧ ∀ w ∈ G.neighbors b, dist P o (center w) = dist P o (corner g)+4 := by
  obtain ⟨a,oa,ha⟩ := attains P o (center b)
  obtain ⟨g,bg,eq⟩ := Fold.black_has_low_corner P a black
  have lb := dist_le P o (corner g) oa
  have ub := triangle_inequality P o (MeshStep.radius (P := P) bg)
  simp [phase,black] at ub
  have gh : dist P o (corner g)+2 = dist P o (center b) := by omega
  have bo : b ≠ o := by intro h; simp [h,white] at black
  have no : o ∉ G.neighbors b := by intro h; have := flat o h; simp [triangleLevel,bo] at this
  refine ⟨g,bg,gh,no,?_⟩
  intro w bw
  have ne : w ≠ o := fun h => no (h ▸ bw)
  have same := flat w bw
  simp only [triangleLevel,bo,ne,if_false,Nat.add_right_cancel_iff] at same
  have hb := residue P o (center b)
  have hw := residue P o (center w)
  simp [phase,black,P.cross _ _ bw] at hb hw
  omega

theorem all_black_above {g : Face G} {x y} (xg : x ∈ g.val) (yg : y ∈ g.val)
    (xy : x ≠ y) (wx : P.part x = true) (wy : P.part y = true)
    (hx : dist P o (corner g) < dist P o (center x))
    (hy : dist P o (corner g) < dist P o (center y)) {b} (bg : b ∈ g.val) (black : P.part b = false) :
    dist P o (corner g) < dist P o (center b) := by
  obtain ⟨a,oa,eq⟩ := attains P o (center b)
  have lo := dist_le P o (corner g) oa
  by_cases att : height P a (corner g) = dist P o (corner g)
  · have xl := dist_le P o (center x) oa
    have yl := dist_le P o (center y) oa
    have := Fold.all_black_high P a xg yg xy wx wy (by omega) (by omega) bg black
    omega
  have hm := height_mod P a (corner g)
  have dm := residue P o (corner g)
  have rad := height_le_step a (MeshStep.radiusRev (P := P) bg)
  simp [phase,black] at hm dm rad
  omega

private theorem incoming {g : Face G} (away : o ∉ g.val) {b : Fin n}
    (bg : b ∈ g.val) (black : P.part b = false)
    (high : ∀ w ∈ G.neighbors b, dist P o (center w) = dist P o (corner g)+4) :
    ∃ (p : Face G) (u z : Fin n), TriangleRoot.Fan P o p u ∧ z ∈ G.neighbors u ∧
      z ∉ p.val ∧ u ∉ g.val ∧ z ∈ g.val ∧ P.part z = true ∧
      b ∉ G.neighbors z ∧ dist P o (corner p)+6 = dist P o (corner g) := by
  obtain ⟨a,oa,att⟩ := attains P o (corner g)
  have ne : g ≠ a := fun e => away (e ▸ oa)
  obtain ⟨z,zg,low⟩ := Fold.lower_incident_center P a ne
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) bg
  have ax := touch_adj (List.mem_toFinset.mp g.property) tx
  have ay := touch_adj (List.mem_toFinset.mp g.property) ty
  have all := @all_black_above _ G P o g x y (Fold.touch_ends tx).2 (Fold.touch_ends ty).2 xy
    (by simp [P.cross _ _ ax,black]) (by simp [P.cross _ _ ay,black])
    (by rw [high _ ax]; omega) (by rw [high _ ay]; omega)
  have zl := dist_le P o (center z) oa
  have wz : P.part z = true := by
    cases c : P.part z with
    | false => have := all zg c; omega
    | true => rfl
  have hit : Fold.LowWedge P a g z := by
    refine ⟨zg,wz,low,?_⟩
    intro i t
    have bi : P.part i = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) t),wz]
    have := all (Fold.touch_ends t).2 bi
    have := dist_le P o (center i) oa
    omega
  obtain ⟨p,u,fan,ar⟩ := Fold.low_wedge_predecessor P a hit
  have tgt (f : Face G) (zf : z ∈ f.val) : dist P o (corner g) ≤ dist P o (corner f) := by
    obtain ⟨i,t,t'⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property) (List.mem_toFinset.mp f.property) zg zf
    have bi : P.part i = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) t),wz]
    have hi := all (Fold.touch_ends t).2 bi
    have rad := triangle_inequality P o (MeshStep.radius (P := P) (Fold.touch_ends t').2)
    have mg := residue P o (corner g)
    have mf := residue P o (corner f)
    simp [phase,bi] at rad mg mf
    omega
  have start := triangle_inequality P o (MeshStep.radius (P := P) fan.2.1)
  have cross := triangle_inequality P o (MeshStep.across (P := P) ar.across)
  have stop := triangle_inequality P o (MeshStep.radiusRev (P := P) zg)
  simp [phase,fan.1,wz] at start cross stop
  have pb := dist_le P o (corner p) oa
  have rise := ar.unitRise
  have ph : dist P o (corner p)+6 = dist P o (corner g) := by omega
  refine ⟨p,u,z,⟨fan.1,fan.2.1,?_⟩,ar.across,ar.leftOld,ar.leftNew,zg,wz,?_,ph⟩
  · intro f uf fp
    have lb := tgt f (other_corners_shared ar.across fan.2.1 ar.leftOld uf fp)
    have ub := dist_le P o (corner f) oa
    rw [fan.2.2 f uf fp] at ub
    omega
  · intro zb
    have := high z (G.symmetric _ _ zb)
    omega

theorem opposite_capacity {g : Face G} {z b d : Fin n}
    (zg : z ∈ g.val) (white : P.part z = true) (bg : b ∈ g.val) (dg : d ∈ g.val)
    (bb : P.part b = false) (bd : P.part d = false)
    (bz : b ∉ G.neighbors z) (dz : d ∉ G.neighbors z) :
    g.val.length ≠ 4 ∧ b = d := by
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) zg
  have xz := touch_adj (List.mem_toFinset.mp g.property) tx
  have yz := touch_adj (List.mem_toFinset.mp g.property) ty
  have bx : b ≠ x := fun e => bz (e ▸ xz)
  have by' : b ≠ y := fun e => bz (e ▸ yz)
  have dx : d ≠ x := fun e => dz (e ▸ xz)
  have dy : d ≠ y := fun e => dz (e ▸ yz)
  let blacks := g.val.filter (fun v => !P.part v)
  have mem {v} (vg : v ∈ g.val) (cv : P.part v = false) : v ∈ blacks := by simp [blacks,vg,cv]
  have xm := mem (Fold.touch_ends tx).2 (by simp [P.cross _ _ xz,white])
  have ym := mem (Fold.touch_ends ty).2 (by simp [P.cross _ _ yz,white])
  have size := (List.filter_append_perm P.part g.val).length_eq
  have wh := Fold.face_whites P g
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  simp only [List.length_append] at size
  change _ + blacks.length = _ at size
  have cap := packing_length [b,x,y] blacks (by simp [bx,by',xy]) (by simp [xm,ym,mem bg bb])
  simp only [List.length_cons,List.length_nil] at cap
  refine ⟨by omega,?_⟩
  by_contra diff
  have cap' := packing_length [b,d,x,y] blacks (by simp [diff,bx,by',dx,dy,xy])
    (by simp [xm,ym,mem bg bb,mem dg bd])
  simp only [List.length_cons,List.length_nil] at cap'
  omega

/-- With two actual square root corners, at each height there is at most
one black star whose three neighbors have the same corrected level. -/
theorem flat_star_unique (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {b d} (bb : P.part b = false) (bd : P.part d = false)
    (fb : ∀ w ∈ G.neighbors b, triangleLevel P o w = triangleLevel P o b)
    (fd : ∀ w ∈ G.neighbors d, triangleLevel P o w = triangleLevel P o d)
    (same : dist P o (center b) = dist P o (center d)) : b = d := by
  obtain ⟨g,bg,gh,ob,high⟩ := flat_star P o bb fb white
  obtain ⟨t,dt,th,od,high'⟩ := flat_star P o bd fd white
  have time : dist P o (corner g) = dist P o (corner t) := by omega
  have zero_iff (f : Face G) : dist P o (corner f) = 0 ↔ o ∈ f.val := by
    constructor
    · intro h
      obtain ⟨a,oa,att⟩ := attains P o (corner f)
      by_contra no
      obtain ⟨_,_,lt⟩ := Fold.lower_incident_center P a (show f ≠ a from fun e => no (e ▸ oa))
      omega
    · exact at_corner P o
  have bo : b ∉ G.neighbors o := fun h => ob (G.symmetric _ _ h)
  have do' : d ∉ G.neighbors o := fun h => od (G.symmetric _ _ h)
  by_cases og : o ∈ g.val
  · have ot := (zero_iff t).mp (time ▸ (zero_iff g).mpr og)
    have g6 := (opposite_capacity P og white bg bg bb bb bo bo).1
    have t6 := (opposite_capacity P ot white dt dt bd bd do' do').1
    have eq : t = g := by
      rcases Fold.triangle_faces oi oj og ij (fun e => g6 (e ▸ si)) (fun e => g6 (e ▸ sj)) ot with e|e|e
      · exact False.elim (t6 (e ▸ si))
      · exact False.elim (t6 (e ▸ sj))
      · exact e
    exact (opposite_capacity P og white bg (eq ▸ dt) bb bd bo do').2
  · have ot : o ∉ t.val := fun h => og ((zero_iff g).mp (time.trans ((zero_iff t).mpr h)))
    obtain ⟨p,u,z,fan,uz,zp,ug,zg,wz,bz,rise⟩ := incoming P o og bg bb high
    obtain ⟨p',u',z',fan',uz',zp',ut,zt,wz',dz,rise'⟩ := incoming P o ot dt bd high'
    obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj fan fan' (by omega)
    have zz := Fold.next_white_unique fan.2.1 uz uz' zp zp'
    subst z'
    obtain ⟨a,c,ac,ua,za,uc,zc⟩ := Fold.edge_faces uz
    have eq : t = g := by
      rcases Fold.triangle_faces zg za zc (fun e => ug (e ▸ ua)) (fun e => ug (e ▸ uc)) ac zt with e|e|e
      · exact e
      · exact False.elim (ut (e ▸ ua))
      · exact False.elim (ut (e ▸ uc))
    exact (opposite_capacity P zg wz bg (eq ▸ dt) bb bd bz dz).2

theorem descent_port (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (flat : ∀ x ∈ q.val, ∀ y ∈ q.val, triangleLevel P o x = triangleLevel P o y) :
    ∃ b ∈ q.val, P.part b = false ∧ ∃ v ∈ G.neighbors b,
      triangleLevel P o v ≠ triangleLevel P o b := by
  have qm := List.mem_toFinset.mp q.property
  have len := (G.facial _ qm).2
  have nw := Fold.face_whites P q
  obtain ⟨w,wm⟩ := List.exists_mem_of_length_pos (show 0 < (q.val.filter P.part).length by omega)
  obtain ⟨wq,ww⟩ := List.mem_filter.mp wm
  obtain ⟨l,t,lt,tl,tt⟩ := two_neighbors qm wq
  have lg := (Fold.touch_ends tl).2
  have tg := (Fold.touch_ends tt).2
  have bl : P.part l = false := by simp [P.cross _ _ (touch_adj qm tl),ww]
  have bt : P.part t = false := by simp [P.cross _ _ (touch_adj qm tt),ww]
  have ne {x} (c : P.part x = false) : x ≠ o := fun h => by simp [h,white] at c
  have bh := residue P o (center l)
  have dh := residue P o (center t)
  have eq := flat _ lg _ tg
  simp [triangleLevel,ne bl,ne bt] at eq
  simp [phase,bl,bt] at bh dh
  by_contra! no
  exact lt (flat_star_unique P o white oi oj ij si sj bl bt (no _ lg bl) (no _ tg bt) (by omega))

/-- An arity-zero face of a two-square triangle source has a real peak
anchor, irrespective of its color. The base is already selected and the
two spokes are distinct actual edges of the peak face. -/
theorem peak_anchor (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (flat : ∀ x ∈ q.val, ∀ y ∈ q.val, triangleLevel P o x = triangleLevel P o y) :
    let f := fun x => (triangleLevel P o x : ℚ)
    ∃ b ∈ q.val, ∃ a d base : Edge G, atVertex b a ∧ atVertex b d ∧ atVertex b base ∧
      a ∉ support P f ∧ d ∉ support P f ∧ base ∈ support P f ∧ a ≠ d ∧
      src G a ∈ q.val ∧ dst G a ∈ q.val ∧ src G d ∈ q.val ∧ dst G d ∈ q.val ∧
      (support P (anchorPotential P f b)).card = (support P f).card + 2 := by
  classical
  let f := fun x => (triangleLevel P o x : ℚ)
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨b,bq,_,v,bv,bad⟩ := descent_port P o white oi oj ij si sj flat
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors qm bq
  have bx := touch_adj qm tx
  have by' := touch_adj qm ty
  have xq := (Fold.touch_ends tx).2
  have yq := (Fold.touch_ends ty).2
  let E {z} (bz : z ∈ G.neighbors b) := undirected (dartOf G bz)
  have pair {z} (bz : z ∈ G.neighbors b) : (E bz).val.val = edge b z := edge_pair _
  have inc {z} (bz : z ∈ G.neighbors b) : atVertex b (E bz) := by
    unfold atVertex src dst; rw [pair]; unfold edge; split <;> simp
  have ends {z} (bz : z ∈ G.neighbors b) (zq : z ∈ q.val) :
      src G (E bz) ∈ q.val ∧ dst G (E bz) ∈ q.val := by
    unfold src dst; rw [pair]; unfold edge; split <;> simp [bq,zq]
  have sel {z} (bz : z ∈ G.neighbors b) : E bz ∈ support P f ↔ triangleLevel P o b ≠ triangleLevel P o z := by
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,f,unit_load P o white]
    unfold src dst; rw [pair]; unfold edge; split <;> dsimp <;> split_ifs <;> simp_all <;> tauto
  have missX := mt (sel bx).mp (not_not_intro (flat _ bq _ xq))
  have missY := mt (sel by').mp (not_not_intro (flat _ bq _ yq))
  have base := (sel bv).mpr bad.symm
  have diff : E bx ≠ E by' := by
    intro h
    have he := congrArg (fun e : Edge G => e.val.val) h
    change (E bx).val.val = (E by').val.val at he
    rw [pair,pair] at he
    unfold edge at he
    split at he <;> split at he <;> simp_all
  have all {z} (bz : z ∈ G.neighbors b) : z = x ∨ z = y ∨ z = v := by
    by_contra no
    push_neg at no
    obtain ⟨nx,ny,nv⟩ := no
    have vx : v ≠ x := fun h => bad (h ▸ flat x xq b bq)
    have vy : v ≠ y := fun h => bad (h ▸ flat y yq b bq)
    have cap := packing_length [z,v,x,y] (G.neighbors b) (by simp [nx,ny,nv,vx,vy,xy])
      (by simp [bz,bv,bx,by'])
    simp [G.cubic] at cap
  have star {e : Edge G} (h : atVertex b e) : e = E bx ∨ e = E by' ∨ e = E bv := by
    have adj := adjacent G e.val
    change dst G e ∈ G.neighbors (src G e) at adj
    have eq' {z} (hz : z ∈ G.neighbors b) (eq : e.val.val = edge b z) : e = E hz :=
      Subtype.ext (Subtype.ext (eq.trans (pair hz).symm))
    have join {z} (bz : z ∈ G.neighbors b) (eq : e.val.val = edge b z) :
        e = E bx ∨ e = E by' ∨ e = E bv := by
      rcases all bz with rfl|rfl|rfl
      · exact Or.inl (eq' _ eq)
      · exact Or.inr (Or.inl (eq' _ eq))
      · exact Or.inr (Or.inr (eq' _ eq))
    have ord : src G e < dst G e := e.property
    rcases h with h|h
    · exact join (h ▸ adj) (by change (src G e,dst G e) = _; rw [← h,edge,if_pos ord.le])
    · exact join (h ▸ G.symmetric _ _ adj) (by change (src G e,dst G e) = _; rw [← h,edge,if_neg (not_le_of_gt ord)])
  have changeSet : support P (anchorPotential P f b) = insert (E bx) (insert (E by') (support P f)) := by
    ext e
    have pos : 0 ≤ load P f e := by rw [show load P f e = _ from unit_load P o white e]; split <;> decide
    by_cases h : atVertex b e
    · have new : e ∈ support P (anchorPotential P f b) := by
        simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
        rw [anchor_load,if_pos h]; linarith
      simp only [new,true_iff,Finset.mem_insert]
      exact (star h).imp id (Or.imp id (fun (eq : e = E bv) => eq ▸ base))
    · have hx : e ≠ E bx := fun eq => h (eq ▸ inc bx)
      have hy : e ≠ E by' := fun eq => h (eq ▸ inc by')
      simp [support,anchor_load,h,hx,hy]
  exact ⟨b,bq,E bx,E by',E bv,inc _,inc _,inc _,missX,missY,base,diff,
    (ends bx xq).1,(ends bx xq).2,(ends by' yq).1,(ends by' yq).2,by
      rw [changeSet,Finset.card_insert_of_not_mem (by simp [diff,missX]),Finset.card_insert_of_not_mem missY]⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.flat_star_unique
#print axioms HeZhang.FacialMap.Sphere.Branch411.peak_anchor
