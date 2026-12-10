import HeZhangSphere.Branch330FractionalBondsUpper

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem ordinary_data {s : Face G → Bool} {k : ℕ} {v : Fin n}
    (ear : v ∈ Branch411.ordinaryEars P r s k) :
    P.part v = true ∧ level P r v = k ∧ Strict s (!s r) v ∧
      ∀ g : Face G, v ∈ g.val → height P r (corner g) = 6*(k+1) := by
  classical
  obtain ⟨base,ex⟩ := Finset.mem_filter.mp ear
  obtain ⟨pure,le,wh⟩ := (Finset.mem_filter.mp base).2
  have heights (g : Face G) (vg : v ∈ g.val) :
      height P r (center v) = 6*k+4 ∧ height P r (corner g) = 6*(k+1) := by
    have rad := height_of_radius P r vg
    have rem := height_mod P r (corner g)
    have gt := ex g vg
    simp [phase,wh] at rad rem
    unfold level at le
    omega
  obtain ⟨L⟩ := link_exists (G := G) v
  have d := (heights (L.face 0) (L.incident 0)).1
  exact ⟨wh,by unfold level; omega,pure,fun g vg => (heights g vg).2⟩

private theorem ordinary_low_fan {s : Face G → Bool} {k : ℕ} {v u : Fin n}
    (ear : v ∈ Branch411.ordinaryEars P r s k) (adj : v ∈ G.neighbors u)
    (lu : level P r u = k) :
    ∃ q : Face G, Fan P r q u ∧ height P r (corner q) = 6*k ∧ v ∉ q.val := by
  obtain ⟨white,_,_,whigh⟩ := ordinary_data P r ear
  have black : P.part u = false := by
    have h := P.cross _ _ adj
    cases c : P.part u <;> simp_all
  obtain ⟨q,uq,lt⟩ := black_has_low_corner P r black
  have qh : height P r (corner q) = 6*k := by
    have rem := height_mod P r (corner q)
    simp [phase] at rem
    unfold level at lu
    omega
  have no : v ∉ q.val := fun h => by have := whigh q h; omega
  exact ⟨q,⟨black,uq,fun g ug gq => by
    rw [qh]
    simpa [Nat.mul_add] using whigh g (other_corners_shared adj uq no ug gq)⟩,qh,no⟩

private theorem only_live_fan (sq : r.val.length = 4) {j k : ℕ}
    (stop : EndedRay P r j) (above : j ≤ k)
    {q t : Face G} {u v : Fin n} (a : Fan P r q u) (d : Fan P r t v)
    (qh : height P r (corner q) = 6*k) (th : height P r (corner t) = 6*k)
    {w : Fin n} (wu : w ∈ G.neighbors u) (wv : w ∈ G.neighbors v) (wq : w ∉ q.val) (wt : w ∉ t.val)
    (high : ∀ g : Face G, w ∈ g.val → 6*k < height P r (corner g)) : u = v := by
  classical
  obtain ⟨b,br,bb,dead,last⟩ := stop
  obtain ⟨x,i,xarm,ih⟩ := every_fan_on_arm P r a
  obtain ⟨y,l,yarm,lh⟩ := every_fan_on_arm P r d
  have ik : i = k := by omega
  have lk : l = k := by omega
  subst i
  subst l
  have other {base : Fin n} {g : Face G} {z : Fin n} (arm : Arm P r base k g z)
      (wz : w ∈ G.neighbors z) (wg : w ∉ g.val) : b ≠ base := by
    rintro rfl
    rcases eq_or_lt_of_le above with eq|lt
    · subst j
      obtain ⟨t,wT,ht⟩ := last g z arm w wz wg
      exact (not_lt_of_ge ht) (high t wT)
    · exact dead k lt g z arm
  have bx := other xarm wu wq
  have by' := other yarm wv wt
  have xy : x = y := by
    by_contra! ne
    let bases := r.val.filter (fun v => !P.part v)
    have size := (List.filter_append_perm P.part r.val).length_eq
    have wh := face_whites P r
    simp only [List.length_append] at size
    have len : bases.length = 2 := by unfold bases; omega
    have mem {v : Fin n} (vr : v ∈ r.val) (col : P.part v = false) : v ∈ bases := by simp [bases,vr,col]
    have xroot := xarm.base_fan P r
    have yroot := yarm.base_fan P r
    have cap := packing_length [b,x,y] bases (by simp [bx,by',ne])
      (by simp [mem br bb,mem xroot.2.1 xroot.1,mem yroot.2.1 yroot.1])
    simp [len] at cap
  exact (xarm.deterministic P r (xy.symm ▸ yarm)).2

private theorem neighbor_inward_start {a d : Face G} {b w v : Fin n}
    (mv : Inward P r a d b w) (adj : v ∈ G.neighbors b) (vw : v ≠ w) : v ∈ a.val := by
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,ai⟩ := L.corners a mv.start.onFace
  obtain ⟨j,wj⟩ := L.neighbors w mv.across
  obtain ⟨k,vk⟩ := L.neighbors v adj
  have nw := ((mv.tips P r a).1.mpr rfl).2
  have ij : i = j := by
    by_contra! ne
    exact nw (ai ▸ wj ▸ (touch_ends ((L.touches i j).mpr ne)).2)
  have ik : i ≠ k := fun h => vw ((vk.symm.trans (congrArg L.nbr h.symm)).trans (ij ▸ wj))
  exact ai ▸ vk ▸ (touch_ends ((L.touches i k).mpr ik)).2

private theorem two_inward_degree {R : Fin n → Bool} {v b : Fin n}
    (adj : b ∈ G.neighbors v) (outside : R b = false)
    (all : ∀ u ∈ G.neighbors v, u ≠ b → R u = true) :
    Disk.inwardDegree G R v = 2 := by
  classical
  have eq : ((G.neighbors v).toFinset.filter (fun u => R u)) = (G.neighbors v).toFinset.erase b := by
    ext u
    simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_erase]
    constructor
    · intro h
      exact ⟨fun e => by simp [e,outside] at h,h.1⟩
    · intro h
      exact ⟨h.2,all _ h.2 h.1⟩
  unfold Disk.inwardDegree
  rw [eq,Finset.card_erase_of_mem (List.mem_toFinset.mpr adj),
    List.toFinset_card_of_nodup (G.simple v).1,G.cubic]

/-- The ordinary ear and the changed white centre each attach to the high
part by two edges. Their respective third neighbours are outside the
entire pure shore. -/
theorem inward_gates_of_plateau {f : Fin n → ℚ} (bands : InwardBands P r f)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = f v) {s : Face G → Bool} {k j : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (sq : r.val.length = 4) (stop : EndedRay P r j) (above : j ≤ k)
    {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w) (lb : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    {v : Fin n} (ear : v ∈ Branch411.ordinaryEars P r s k) (vk : p v = k)
    (wp : Strict s (!s r) w)
    (plateau : ∀ u, p u = k → (Strict s (!s r) u ↔ u = v ∨ u = w)) :
    let R := highPart p s (!s r) k
    ∃ v e : Fin n, ∃ q : Face G, P.part v = true ∧ v ≠ w ∧
      Fan P r q e ∧ v ∈ G.neighbors e ∧ v ∉ q.val ∧
      ¬Strict s (!s r) e ∧ ¬Strict s (!s r) b ∧ R v = false ∧ R w = false ∧
      Disk.inwardDegree G R v = 2 ∧ Disk.inwardDegree G R w = 2 ∧
      pureShore s (!s r) = Disk.adjoin (Disk.adjoin R v) w := by
  classical
  dsimp only
  let R := highPart p s (!s r) k
  obtain ⟨vw,lv,vp,_⟩ := ordinary_data P r ear
  obtain ⟨q,e,fan,qh,ev,vq⟩ := Branch411.ordinary_ear_fan P r ear
  have lw : level P r w = k+1 := mv.flat.symm.trans lb
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have vne : v ≠ w := fun i => by rw [i,lw] at lv; omega
  have val {z : Fin n} (h : level P r z = k+1) :
      (p z : ℚ) = (k : ℚ)+1 - (if z = b then 1 else 0) - (if z = w then 1 else 0) := by
    simp [(cast z).trans (values z h),initial,h]
  have bk : p b = k := by
    have h := val (z := b) lb
    simp [bw] at h
    exact_mod_cast h
  have wk : p w = k := by
    have h := val (z := w) lw
    simp [bw.symm] at h
    exact_mod_cast h
  have nb : ¬Strict s (!s r) b := by
    intro hp
    have eq := (plateau b bk).mp hp
    rcases eq with e|e
    · have black := mv.start.black
      simp [e,vw] at black
    · exact bw e
  have ne : ¬Strict s (!s r) e := by
    intro ep
    have root := inward_low_corner P r bands cut qh.le
    have z := root.symm.trans (ep q fan.2.1)
    cases c : s r <;> simp [c] at z
  have le : level P r e = k := by
    have h := height_of_radius P r fan.2.1
    simp [phase,fan.1,qh] at h
    have st := level_step r ev fan.1
    rw [lv] at st
    unfold level at *
    omega
  have noAdj : v ∉ G.neighbors b := by
    intro bv
    have va := neighbor_inward_start P r mv bv vne
    apply nb
    intro g bg
    by_cases gw : w ∈ g.val
    · exact wp g gw
    have ag := ((mv.tips P r g).1.mp ⟨bg,gw⟩)
    exact ag.symm ▸ vp a va
  have bd : BoundaryAt s p k := fun e he =>
    ⟨by exact_mod_cast ((cast _).trans (cut e he).1), by exact_mod_cast ((cast _).trans (cut e he).2)⟩
  have reach {x y : Fin n} (adj : x ∈ G.neighbors y) (xPure : Strict s (!s r) x) (h : k < p y) :
      R y = true := by
    obtain ⟨g,_,_,yg,xg,_,_⟩ := edge_faces adj
    exact decide_eq_true ⟨h,(xPure g xg) ▸ strict_off_level bd h.ne' yg⟩
  have allW (u : Fin n) (adj : u ∈ G.neighbors w) (ub : u ≠ b) : R u = true := by
    have uw : u ≠ w := fun h => (G.simple w).2 (h ▸ adj)
    have lu := (mv.whiteLegs u adj ub).trans lw
    have hu := val (z := u) lu
    simp only [if_neg ub,if_neg uw,sub_zero] at hu
    have q : p u = k+1 := by exact_mod_cast hu
    exact reach (G.symmetric _ _ adj) wp (by omega)
  have allV (u : Fin n) (adj : u ∈ G.neighbors v) (ue : u ≠ e) : R u = true := by
    have ub : u ≠ b := fun h => noAdj (G.symmetric _ _ (h ▸ adj))
    have uw : u ≠ w := fun h => by
      have co := P.cross _ _ adj
      simp [h,mv.white,vw] at co
    have black : P.part u = false := by simp [P.cross _ _ adj,vw]
    have step := level_step r (G.symmetric _ _ adj) black
    have lu : level P r u = k+1 := by
      rcases step with eq|eq
      · obtain ⟨t,uf,th,vt⟩ := ordinary_low_fan P r ear (G.symmetric _ _ adj) (eq.trans lv)
        have hi (g : Face G) (vg : v ∈ g.val) : 6*k < height P r (corner g) :=
          (Finset.mem_filter.mp ear).2 g vg
        exact False.elim (ue (only_live_fan P r sq stop above uf fan th qh
          (G.symmetric _ _ adj) ev vt vq hi))
      · omega
    have hu := val (z := u) lu
    simp only [if_neg ub,if_neg uw,sub_zero] at hu
    have q : p u = k+1 := by exact_mod_cast hu
    exact reach (G.symmetric _ _ adj) vp (by omega)
  have noHigh {z : Fin n} (h : ¬Strict s (!s r) z) : R z = false := by simp [R,highPart,h]
  have vr : R v = false := by simp [R,highPart,vk]
  have wr : R w = false := by simp [R,highPart,wk]
  have nV := two_inward_degree (R := R) (G.symmetric _ _ ev) (noHigh ne) allV
  have nW := two_inward_degree (R := R) (G.symmetric _ _ mv.across) (noHigh nb) allW
  refine ⟨v,e,q,vw,vne,fan,ev,vq,ne,nb,vr,wr,nV,nW,?_⟩
  funext z
  have pureR : R z = true ↔ k < p z ∧ Strict s (!s r) z := by simp [R,highPart]
  have same : (pureShore s (!s r) z = true) ↔ Disk.adjoin (Disk.adjoin R v) w z = true := by
    simp only [pureShore,decide_eq_true_eq,Disk.adjoin,Bool.or_eq_true]
    rw [pureR]
    constructor
    · intro hp
      have ge := pure_level_lower P r bands cast cut hp
      by_cases eq : p z = k
      · rcases (plateau z eq).mp hp with zV|zW
        · exact .inl (.inr zV)
        · exact .inr zW
      · exact .inl (.inl ⟨by omega,hp⟩)
    · rintro ((⟨_,pure⟩|rfl)|rfl)
      · exact pure
      · exact vp
      · exact wp
  exact Bool.eq_iff_iff.mpr same

/-- The ordinary ear and the changed white centre each attach to the high
part by two edges. Their respective third neighbours are outside the
entire pure shore. -/
theorem six_inward_gates {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = f v) {s : Face G → Bool} {k j : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (six : boundaryLength (G := G) (highPart p s (!s r) k) = 6)
    (sq : r.val.length = 4) (stop : EndedRay P r j) (above : j ≤ k)
    {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w) (lb : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0)) :
    let R := highPart p s (!s r) k
    ∃ v e : Fin n, ∃ q : Face G, P.part v = true ∧ v ≠ w ∧
      Fan P r q e ∧ v ∈ G.neighbors e ∧ v ∉ q.val ∧
      ¬Strict s (!s r) e ∧ ¬Strict s (!s r) b ∧ R v = false ∧ R w = false ∧
      Disk.inwardDegree G R v = 2 ∧ Disk.inwardDegree G R w = 2 ∧
      pureShore s (!s r) = Disk.adjoin (Disk.adjoin R v) w := by
  have ears := stop.ordinary_ear_count_at_or_above P r sq s above
  obtain ⟨v,ear,vk,wp,plateau⟩ := six_inward_plateau P r bands bin cast cut zero six ears mv lb values
  exact inward_gates_of_plateau P r bands cast cut sq stop above mv lb values ear vk wp plateau

/-- An ordinary ear and an inward ear of different colours cannot be the
two ears of a balanced six-edge upper band. -/
theorem no_six_inward_of_separation {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = f v) {s : Face G → Bool} {k j : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (six : boundaryLength (G := G) (highPart p s (!s r) k) = 6)
    (sq : r.val.length = 4) (positive : 0 < k) (stop : EndedRay P r j) (above : j ≤ k)
    {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w) (lb : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (color : c a ≠ c r) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun v => !S v)) : False := by
  classical
  let R := highPart p s (!s r) k
  obtain ⟨v,e,q,vw,vne,fan,ev,vq,ne,nb,vr,wr,nV,nW,pureEq⟩ :=
    six_inward_gates P r bands bin cast cut zero six sq stop above mv lb values
  let S := Disk.adjoin R v
  let T := Disk.adjoin S w
  have wOff : S w = false := by simp [S,R,Disk.adjoin,wr,vne.symm]
  have nd : v ∉ G.neighbors w := fun h => by
    have z := P.cross _ _ h
    simp [vw,mv.white] at z
  have one := Disk.adjoin_perimeter (G := G) R v vr
  have two := Disk.adjoin_perimeter (G := G) S w wOff
  change boundaryLength (G := G) S + _ = _ at one
  change boundaryLength (G := G) T + _ = _ at two
  have same : Disk.inwardDegree G S w = Disk.inwardDegree G R w := Disk.adjoin_degree_same nd
  have four : boundaryLength (G := G) T = 4 := by
    rw [same,nW] at two
    rw [nV,show boundaryLength (G := G) R = 6 from six] at one
    omega
  have room : 2 ≤ (vertices R).card := by
    rw [←nV]
    exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩)
  have countS : (vertices S).card = (vertices R).card + 1 := Disk.adjoin_vertices vr
  have countT : (vertices T).card = (vertices S).card + 1 := Disk.adjoin_vertices wOff
  have whites := face_whites P r
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
  obtain ⟨xr,xw⟩ := List.mem_filter.mp hx
  have rad := height_of_radius P r xr
  simp only [phase,xw,ite_true,root_height] at rad
  have x0 : level P r x = 0 := by unfold level; omega
  have small : f x < k := by
    have kp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    rcases bands.range P r x with z|z <;> simp [initial,x0] at z <;> linarith
  have sealed := bands.low_shore P r cut x small
  have outT : 4 < (vertices (fun v => !T v)).card := by
    rw [←show pureShore s (!s r) = T from pureEq]
    exact Branch411.root_anchor_outside P r sq xr xw sealed
  obtain ⟨cap,capLen,inside|outside⟩ :=
    Disk.square_cap_of_four_of_separation four (by omega) (by omega) separate noThree
  · have inCap {z : Fin n} (zt : T z = true) : z ∈ cap.val := by
      apply List.mem_toFinset.mp
      rw [←inside]
      simp [vertices,zt]
    have outCap {z : Fin n} (zt : ¬Strict s (!s r) z) : z ∉ cap.val := by
      intro hit
      have hz := List.mem_toFinset.mpr hit
      rw [←inside,←show pureShore s (!s r) = T from pureEq] at hz
      exact zt (of_decide_eq_true (Finset.mem_filter.mp hz).2)
    have cv := Disk.opposite_corner_color c proper ev fan.2.1 vq
      (inCap (by simp [T,S,Disk.adjoin])) (outCap ne)
    have cw := Disk.opposite_corner_color c proper mv.across mv.start.onFace
      ((mv.tips P r a).1.mpr rfl).2 (inCap (by simp [T,Disk.adjoin])) (outCap nb)
    exact color (cw.trans (cv.symm.trans (fan_root_color P r c proper fan)))
  · rw [outside, List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp cap.property)).1, capLen] at outT
    omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.six_inward_gates
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_six_inward_of_separation

#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_gates_of_plateau

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two distinct source fans at a given layer leave no ordinary ear
when the external white of each fan meets a low corner. -/
theorem two_fans_with_low_exit_no_ordinary_ears (sq : r.val.length = 4) {k : ℕ}
    {a d : Face G} {b c x y : Fin n}
    (fanA : Fan P r a b) (fanD : Fan P r d c) (bc : b ≠ c)
    (ha : height P r (corner a) = 6*k) (hd : height P r (corner d) = 6*k)
    (bx : x ∈ G.neighbors b) (xa : x ∉ a.val)
    (cy : y ∈ G.neighbors c) (yd : y ∉ d.val)
    (xLow : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) ≤ 6*k)
    (yLow : ∃ g : Face G, y ∈ g.val ∧ height P r (corner g) ≤ 6*k)
    (s : Face G → Bool) :
    Branch411.ordinaryEars P r s k = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_not_mem
  intro v ev
  obtain ⟨t,w,fanT,ht,wv,vt⟩ := Branch411.ordinary_ear_fan P r ev
  obtain ⟨a₀,j,fromA,hj⟩ := every_fan_on_arm P r fanA
  obtain ⟨d₀,i,fromD,hi⟩ := every_fan_on_arm P r fanD
  obtain ⟨t₀,m,fromT,hm⟩ := every_fan_on_arm P r fanT
  have jeq : j = k := by omega
  have ieq : i = k := by omega
  have meq : m = k := by omega
  subst j i m
  have ad : a₀ ≠ d₀ := fun eq => bc (fromA.deterministic P r (eq.symm ▸ fromD)).2
  have ta : t₀ ≠ a₀ := by
    intro eq
    obtain ⟨rfl,rfl⟩ := fromT.deterministic P r (eq.symm ▸ fromA)
    have same := next_white_unique fanT.2.1 wv bx vt xa
    obtain ⟨g,xg,gh⟩ := xLow
    exact (not_lt_of_ge gh) ((Finset.mem_filter.mp ev).2 g (same.symm ▸ xg))
  have td : t₀ ≠ d₀ := by
    intro eq
    obtain ⟨rfl,rfl⟩ := fromT.deterministic P r (eq.symm ▸ fromD)
    have same := next_white_unique fanT.2.1 wv cy vt yd
    obtain ⟨g,yg,gh⟩ := yLow
    exact (not_lt_of_ge gh) ((Finset.mem_filter.mp ev).2 g (same.symm ▸ yg))
  let black := r.val.filter (fun v => !P.part v)
  have bw := face_whites P r
  have all := (List.filter_append_perm P.part r.val).length_eq
  simp only [List.length_append] at all
  have two : black.length = 2 := by unfold black; omega
  have packing := packing_length [t₀,a₀,d₀] black (by simp [ta,td,ad]) (by
    have a := fromA.base_fan P r
    have d := fromD.base_fan P r
    have t := fromT.base_fan P r
    simp [black,a.1,a.2.1,d.1,d.2.1,t.1,t.2.1])
  simp [two] at packing

/-- A neighbor of an ordinary ear other than its fan vertex belongs to
the next original band once the other source ray has stopped. -/
theorem ordinary_ear_other_neighbor_next_band (sq : r.val.length = 4)
    {s : Face G → Bool} {k : ℕ} (stop : EndedRay P r k)
    {v : Fin n} (ear : v ∈ Branch411.ordinaryEars P r s k) :
    ∃ (a : Face G) (b : Fin n), Fan P r a b ∧ v ∈ G.neighbors b ∧
      level P r b = k ∧
      ∀ y ∈ G.neighbors v, y ≠ b → level P r y = k+1 := by
  obtain ⟨a,b,fan,ha,bv,va⟩ := Branch411.ordinary_ear_fan P r ear
  obtain ⟨white,lv,_,high⟩ := ordinary_data P r ear
  have lb : level P r b = k := by
    have rad := height_of_radius P r fan.2.1
    have step := level_step r bv fan.1
    simp [phase,fan.1,ha] at rad
    rw [lv] at step
    unfold level at *
    omega
  refine ⟨a,b,fan,bv,lb,?_⟩
  intro y vy yb
  have black : P.part y = false := by simp [P.cross _ _ vy,white]
  have yv := G.symmetric _ _ vy
  rcases level_step r yv black with eq|eq
  · obtain ⟨t,fy,ht,vt⟩ := ordinary_low_fan P r ear yv (eq.trans lv)
    exact False.elim (yb (only_live_fan P r sq stop le_rfl fy fan ht ha yv bv vt va
      (fun g vg => by rw [high g vg]; omega)))
  · omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_fans_with_low_exit_no_ordinary_ears
#print axioms HeZhang.FacialMap.Sphere.Branch330.ordinary_ear_other_neighbor_next_band
