import HeZhangSphere.Branch330FractionalJunction
import HeZhangSphere.Branch411DoubleCutRollback

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- On a missed junction, the matching cannot use the outward edge
of the black fractional anchor. The opposite low face of that edge
is on the root side. The mate lies on the anchor's low face. -/
theorem fractional_black_anchor_mate_on_low_face {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t)
    {F : Fin n → ℚ} (data : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (matched : ∀ b v, Strict s b v → Strict s b (M.mate v)) :
    M.mate x ∈ a.val := by
  obtain ⟨p,cast,low,u,xu,pureX,small,raised,white,faces⟩ :=
    fractional_junction_shore P r data full occ junction bound
  have ha : height P r (corner a) = 6*k := by
    have step := height_of_radius P r geometry.fan.2.1
    have hl := fan_black_high P r geometry.fan x geometry.fan.2.1 geometry.fan.1
    have hm := height_mod P r (corner a)
    simp [phase,geometry.fan.1] at step hm
    unfold level at junction
    omega
  have aq : a = u := by
    by_contra ne
    have h := (small a ha.le ne).symm.trans (far a geometry.fan.2.1)
    cases root : s r <;> simp [root] at h
  have tu : t ≠ u := fun eq => geometry.notShared (eq.symm ▸ xu)
  have rootT := small t (geometry.low.trans ha).le tu
  by_contra notOn
  have adj := M.adjacent x
  have mz := next_white_unique geometry.fan.2.1 geometry.across adj geometry.outside notOn
  have pure := matched (!s r) x far
  have h := rootT.symm.trans (pure t (mz ▸ geometry.opposite))
  cases root : s r <;> simp [root] at h

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_black_anchor_mate_on_low_face

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 520000 in
/-- Restoring the low face of a black anchor removes precisely one
strict black vertex on that face and at least one strict white.
A strictly negative rollback therefore needs a hexagonal low face
with both of its nonterminal whites pure. -/
theorem fractional_black_anchor_rollback_profile {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0) :
    let S := Branch411.restoreRoot r s a
    charge P S (!S r) = 0 ∨ (a.val.length = 6 ∧ charge P S (!S r) = -1 ∧
      (∀ y ∈ G.neighbors x, y ∈ a.val → Strict s (!s r) y) ∧
      (∀ y, (Strict s (!s r) y ∧ y ∈ a.val) ↔ y = x ∨ y ∈ G.neighbors x ∧ y ∈ a.val)) := by
  classical
  dsimp only
  let S := Branch411.restoreRoot r s a
  let b := !s r
  have rootFar : s r ≠ b := by cases col : s r <;> simp [b,col]
  have aFar : s a = b := far a geometry.fan.2.1
  have pos : 0 < k := junction ▸ data.positive_height P r
  have ha : height P r (corner a) = 6*k := by
    have step := height_of_radius P r geometry.fan.2.1
    have hl := fan_black_high P r geometry.fan x geometry.fan.2.1 geometry.fan.1
    have hm := height_mod P r (corner a)
    simp [phase,geometry.fan.1] at step hm
    unfold level at junction
    omega
  obtain ⟨p,cast,low,u,xu,pureX,small,raised,white,faces⟩ :=
    fractional_junction_shore P r data full occ junction bound
  have mateOn := fractional_black_anchor_mate_on_low_face P r geometry data full occ junction bound far M matched
  obtain ⟨v,g,j,f,h,rep,vr,_,rise,xv,xg,_,_,_,_,fixed,splice⟩ := data
  have hv : height P r (corner v) = 6*k := by
    have vm := height_mod P r (corner v)
    have a := height_of_radius P r xv
    have c := height_of_radius P r xg
    simp [phase,geometry.fan.1] at vm a c
    unfold level at junction
    omega
  have va : v = a := by
    by_contra ne
    have vp := geometry.fan.2.2 v xv ne
    omega
  subst v
  have flowRoot (v : Fin n) (hf : f v < (k : ℚ)) : Strict s (s r) v := by
    have old : level P r v < k := by
      by_contra! high
      rw [(rep.invariants P r).2.1 v (by omega : height P r (corner a)/6 ≤ level P r v),
        Branch411.initial] at hf
      exact not_lt_of_ge (by exact_mod_cast high : (k : ℚ) ≤ level P r v) hf
    have vx : v ≠ x := fun eq => by rw [eq,junction] at old; omega
    have fixed' := fixed v (show level P r v < height P r (corner g)/6 by omega)
    have eq : F v = f v := by simp [splice,anchorPotential,vx,fixed']
    have psmall : p v < k := by rw [←eq,←cast] at hf; exact_mod_cast hf
    exact low v vx psmall
  obtain ⟨_,w,wa,ww,wl,wOther,_,_⟩ := root_below_ray_tip P r rep pos ha flowRoot
  have oldW : ¬Strict s b w := by
    intro pure
    obtain ⟨L⟩ := link_exists (G := G) w
    obtain ⟨i,ei⟩ := L.corners a wa
    let j : Fin 3 := i+1
    have ja : L.face j ≠ a := fun e => by
      have ji := L.faces (e.trans ei.symm)
      omega
    exact rootFar ((wOther _ (L.incident j) ja).symm.trans (pure _ (L.incident j)))
  have noBlackNeighbor {v : Fin n} (wv : v ∈ G.neighbors w) : ¬Strict s b v := by
    intro pure
    obtain ⟨q,q',ne,wq,vq,wq',vq'⟩ := edge_faces wv
    by_cases qa : q = a
    · exact rootFar ((wOther _ wq' (fun e => ne (qa.trans e.symm))).symm.trans (pure _ vq'))
    · exact rootFar ((wOther _ wq qa).symm.trans (pure _ vq))
  let W := (a.val.filter P.part).toFinset.filter (fun v => Strict s b v)
  have memW {v : Fin n} : v ∈ W ↔ v ∈ a.val ∧ P.part v = true ∧ Strict s b v := by
    simp [W,and_assoc]
  have need : 1 ≤ W.card := by
    have col : P.part (M.mate x) = true := by simp [P.cross _ _ (M.adjacent x),geometry.fan.1]
    exact Finset.card_pos.mpr ⟨M.mate x, memW.mpr ⟨mateOn,col,matched b x far⟩⟩
  have cap : W.card+1 ≤ a.val.length/2 := by
    have wwF : w ∈ (a.val.filter P.part).toFinset := by simp [wa,ww]
    have outside : w ∉ W := fun m => oldW (memW.mp m).2.2
    have sub : insert w W ⊆ (a.val.filter P.part).toFinset :=
      Finset.insert_subset_iff.mpr ⟨wwF,Finset.filter_subset _ _⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem outside,
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp a.property)).1.filter _)] at h
    have len := face_whites P a
    omega
  obtain ⟨i,j,ij,wi,wj⟩ := two_neighbors (List.mem_toFinset.mp a.property) wa
  have ia := (touch_ends wi).2
  have ja := (touch_ends wj).2
  have adjI := touch_adj (List.mem_toFinset.mp a.property) wi
  have adjJ := touch_adj (List.mem_toFinset.mp a.property) wj
  have bi : P.part i = false := by simp [P.cross _ _ adjI,ww]
  have bj : P.part j = false := by simp [P.cross _ _ adjJ,ww]
  have xi : x ≠ i := fun eq => noBlackNeighbor adjI (eq ▸ far)
  have xj : x ≠ j := fun eq => noBlackNeighbor adjJ (eq ▸ far)
  have onlyBlack {v : Fin n} (va : v ∈ a.val) (co : P.part v = false) (vp : Strict s b v) : v = x := by
    by_contra ne
    have vi : v ≠ i := fun eq => noBlackNeighbor adjI (eq ▸ vp)
    have vj : v ≠ j := fun eq => noBlackNeighbor adjJ (eq ▸ vp)
    let blacks := a.val.filter (fun z => !P.part z)
    have nd : [v,x,i,j].Nodup := by simp [ne,vi,vj,xi,xj,ij]
    have lb := packing_length _ blacks nd (by simp [blacks,va,co,geometry.fan.2.1,geometry.fan.1,ia,ja,bi,bj])
    have total := (List.filter_append_perm P.part a.val).length_eq
    have whites := face_whites P a
    have arity := (G.facial _ (List.mem_toFinset.mp a.property)).2
    simp only [List.length_append] at total
    change (a.val.filter P.part).length + blacks.length = a.val.length at total
    simp only [List.length_cons,List.length_nil] at lb
    omega
  have strict (v : Fin n) : Strict S b v ↔ Strict s b v ∧ v ∉ a.val := by
    constructor
    · intro pure
      have out : v ∉ a.val := fun va => rootFar (by simpa [S,Branch411.restoreRoot] using pure a va)
      refine ⟨fun q vq => ?_,out⟩
      have qa : q ≠ a := fun eq => out (eq ▸ vq)
      simpa [S,Branch411.restoreRoot,qa] using pure q vq
    · rintro ⟨pure,out⟩ q vq
      have qa : q ≠ a := fun eq => out (eq ▸ vq)
      simpa [S,Branch411.restoreRoot,qa] using pure q vq
  have point (v : Fin n) :
      (if Strict s b v then if P.part v then (1 : ℤ) else -1 else 0) =
      (if Strict S b v then if P.part v then (1 : ℤ) else -1 else 0) +
      (if v ∈ W then 1 else 0) - (if v = x then 1 else 0) := by
    by_cases vx : v = x
    · subst v
      have farB : Strict s b x := far
      simp [strict,memW,geometry.fan.1,geometry.fan.2.1,farB]
    cases co : P.part v <;> by_cases va : v ∈ a.val <;> by_cases vp : Strict s b v <;>
      try simp [strict,memW,co,va,vp,vx]
    exact False.elim (vx (onlyBlack va co vp))
  change charge P s b = 0 at zero
  unfold charge at zero
  simp_rw [point,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at zero
  have rollback : charge P S b = 1-(W.card : ℤ) := by
    have one : (Finset.univ.filter (fun v : Fin n => v = x)).card = 1 := by
      rw [show Finset.univ.filter (fun v : Fin n => v = x) = {x} by ext v; simp]
      simp
    rw [one] at zero
    change charge P S b + (W.card : ℤ)-1 = 0 at zero
    omega
  have rootEq : S r = s r := by simp [S,Branch411.restoreRoot]
  have len := (G.facial _ (List.mem_toFinset.mp a.property)).2
  change charge P S (!S r) = 0 ∨ (a.val.length = 6 ∧ charge P S (!S r) = -1 ∧
    (∀ y ∈ G.neighbors x, y ∈ a.val → Strict s b y) ∧
    (∀ y, (Strict s b y ∧ y ∈ a.val) ↔ y = x ∨ y ∈ G.neighbors x ∧ y ∈ a.val))
  rw [rootEq,←show b = !s r from rfl,rollback]
  by_cases h : W.card = 1
  · left
    omega
  right
  have count : W.card = 2 := by omega
  have whitesOn (y : Fin n) (xy : y ∈ G.neighbors x) (ya : y ∈ a.val) : Strict s b y := by
    have yw : P.part y = true := by simp [P.cross _ _ xy,geometry.fan.1]
    have neW : y ≠ w := fun eq => noBlackNeighbor (G.symmetric _ _ (eq ▸ xy)) far
    by_contra noY
    have yn : y ∉ W := fun h => noY (memW.mp h).2.2
    have wn : w ∉ W := fun h => oldW (memW.mp h).2.2
    have sub : insert y (insert w W) ⊆ (a.val.filter P.part).toFinset := by
      apply Finset.insert_subset_iff.mpr
      refine ⟨by simp [ya,yw],Finset.insert_subset_iff.mpr ⟨by simp [wa,ww],Finset.filter_subset _ _⟩⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem (by simp [neW,yn]),Finset.card_insert_of_not_mem wn,
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp a.property)).1.filter _)] at le
    have length := face_whites P a
    omega
  refine ⟨by omega,by omega,whitesOn,?_⟩
  obtain ⟨i,j,ij,xi,xj⟩ := two_neighbors (List.mem_toFinset.mp a.property) geometry.fan.2.1
  have xiAdj := touch_adj (List.mem_toFinset.mp a.property) xi
  have xjAdj := touch_adj (List.mem_toFinset.mp a.property) xj
  have ia := (touch_ends xi).2
  have ja := (touch_ends xj).2
  have wi : i ∈ W := memW.mpr ⟨ia,by simp [P.cross _ _ xiAdj,geometry.fan.1],whitesOn i xiAdj ia⟩
  have wj : j ∈ W := memW.mpr ⟨ja,by simp [P.cross _ _ xjAdj,geometry.fan.1],whitesOn j xjAdj ja⟩
  have same : ({i,j} : Finset _) = W := by
    apply Finset.eq_of_subset_of_card_le _ (by simp [ij,count])
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact wi
    · exact wj
  intro y
  constructor
  · rintro ⟨yp,ya⟩
    cases hy : P.part y
    · exact .inl (onlyBlack ya hy yp)
    · have yW := memW.mpr ⟨ya,hy,yp⟩
      rw [←same,Finset.mem_insert,Finset.mem_singleton] at yW
      exact .inr ⟨yW.elim (fun eq => eq.symm ▸ xiAdj) (fun eq => eq.symm ▸ xjAdj),ya⟩
  · rintro (rfl|⟨xy,ya⟩)
    · exact ⟨far,geometry.fan.2.1⟩
    · exact ⟨whitesOn _ xy ya,ya⟩

/-- A black-anchor rollback either stays balanced or has exactly two
strict white neighbors on its terminal hexagon and charge minus one. -/
theorem fractional_black_anchor_rollback_charge {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0) :
    let S := Branch411.restoreRoot r s a
    charge P S (!S r) = 0 ∨ (a.val.length = 6 ∧ charge P S (!S r) = -1 ∧
      ∀ y ∈ G.neighbors x, y ∈ a.val → Strict s (!s r) y) := by
  rcases fractional_black_anchor_rollback_profile P r geometry data full occ junction bound far M matched zero with
    balanced|⟨hex,negative,white,_⟩
  · exact .inl balanced
  · exact .inr ⟨hex,negative,white⟩


end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_black_anchor_rollback_charge

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_black_anchor_rollback_profile

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 380000 in
/-- The restored pure shore has exactly one exiting matching edge.
It leads to the white neighbor on the low face that was not paired
with the anchor. -/
theorem fractional_negative_anchor_unique_match_exit {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0)
    (negative : let S := Branch411.restoreRoot r s a; charge P S (!S r) = -1) :
    let S := Branch411.restoreRoot r s a
    ∃ y : Fin n, Touch a.val x y ∧ y ≠ M.mate x ∧
      Strict S (!S r) (M.mate y) ∧
      (∀ v, (Strict S (!S r) v ∧ ¬Strict S (!S r) (M.mate v)) ↔ v = M.mate y) := by
  classical
  let S := Branch411.restoreRoot r s a
  let b := !s r
  have noRoot : s r ≠ b := by cases e : s r <;> simp [b,e]
  have rootEq : S r = s r := by simp [S,Branch411.restoreRoot]
  have pure (v : Fin n) : Strict S (!S r) v ↔ Strict s b v ∧ v ∉ a.val := by
    rw [rootEq]
    constructor
    · intro strict
      have out : v ∉ a.val := fun va => noRoot (by simpa [S,Branch411.restoreRoot,b] using strict a va)
      refine ⟨fun g vg => ?_,out⟩
      have ga : g ≠ a := fun e => out (e ▸ vg)
      simpa [S,Branch411.restoreRoot,ga,b] using strict g vg
    · rintro ⟨strict,out⟩ g vg
      have ga : g ≠ a := fun e => out (e ▸ vg)
      simpa [S,Branch411.restoreRoot,ga,b] using strict g vg
  rcases fractional_black_anchor_rollback_profile P r geometry data full occ junction bound far M matched zero with
    balance|⟨hex,_,white,profile⟩
  · rw [show charge P S (!S r) = -1 from negative] at balance
    omega
  obtain ⟨i,j,ij,xi,xj⟩ := two_neighbors (List.mem_toFinset.mp a.property) geometry.fan.2.1
  have ai := touch_adj (List.mem_toFinset.mp a.property) xi
  have aj := touch_adj (List.mem_toFinset.mp a.property) xj
  have ia := (touch_ends xi).2
  have ja := (touch_ends xj).2
  have only (v : Fin n) (adj : v ∈ G.neighbors x) (va : v ∈ a.val) : v = i ∨ v = j := by
    by_contra none
    push_neg at none
    have iz : i ≠ z := fun e => geometry.outside (e ▸ ia)
    have jz : j ≠ z := fun e => geometry.outside (e ▸ ja)
    have vz : v ≠ z := fun e => geometry.outside (e ▸ va)
    have excl := packing_length [v,i,j,z] (G.neighbors x)
      (by simp [none.1,none.2,ij,iz,jz,vz]) (by simp [adj,ai,aj,geometry.across])
    rw [G.cubic] at excl
    norm_num at excl
  have ma := fractional_black_anchor_mate_on_low_face P r geometry data full occ junction bound far M matched
  have mPair := only (M.mate x) (M.adjacent x) ma
  have restore {v : Fin n} : Strict s b v ∧ v ∈ a.val ↔ v = x ∨ v = i ∨ v = j := by
    rw [profile]
    constructor
    · rintro (eq|⟨adj,va⟩)
      · exact .inl eq
      · exact .inr (only v adj va)
    · rintro (eq|rfl|rfl)
      · exact .inl eq
      · exact .inr ⟨ai,ia⟩
      · exact .inr ⟨aj,ja⟩
  have choose {v y : Fin n} (xf : Touch a.val x y) (yf : y ∈ a.val) (vy : v ≠ y)
      (mx : M.mate x = v) (layout : ∀ u, Strict s b u ∧ u ∈ a.val ↔ u = x ∨ u = v ∨ u = y) :
      ∃ y : Fin n, Touch a.val x y ∧ y ≠ M.mate x ∧ Strict S (!S r) (M.mate y) ∧
        (∀ u, (Strict S (!S r) u ∧ ¬Strict S (!S r) (M.mate u)) ↔ u = M.mate y) := by
    have yv : y ≠ v := vy.symm
    have yp := (layout y).mpr (.inr (.inr rfl))
    have matePure := matched b y yp.1
    have mOut : M.mate y ∉ a.val := by
      intro mOn
      rcases (layout _).mp ⟨matePure,mOn⟩ with e|e|e
      · exact yv ((M.invol y).symm.trans ((congrArg M.mate e).trans mx))
      · have mV : M.mate v = x := by rw [←mx,M.invol]
        have yX : y = x := (M.invol y).symm.trans ((congrArg M.mate e).trans mV)
        have self := touch_adj (List.mem_toFinset.mp a.property) xf
        rw [yX] at self
        exact (G.simple x).2 self
      · have self := M.adjacent y
        rw [e] at self
        exact (G.simple y).2 self
    have mS := (pure _).mpr ⟨matePure,mOut⟩
    refine ⟨y,xf,mx.symm ▸ yv,mS,?_⟩
    intro u
    constructor
    · rintro ⟨uS,missing⟩
      have us := (pure _).mp uS
      have mu := matched b u us.1
      have out : M.mate u ∈ a.val := Classical.byContradiction fun h => missing ((pure _).mpr ⟨mu,h⟩)
      rcases (layout _).mp ⟨mu,out⟩ with e|e|e
      · have uv : u = v := (M.invol u).symm.trans ((congrArg M.mate e).trans mx)
        have vA : v ∈ a.val := by rw [←mx]; exact ma
        exact False.elim (us.2 (uv ▸ vA))
      · have mV : M.mate v = x := by rw [←mx,M.invol]
        have ux : u = x := (M.invol u).symm.trans ((congrArg M.mate e).trans mV)
        exact False.elim (us.2 (ux ▸ geometry.fan.2.1))
      · exact (M.invol u).symm.trans (congrArg M.mate e)
    · rintro rfl
      exact ⟨mS,fun h => ((pure _).mp (M.invol y ▸ h)).2 yf⟩
  rcases mPair with e|e
  · exact choose xj ja ij e fun _ => restore
  · exact choose xi ia ij.symm e fun _ => restore.trans (or_congr Iff.rfl or_comm)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_negative_anchor_unique_match_exit
