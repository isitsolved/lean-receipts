import HeZhangSphere.Split330MixedAnchorRollback
import HeZhangSphere.Branch330BlackJunction

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private occupancy_congr_on level_at_face from HeZhangSphere.Branch330MixedRecorded
open private root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t u : Face G}

/-- A lowered black tip in the first band above a separated splice starts
on a face incident to the actual anchor. -/
theorem MixedRepairs.anchor_gap_first_tip {x v : Fin n} {f g h H : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g h)
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v)) (sq : r.val.length = 4)
    (anchor : level P r x = height P r (corner u)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6)
    (join : H = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (covered : ∀ a, 1 ≤ occupancyQ P H a)
    {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w)
    (lb : level P r b = level P r x+1) (changed : h b ≠ initial P r b) :
    x ∈ a.val := by
  classical
  let k := level P r x
  have ha : height P r (corner a) = 6*(k+1) := by
    have band := (mv.band P r).1
    have hm := height_mod P r (corner a)
    simp [phase] at hm
    omega
  have atNe : a ≠ t := by intro eq; rw [eq] at ha; omega
  have regular : arity P r a ≤ 1 := by
    by_contra! big
    exact atNe (mixed_integer_saddle_unique P r sq integer fractional a (by omega))
  obtain ⟨_,ray⟩ := rep.source
  rcases rep.bBands (k+1) with fixed|⟨a',d',b',w',move,lb',lw',values⟩
  · exact False.elim (changed (fixed b lb))
  have bw' : b ≠ w' := fun eq => by have col := mv.start.black; rw [eq,move.white] at col; contradiction
  have sameB : b = b' := by
    by_cases hit : b = b'
    · exact hit
    · exact False.elim (changed (by simpa [hit,bw'] using values b lb))
  subst b'
  have sameW : w' = w := by
    apply Classical.byContradiction
    intro ne
    have lbDiff := mv.blackLegs w' move.across ne
    have flat := move.flat
    omega
  subst w'
  have aa' : a = a' := by
    exact ((mv.tips P r a').1.mp ((move.tips P r a').1.mpr rfl)).symm
  subst a'
  apply Classical.byContradiction
  intro off
  let pre := Branch222.combine (initial P r) f (Branch222.combine (initial P r) g h)
  have same : occupancyQ P pre a = occupancyQ P (inwardPotential (initial P r) b w) a := by
    apply occupancy_congr_on P
    intro y ya
    have hy := level_at_face P r ya ha
    have fixF := (ray.invariants P r).2.1 y (by omega)
    have fixG := rep.aLow y (by omega)
    have eq : pre y = h y := by simp [pre,Branch222.combine,fixF,fixG,Branch411.initial,initial]
    rw [eq]
    by_cases high : level P r y = k+1
    · simpa [inwardPotential] using values y high
    · have nb : y ≠ b := fun eq => high (eq ▸ lb)
      have nw : y ≠ w := fun eq => high (eq ▸ lw')
      simp [inwardPotential,nb,nw,rep.bLow y (by omega)]
  have da : d ≠ a := by intro eq; have rise := mv.rise; rw [eq] at rise; omega
  have cov := covered a
  rw [join,Branch222.anchor_occupancy,if_neg off,same,mv.transfers P r,initial_occ,
    if_neg da.symm,if_pos rfl] at cov
  have cap : (arity P r a : ℚ) ≤ 1 := by exact_mod_cast regular
  linarith


set_option maxHeartbeats 520000 in
/-- The actual matching across the black-anchor rollback leaves charge
zero or minus one. In the latter case both nonterminal white neighbors
on the low hexagon were strict on the original far shore. -/
theorem MixedRepairs.anchor_gap_black_charge {x z : Fin n} {b' : Face G} {f g h H : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g h) (geometry : TwoThirds P r u x z b')
    (anchor : level P r x = height P r (corner u)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6) (pos : 0 < level P r x)
    (join : H = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (unit : ∀ e, atVertex x e → load P H e = 1)
    (covered : ∀ a, 0 < occupancyQ P H a)
    {s : Face G → Bool} (cut : MixedLevelCut H s (level P r x : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (zero : charge P s (!s r) = 0) :
    let S := Branch411.restoreRoot r s u
    charge P S (!S r) = 0 ∨ (u.val.length = 6 ∧ charge P S (!S r) = -1 ∧
      ∀ y ∈ G.neighbors x, y ∈ u.val → Strict s (!s r) y) := by
  classical
  let S := Branch411.restoreRoot r s u
  let b := !s r
  have rootFar : s r ≠ b := by cases col : s r <;> simp [b,col]
  have ha : height P r (corner u) = 6 * level P r x := by
    have modU := height_mod P r (corner u)
    simp [phase] at modU
    omega
  obtain ⟨_,_,_,_,flowRoot,_,_⟩ := rep.anchor_restore_low_face geometry.fan.2.1 anchor gap
    pos join unit covered cut far
  have mateOn := rep.black_anchor_mate_on_low_face geometry anchor gap pos join unit covered cut far M matched
  obtain ⟨_,ray⟩ := rep.source
  obtain ⟨_,w,wa,ww,wl,wOther,_,_⟩ := root_below_ray_tip P r ray pos ha flowRoot
  have oldW : ¬Strict s b w := by
    intro pure
    obtain ⟨L⟩ := link_exists (G := G) w
    obtain ⟨i,ei⟩ := L.corners u wa
    let j : Fin 3 := i+1
    have ja : L.face j ≠ u := fun e => by
      have ji := L.faces (e.trans ei.symm)
      omega
    exact rootFar ((wOther _ (L.incident j) ja).symm.trans (pure _ (L.incident j)))
  have noBlackNeighbor {v : Fin n} (wv : v ∈ G.neighbors w) : ¬Strict s b v := by
    intro pure
    obtain ⟨q,q',ne,wq,vq,wq',vq'⟩ := edge_faces wv
    by_cases qa : q = u
    · exact rootFar ((wOther _ wq' (fun e => ne (qa.trans e.symm))).symm.trans (pure _ vq'))
    · exact rootFar ((wOther _ wq qa).symm.trans (pure _ vq))
  let W := (u.val.filter P.part).toFinset.filter (fun v => Strict s b v)
  have memW {v : Fin n} : v ∈ W ↔ v ∈ u.val ∧ P.part v = true ∧ Strict s b v := by
    simp [W,and_assoc]
  have need : 1 ≤ W.card := by
    have col : P.part (M.mate x) = true := by simp [P.cross _ _ (M.adjacent x),geometry.fan.1]
    exact Finset.card_pos.mpr ⟨M.mate x, memW.mpr ⟨mateOn,col,matched b x far⟩⟩
  have cap : W.card+1 ≤ u.val.length/2 := by
    have wwF : w ∈ (u.val.filter P.part).toFinset := by simp [wa,ww]
    have outside : w ∉ W := fun m => oldW (memW.mp m).2.2
    have sub : insert w W ⊆ (u.val.filter P.part).toFinset :=
      Finset.insert_subset_iff.mpr ⟨wwF,Finset.filter_subset _ _⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem outside,
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp u.property)).1.filter _)] at h
    have len := face_whites P u
    omega
  obtain ⟨i,j,ij,wi,wj⟩ := two_neighbors (List.mem_toFinset.mp u.property) wa
  have ia := (touch_ends wi).2
  have ja := (touch_ends wj).2
  have adjI := touch_adj (List.mem_toFinset.mp u.property) wi
  have adjJ := touch_adj (List.mem_toFinset.mp u.property) wj
  have bi : P.part i = false := by simp [P.cross _ _ adjI,ww]
  have bj : P.part j = false := by simp [P.cross _ _ adjJ,ww]
  have xi : x ≠ i := fun eq => noBlackNeighbor adjI (eq ▸ far)
  have xj : x ≠ j := fun eq => noBlackNeighbor adjJ (eq ▸ far)
  have onlyBlack {v : Fin n} (va : v ∈ u.val) (co : P.part v = false) (vp : Strict s b v) : v = x := by
    apply Classical.byContradiction
    intro ne
    have vi : v ≠ i := fun eq => noBlackNeighbor adjI (eq ▸ vp)
    have vj : v ≠ j := fun eq => noBlackNeighbor adjJ (eq ▸ vp)
    let blacks := u.val.filter (fun z => !P.part z)
    have nd : [v,x,i,j].Nodup := by simp [ne,vi,vj,xi,xj,ij]
    have lb := packing_length _ blacks nd (by simp [blacks,va,co,geometry.fan.2.1,geometry.fan.1,ia,ja,bi,bj])
    have total := (List.filter_append_perm P.part u.val).length_eq
    have whites := face_whites P u
    have arity := (G.facial _ (List.mem_toFinset.mp u.property)).2
    simp only [List.length_append] at total
    change (u.val.filter P.part).length + blacks.length = u.val.length at total
    simp only [List.length_cons,List.length_nil] at lb
    omega
  have strict (v : Fin n) : Strict S b v ↔ Strict s b v ∧ v ∉ u.val := by
    constructor
    · intro pure
      have out : v ∉ u.val := fun va => rootFar (by simpa [S,Branch411.restoreRoot] using pure u va)
      refine ⟨fun q vq => ?_,out⟩
      have qa : q ≠ u := fun eq => out (eq ▸ vq)
      simpa [S,Branch411.restoreRoot,qa] using pure q vq
    · rintro ⟨pure,out⟩ q vq
      have qa : q ≠ u := fun eq => out (eq ▸ vq)
      simpa [S,Branch411.restoreRoot,qa] using pure q vq
  have point (v : Fin n) :
      (if Strict s b v then if P.part v then (1 : ℤ) else -1 else 0) =
      (if Strict S b v then if P.part v then (1 : ℤ) else -1 else 0) +
      (if v ∈ W then 1 else 0) - (if v = x then 1 else 0) := by
    by_cases vx : v = x
    · subst v
      have farB : Strict s b x := far
      simp [strict,memW,geometry.fan.1,geometry.fan.2.1,farB]
    cases co : P.part v <;> by_cases va : v ∈ u.val <;> by_cases vp : Strict s b v <;>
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
  have len := (G.facial _ (List.mem_toFinset.mp u.property)).2
  change charge P S (!S r) = 0 ∨ (u.val.length = 6 ∧ charge P S (!S r) = -1 ∧
    (∀ y ∈ G.neighbors x, y ∈ u.val → Strict s b y))
  rw [rootEq,←show b = !s r from rfl,rollback]
  by_cases h : W.card = 1
  · left
    omega
  right
  have count : W.card = 2 := by omega
  have whitesOn (y : Fin n) (xy : y ∈ G.neighbors x) (ya : y ∈ u.val) : Strict s b y := by
    have yw : P.part y = true := by simp [P.cross _ _ xy,geometry.fan.1]
    have neW : y ≠ w := fun eq => noBlackNeighbor (G.symmetric _ _ (eq ▸ xy)) far
    apply Classical.byContradiction
    intro noY
    have yn : y ∉ W := fun h => noY (memW.mp h).2.2
    have wn : w ∉ W := fun h => oldW (memW.mp h).2.2
    have sub : insert y (insert w W) ⊆ (u.val.filter P.part).toFinset := by
      apply Finset.insert_subset_iff.mpr
      refine ⟨by simp [ya,yw],Finset.insert_subset_iff.mpr ⟨by simp [wa,ww],Finset.filter_subset _ _⟩⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem (by simp [neW,yn]),Finset.card_insert_of_not_mem wn,
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp u.property)).1.filter _)] at le
    have length := face_whites P u
    omega
  exact ⟨by omega,by omega,whitesOn⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_gap_first_tip

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_gap_black_charge
