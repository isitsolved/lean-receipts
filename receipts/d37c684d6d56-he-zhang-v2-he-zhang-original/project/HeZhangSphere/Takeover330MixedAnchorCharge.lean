import HeZhangSphere.Takeover330MixedAnchorFar

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private ray_low_from_strict root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction
open private opposite_unique from HeZhangSphere.Branch330Fraction

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Low corners at the actual anchor match the source-ray low shore.
The terminal arrival is the only low corner that can be on the far shore. -/
theorem MixedRepairs.anchor_low_source_profile
    {s u : Face G} {x : Fin n} {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    (anchor : level P r x = height P r (corner u)/6) (pos : 0 < level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    {d : Face G → Bool} (cut : MixedLevelCut F d (level P r x : ℚ)) :
    let k := level P r x
    (∀ g : Face G, height P r (corner g) ≤ 6*k → g ≠ u → d g = d r) ∧
    ∃ w ∈ u.val, P.part w = true ∧ level P r w+1 = k ∧
      ∀ g : Face G, w ∈ g.val → g ≠ u → d g = d r := by
  classical
  let k := level P r x
  change MixedLevelCut F d (k : ℚ) at cut
  obtain ⟨m,ray⟩ := rep.source
  obtain ⟨j,jk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change k = j.succ at jk
  have uH : height P r (corner u) = 6*k := by
    have mod := height_mod P r (corner u)
    simp [phase] at mod
    omega
  have fHigh {v : Fin n} (hi : k ≤ level P r v) : f v = initial P r v :=
    (ray.invariants P r).2.1 v (by omega)
  have lower {v : Fin n} (vx : v ≠ x) (lo : level P r v < k) : F v ≤ f v := by
    have zFixed := rep.bLow v (by omega)
    rcases rep.aBands.range P r v with hv|hv <;>
      simp only [join,anchorPotential,if_neg vx,add_zero,Branch222.combine,hv,zFixed] <;> linarith
  let mask (v : Fin n) : ℕ := if F v = (k : ℚ) then 0 else 1
  have bd : BoundaryAt d mask 0 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have lowF (v : Fin n) (small : f v < (k : ℚ)) : Strict d (d r) v := by
    apply ray_low_from_strict P r ray j d
    · intro w hw q wq
      have lt : f w < (k : ℚ) := by simpa only [jk,Nat.cast_succ] using hw
      have low : level P r w < k := by
        apply lt_of_not_ge
        intro hi
        have lower : (k : ℚ) ≤ (level P r w : ℚ) := by exact_mod_cast hi
        rw [fHigh hi,initial] at lt
        linarith
      have wx : w ≠ x := fun e => by subst w; exact (lt_irrefl _ low)
      have lt' := (lower wx low).trans_lt lt
      exact strict_off_level bd (show mask w ≠ 0 by simp [mask,lt'.ne]) wq
    · simpa only [jk,Nat.cast_succ] using small
  obtain ⟨low,w,wu,ww,wk,rest,_,_⟩ := root_below_ray_tip P r ray pos uH lowF
  exact ⟨low,w,wu,ww,wk,rest⟩

/-- The matching at a far black anchor uses the low face. Restoring
that face loses one black and one or two white strict vertices. -/
theorem black_anchor_rollback_charge
    {u t : Face G} {x w : Fin n} (two : TwoThirds P r u x w t)
    {d : Face G → Bool} {k : ℕ} (uHeight : height P r (corner u) = 6*k)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*k → g ≠ u → d g = d r)
    (incoming : ∃ v ∈ u.val, P.part v = true ∧
      ∀ g : Face G, v ∈ g.val → g ≠ u → d g = d r)
    (far : Strict d (!d r) x) (M : Perfect G)
    (internal : ∀ v, Strict d (!d r) v → Strict d (!d r) (M.mate v))
    (zero : charge P d (!d r) = 0) :
    M.mate x ∈ u.val ∧
    Branch411.doubleCut_removed P r d u false = {x} ∧
    let W := Branch411.doubleCut_removed P r d u true
    let S := Branch411.restoreRoot r d u
    (W.card = 1 ∧ charge P S (!S r) = 0) ∨ (W.card = 2 ∧ charge P S (!S r) = -1) := by
  classical
  have farU := far u two.fan.2.1
  have rNot : (!d r) ≠ d r := by cases co : d r <;> simp [co]
  have tu : t ≠ u := fun eq => two.notShared (eq.symm ▸ two.fan.2.1)
  have tRoot := low t (two.low.trans uHeight).le tu
  have mateOn : M.mate x ∈ u.val := by
    apply Classical.byContradiction
    intro off
    have eq := next_white_unique two.fan.2.1 two.across (M.adjacent x) two.outside off
    exact rNot (((internal x far) t (eq ▸ two.opposite)).symm.trans tRoot)
  obtain ⟨v,vu,vw,vRoot⟩ := incoming
  have notTouch {b : Fin n} (bp : Strict d (!d r) b) : ¬Touch u.val v b := by
    intro touch
    obtain ⟨a,c,ac,va,ba,vc,bc⟩ := edge_faces (touch_adj (List.mem_toFinset.mp u.property) touch)
    by_cases au : a = u
    · exact rNot ((bp c bc).symm.trans (vRoot c vc (fun cu => ac (au.trans cu.symm))))
    · exact rNot ((bp a ba).symm.trans (vRoot a va au))
  have vMixed : ¬Strict d (!d r) v := by
    intro pure
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨i,iu⟩ := L.corners u vu
    let j : Fin 3 := i+1
    have ju : L.face j ≠ u := fun e => by have eq := L.faces (e.trans iu.symm); omega
    exact rNot ((pure _ (L.incident j)).symm.trans (vRoot _ (L.incident j) ju))
  have blacks : Branch411.doubleCut_removed P r d u false = {x} := by
    ext b
    simp only [Branch411.doubleCut_removed,Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨bu,bb,bp⟩
      exact opposite_unique P vu vw bu two.fan.2.1 bb two.fan.1 (notTouch bp) (notTouch far)
    · rintro rfl
      exact ⟨two.fan.2.1,two.fan.1,far⟩
  let W := Branch411.doubleCut_removed P r d u true
  have pos : 0 < W.card := by
    have white : P.part (M.mate x) = true := by simp [P.cross _ _ (M.adjacent x),two.fan.1]
    exact Finset.card_pos.mpr ⟨M.mate x,by
      simp [W,Branch411.doubleCut_removed,mateOn,white,internal x far]⟩
  have cap : W.card ≤ 2 := by
    let whites := (u.val.filter P.part).toFinset
    have off : v ∉ W := by simp [W,Branch411.doubleCut_removed,vMixed]
    have sub : insert v W ⊆ whites := by
      refine Finset.insert_subset (by simp [whites,vu,vw]) ?_
      intro e em
      have data : e ∈ u.val ∧ P.part e = true ∧ Strict d (!d r) e := by
        simpa [W,Branch411.doubleCut_removed] using em
      simp [whites,data.1,data.2.1]
    have size := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem off] at size
    have count : whites.card = (u.val.filter P.part).length :=
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp u.property)).1.filter _)
    have len := (G.facial _ (List.mem_toFinset.mp u.property)).2
    have wh := face_whites P u
    omega
  have mass := Branch411.doubleCut_restore_charge P r farU
  rw [zero,blacks,Finset.card_singleton] at mass
  change _ = 0+1-(W.card : ℤ) at mass
  refine ⟨mateOn,blacks,?_⟩
  by_cases one : W.card = 1
  · exact .inl ⟨one,by rw [mass,one]; norm_num⟩
  · have two : W.card = 2 := by omega
    exact .inr ⟨two,by rw [mass,two]; norm_num⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_low_source_profile
#print axioms HeZhang.FacialMap.Sphere.Branch330.black_anchor_rollback_charge
