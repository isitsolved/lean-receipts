import HeZhangSphere.Parallel330MixedRepairs
import HeZhangSphere.Branch330MixedPeakAbove
import HeZhangSphere.Branch330MainPathColor

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

include P in
private theorem proper_color_eq_iff (c d : Face G → ZMod 3)
    (pc : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (pd : ∀ e : Edge G, d (left G e) ≠ d (right G e))
    (e₀ : Edge G) (a b : Face G) : c a = c b ↔ d a = d b := by
  let U := c (head P e₀)-c (tail P e₀)
  let V := d (head P e₀)-d (tail P e₀)
  have nonzero (f : Face G → ZMod 3)
      (hf : ∀ e : Edge G, f (left G e) ≠ f (right G e)) :
      f (head P e₀)-f (tail P e₀) ≠ 0 := by
    apply sub_ne_zero.mpr
    cases h : P.part (src G e₀)
    · simpa [tail,head,h] using (hf e₀).symm
    · simpa [tail,head,h] using hf e₀
  let D (q : Face G) := U * d q - V * c q
  have flat (e : Edge G) : D (left G e) = D (right G e) := by
    have hc : c (head P e)-c (tail P e) = U := main_color_step P c pc e e₀
    have hd : d (head P e)-d (tail P e) = V := main_color_step P d pd e e₀
    have eq : D (head P e) = D (tail P e) := by
      apply sub_eq_zero.mp
      change U*d (head P e)-V*c (head P e)-(U*d (tail P e)-V*c (tail P e)) = 0
      calc
        _ = U*(d (head P e)-d (tail P e))-V*(c (head P e)-c (tail P e)) := by ring
        _ = 0 := by rw [hc,hd]; ring
    cases h : P.part (src G e)
    · simpa [tail,head,h] using eq.symm
    · simpa [tail,head,h] using eq
  have data := dual_connected G D flat a b
  change U*d a - V*c a = U*d b - V*c b at data
  constructor
  · intro e
    rw [e,sub_left_inj] at data
    exact (mul_right_inj' (nonzero c pc)).mp data
  · intro e
    rw [e,sub_right_inj] at data
    exact (mul_right_inj' (nonzero d pd)).mp data

private theorem occupancy_congr_on {f g : Fin n → ℚ} {q : Face G}
    (same : ∀ v ∈ q.val, f v = g v) : occupancyQ P f q = occupancyQ P g q := by
  unfold occupancyQ
  congr 1
  exact List.map_congr_left (fun v hv => by simp [signedValue,same v hv])

private theorem level_at_face {q : Face G} {v : Fin n} {j : ℕ}
    (vq : v ∈ q.val) (qH : height P r (corner q) = 6*j) :
    level P r v ≤ j ∧ j ≤ level P r v+1 := by
  have rad := height_of_radius P r vq
  rw [qH] at rad
  unfold level
  cases c : P.part v <;> simp [phase,c] at rad <;> omega

private theorem repaired_color (c : Face G → ZMod 3)
    (pc : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {k : ℕ} {u : Face G} {f : Fin n → ℚ} (rep : Branch411.Repaired P r k u f) :
    c u = c r := by
  cases rep with
  | root => rfl
  | extend _ fan arr => exact Branch411.arrival_color P r c pc fan arr

/-- If the fractional inward arm moves below the integer saddle, all
its actual moves are non-root colored. Its first affected face needs
the anchor, and the transported source face needs that same anchor.
They are distinct faces sharing the anchor, so their colors differ. -/
theorem MixedRepairs.inward_nonroot_below_integer {s u : Face G} {source aArm z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u source aArm z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (sq : r.val.length = 4) {w x : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (ur : u ≠ r)
    (final : F = anchorPotential P
      (Branch222.combine (initial P r) source (Branch222.combine (initial P r) aArm z)) x)
    (covered : ∀ q : Face G, 1 ≤ occupancyQ P F q)
    {v : Fin n} (vChanged : z v ≠ initial P r v)
    (below : level P r v < height P r (corner s)/6) :
    x ∈ u.val ∧ ∀ (a d : Face G) (b y : Fin n), Inward P r a d b y →
      z b ≠ initial P r b → c a ≠ c r := by
  classical
  let U := height P r (corner u)/6
  let S := height P r (corner s)/6
  let J (j : ℕ) := ∃ y, level P r y = j ∧ z y ≠ initial P r y
  have any : ∃ j, J j := ⟨level P r v,v,rfl,vChanged⟩
  let j := Nat.find any
  obtain ⟨v₀,hv₀,ne₀⟩ := Nat.find_spec any
  change level P r v₀ = j at hv₀
  have jv : j ≤ level P r v := Nat.find_min' any ⟨v,rfl,vChanged⟩
  have jS : j < S := jv.trans_lt below
  have uj : U < j := by
    by_contra! lo
    exact ne₀ (rep.bLow v₀ (hv₀ ▸ lo))
  have fixedBelow (y : Fin n) (hy : level P r y < j) : z y = initial P r y := by
    by_contra change
    exact (not_le_of_gt hy) (Nat.find_min' any ⟨y,rfl,change⟩)
  rcases rep.bBands j with fixed|⟨q,t,b,y,mv,bj,yj,applied⟩
  · exact False.elim (ne₀ (fixed v₀ hv₀))
  have qH : height P r (corner q) = 6*j := by
    have qm := height_mod P r (corner q)
    have qb := (mv.band P r).1
    simp only [phase] at qm
    omega
  have uH : height P r (corner u) = 6*U := by
    have um := height_mod P r (corner u)
    simp only [phase] at um
    dsimp only [U]
    omega
  have sqNe : q ≠ s := by
    intro eq
    have qS : height P r (corner q)/6 < S := by rw [qH]; omega
    rw [eq] at qS
    exact (Nat.lt_irrefl _ qS)
  have uNe : u ≠ s := by
    intro eq
    have hU : height P r (corner u)/6 < j := uj
    rw [eq] at hU
    exact (not_lt_of_ge jS.le) hU
  have qu : q ≠ u := by intro eq; rw [eq,uH] at qH; omega
  have qr : q ≠ r := by intro eq; rw [eq,root_height] at qH; omega
  have capQ : arity P r q ≤ 1 :=
    Nat.lt_succ_iff.mp (not_le.mp (fun ge => sqNe (mixed_integer_saddle_unique P r sq saddle frac q ge)))
  have capU : arity P r u ≤ 1 :=
    Nat.lt_succ_iff.mp (not_le.mp (fun ge => uNe (mixed_integer_saddle_unique P r sq saddle frac u ge)))
  obtain ⟨_,sourceRep⟩ := rep.source
  let pre := Branch222.combine (initial P r) source (Branch222.combine (initial P r) aArm z)
  have atU : occupancyQ P pre u = occupancyQ P source u := by
    apply occupancy_congr_on P
    intro l lu
    have low := (level_at_face P r lu uH).1
    have hval := rep.aLow l (low.trans_lt (uj.trans jS))
    have zval := rep.bLow l low
    simp [pre,Branch222.combine,hval,zval]
  have xu : x ∈ u.val := by
    apply Classical.byContradiction
    intro excluded
    have before := repaired_occupancy P r sourceRep u
    have after := covered u
    rw [final,anchor_occupancy,atU,before,if_neg excluded,if_neg ur,if_pos rfl] at after
    have cap : (arity P r u : ℚ) ≤ 1 := by exact_mod_cast capU
    linarith
  have byNe : b ≠ y := unequal G (dartOf G mv.across)
  have atQ : occupancyQ P pre q = occupancyQ P (inwardPotential (initial P r) b y) q := by
    apply occupancy_congr_on P
    intro l lq
    have hq := level_at_face P r lq qH
    have base0 := (sourceRep.invariants P r).2.1 l (show U ≤ level P r l by omega)
    have base : source l = initial P r l := base0
    have aBase := rep.aLow l (hq.1.trans_lt jS)
    have eq : pre l = z l := by simp [pre,Branch222.combine,base,aBase]
    rw [eq]
    by_cases lh : level P r l = j
    · simpa [inwardPotential] using applied l lh
    · have lb : l ≠ b := fun e => lh (e.symm ▸ bj)
      have ly : l ≠ y := fun e => lh (e.symm ▸ yj)
      simp [inwardPotential,lb,ly,fixedBelow l (lt_of_le_of_ne hq.1 lh)]
  have xq : x ∈ q.val := by
    apply Classical.byContradiction
    intro excluded
    have before := mv.transfers P r (initial P r) q
    have after := covered q
    have tq : q ≠ t := by intro eq; have rise := mv.rise; rw [←eq] at rise; omega
    rw [final,anchor_occupancy,atQ,before,if_neg excluded,if_neg tq,if_pos rfl,initial_occ] at after
    have cap : (arity P r q : ℚ) ≤ 1 := by exact_mod_cast capQ
    linarith
  have lowered : z b ≠ initial P r b := by
    have val := applied b bj
    simp [byNe] at val
    intro same
    linarith
  obtain ⟨d,l,m,pd,_,_,dyes⟩ := rep.armColors
  have qc : d q = m := color_exclusive P r d pd ⟨q,t,b,y,mv,rfl,Or.inl rfl⟩ (dyes b lowered)
  have baseColor := repaired_color P r d pd sourceRep
  have qColor : d q ≠ d r := fun eq =>
    qu (around_distinct G d pd xq xu (eq.trans baseColor.symm))
  have ref := undirected (dartOf G mv.across)
  refine ⟨xu, fun a dest start finish step changed same => ?_⟩
  have ac : d a = m := color_exclusive P r d pd
    ⟨a,dest,start,finish,step,rfl,Or.inl rfl⟩ (dyes start changed)
  exact qColor ((qc.trans ac.symm).trans ((proper_color_eq_iff P c d proper pd ref a r).mp same))

/-- In the integer-first order, the first band of the A repair consists of
the inward rhombus out of the actual integer saddle. The conclusion also
holds when the fractional terminal has the same integral band. -/
theorem MixedRepairs.first_integer_rhombus {s u : Face G} {source aArm z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u source aArm z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (sq : r.val.length = 4) {x : Fin n} (saddle : 2 ≤ arity P r s)
    (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (order : height P r (corner s)/6 ≤ height P r (corner u)/6)
    (xBand : level P r x = height P r (corner u)/6)
    (final : F = anchorPotential P
      (Branch222.combine (initial P r) source
        (Branch222.combine (initial P r) aArm z)) x)
    (atS : occupancyQ P F s = 1)
    (coveredU : 1 ≤ occupancyQ P F u) :
    let k := height P r (corner s)/6
    ∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧
      level P r b = k ∧ level P r y = k ∧
      (∀ v, level P r v = k →
        aArm v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) ∧
      x ∉ s.val := by
  classical
  let k := height P r (corner s)/6
  let U := height P r (corner u)/6
  let pre := Branch222.combine (initial P r) source (Branch222.combine (initial P r) aArm z)
  have sH : height P r (corner s) = 6*k := by
    have hm := height_mod P r (corner s)
    simp only [phase] at hm
    dsimp only [k]
    omega
  have uH : height P r (corner u) = 6*U := by
    have hm := height_mod P r (corner u)
    simp only [phase] at hm
    dsimp only [U]
    omega
  have su : s ≠ u := fun eq => by rw [eq] at saddle; omega
  have sr : s ≠ r := by
    intro eq
    rw [eq] at saddle
    simp [arity,lows,below,root_height] at saddle
  have arityS : arity P r s = 2 := by
    have ub := arity_le_two P r sq s
    omega
  obtain ⟨_,sourceRep⟩ := rep.source
  have preOcc {g : Face G} (hg : height P r (corner g) = 6*k) :
      occupancyQ P pre g = occupancyQ P source g + occupancyQ P aArm g - arity P r g := by
    let pair := Branch222.combine (initial P r) aArm z
    have eq : occupancyQ P pair g = occupancyQ P aArm g := by
      apply occupancy_congr_on P
      intro v vg
      have lv := (level_at_face P r vg hg).1
      have fixed := rep.bLow v (lv.trans order)
      simp [pair,Branch222.combine,fixed]
    rw [show occupancyQ P pre g = _ from
      Branch222.combine_occupancy P (initial P r) source pair g,eq,initial_occ]
  have sourceS : occupancyQ P source s = 2 := by
    rw [repaired_occupancy P r sourceRep,if_neg su,if_neg sr,arityS]
    norm_num
  have sourceU : occupancyQ P source u = (arity P r u : ℚ)-1 := by
    rw [repaired_occupancy P r sourceRep,if_neg ur,if_pos rfl,add_zero]
  have notX (uArmLe : U = k → occupancyQ P aArm u ≤ arity P r u) : x ∉ s.val := by
    intro xs
    have leX : U ≤ k := by simpa only [xBand] using (level_at_face P r xs sH).1
    have uk : U = k := le_antisymm leX order
    have uK : height P r (corner u) = 6*k := uH.trans (congrArg (fun v : ℕ => 6*v) uk)
    have xu : x ∈ u.val := by
      apply Classical.byContradiction
      intro absent
      rw [final,anchor_occupancy,if_neg absent,preOcc uK,sourceU] at coveredU
      have cap : (arity P r u : ℚ) ≤ 1 := by exact_mod_cast uRegular
      linarith [uArmLe uk]
    exact su (around_distinct G c proper xs xu
      ((saddle_root_color P r c proper saddle).trans (repaired_color P r c proper sourceRep).symm))
  change ∃ (t : Face G) (b y : Fin n), Inward P r s t b y ∧
    level P r b = k ∧ level P r y = k ∧
    (∀ v, level P r v = k →
      aArm v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0)) ∧ x ∉ s.val
  rcases rep.aBands k with fixed|⟨q,t,b,y,mv,bk,yk,values⟩
  · have same {g : Face G} (hg : height P r (corner g) = 6*k) :
        occupancyQ P aArm g = arity P r g := by
      rw [←initial_occ P r g]
      apply occupancy_congr_on P
      intro v vg
      rcases eq_or_lt_of_le (level_at_face P r vg hg).1 with e|lt
      · exact fixed v e
      · exact rep.aLow v lt
    have off := notX (fun uk => (same (uH.trans (congrArg (fun v : ℕ => 6*v) uk))).le)
    rw [final,anchor_occupancy,if_neg off,preOcc sH,sourceS,same sH,arityS] at atS
    norm_num at atS
  · have next {g : Face G} (hg : height P r (corner g) = 6*k) :
        occupancyQ P aArm g = arity P r g - if g = q then 1 else 0 := by
      have eq : occupancyQ P aArm g = occupancyQ P (inwardPotential (initial P r) b y) g := by
        apply occupancy_congr_on P
        intro v vg
        have lv := (level_at_face P r vg hg).1
        rcases eq_or_lt_of_le lv with e|lt
        · simpa only [inwardPotential] using values v e
        · have nb : v ≠ b := fun e => (not_lt_of_ge bk.ge) (e ▸ lt)
          have ny : v ≠ y := fun e => (not_lt_of_ge yk.ge) (e ▸ lt)
          simp [inwardPotential,nb,ny,rep.aLow v lt]
      have qH : height P r (corner q) = 6*k := by
        have qm := height_mod P r (corner q)
        simp only [phase] at qm
        have actualBand := (mv.band P r).1
        omega
      have gt : g ≠ t := by intro e; have rise := mv.rise; rw [←e,hg,qH] at rise; omega
      rw [eq,mv.transfers P r,initial_occ,if_neg gt,add_zero]
    have off := notX (fun uk => by
      rw [next (uH.trans (congrArg (fun v : ℕ => 6*v) uk))]
      split_ifs <;> linarith)
    rw [final,anchor_occupancy,if_neg off,preOcc sH,sourceS,next sH] at atS
    by_cases eq : s = q
    · exact ⟨t,b,y,eq.symm ▸ mv,bk,yk,values,off⟩
    · simp [eq] at atS

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.inward_nonroot_below_integer

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.first_integer_rhombus
