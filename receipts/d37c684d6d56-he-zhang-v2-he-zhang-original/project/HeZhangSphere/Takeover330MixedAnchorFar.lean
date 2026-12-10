import HeZhangSphere.Takeover330MixedAnchorRoot

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private sum_map_le_strict from HeZhangSphere.Split330MixedBelowRegularGate
open private side_load from HeZhangSphere.Branch222Toggle
open private repaired_color occupancy_congr_on level_at_face from HeZhangSphere.Branch330MixedRecorded
open private proper_color_eq_iff from HeZhangSphere.Branch330MixedRecorded
open private ray_low_from_strict root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem terminal_low_white_changed
    {u : Face G} {m : ℕ} {f : Fin n → ℚ} (ray : Branch411.Repaired P r m u f)
    (ur : u ≠ r) :
    ∃ w ∈ lows P r u true, f w ≠ initial P r w := by
  classical
  cases ray with
  | root => exact (ur rfl).elim
  | @extend j a b u w old prev fan arr =>
    have band := (Branch411.arrival_levels P r fan arr).2.1
    have unchanged := (prev.invariants P r).2.1 w band.ge
    have bw : b ≠ w := unequal G (dartOf G arr.across)
    refine ⟨w,?_,?_⟩
    · simp [lows,below,arr.wedge.1,arr.wedge.2.1,arr.wedge.2.2.1]
    · simp [rhombusPotential,bw.symm,unchanged,Branch411.initial,initial]

/-- The integer arm fixes every vertex of the fractional source
terminal. A lowered white there would have to be the same low white
already raised by the source ray. Any remaining change would strictly
decrease the terminal's occupancy. -/
theorem MixedRepairs.integer_arm_fixes_terminal
    {s u : Face G} {x : Fin n} {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (sq : r.val.length = 4)
    (ur : u ≠ r) (uRegular : arity P r u ≤ 1)
    (cap : (lows P r u true).length ≤ 1)
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (sUnit : occupancyQ P F s = 1) (uUnit : occupancyQ P F u = 1)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    ∀ v ∈ u.val, h v = initial P r v := by
  classical
  let U := height P r (corner u)/6
  have uHeight : height P r (corner u) = 6*U := by
    have mod := height_mod P r (corner u)
    simp [phase] at mod
    dsimp [U]
    omega
  have uLevel {v : Fin n} (vu : v ∈ u.val) : level P r v ≤ U := (level_at_face P r vu uHeight).1
  by_cases late : U < height P r (corner s)/6
  · exact fun v vu => rep.aLow v ((uLevel vu).trans_lt late)
  obtain ⟨t,b,y,first,bk,yk,values,_⟩ := rep.first_integer_rhombus P r c proper sq saddle
    uRegular ur (le_of_not_gt late) anchor join sUnit uUnit.ge
  obtain ⟨d,A,B,pd,_,hUses,zUses⟩ := rep.armColors
  obtain ⟨m,ray⟩ := rep.source
  have uRoot := repaired_color P r d pd ray
  have sRoot := saddle_root_color P r d pd saddle
  have bw : b ≠ y := unequal G (dartOf G first.across)
  have hb : h b ≠ initial P r b := by rw [values b bk]; simp [bw]
  have sColor : d s = A := Branch222.color_exclusive P r d pd
    ⟨s,t,b,y,first,rfl,.inl rfl⟩ (hUses b hb)
  have uColor : d u = A := uRoot.trans (sRoot.symm.trans sColor)
  obtain ⟨z',zLow,zMoved⟩ := terminal_low_white_changed P r ray ur
  have fixedWhite {v : Fin n} (vu : v ∈ u.val) (white : P.part v = true) :
      h v = initial P r v := by
    by_contra changed
    obtain ⟨a,t,p,w,mv,col,eq|eq⟩ := hUses v changed
    · simp [eq,mv.start.black] at white
    subst w
    have tu : t = u := around_distinct G d pd mv.target vu
      ((mv.same_color P r d pd).symm.trans (col.trans uColor.symm))
    subst t
    have low : v ∈ lows P r u true := by simp [lows,below,mv.target,mv.white,mv.whiteLow]
    have vz : v = z' := by
      by_contra ne
      have count := packing_length [v,z'] (lows P r u true) (by simp [ne]) (by simp [low,zLow])
      simp at count
      omega
    exact zMoved (vz ▸ (mixed_vertex_disjoint P r ray rep.aBands v).resolve_right changed)
  have uArity : arity P r u = 1 := by
    have mass := side_load P f u
    have nonnegative : 0 ≤ ∑ e : Edge G, if u ∈ sides e then load P f e else 0 := by
      apply Finset.sum_nonneg
      intro e _
      split_ifs
      · rcases (ray.invariants P r).2.2 e with eq|eq <;> simp [eq]
      · exact le_rfl
    rw [mass,Branch222.repaired_occupancy P r ray,if_neg ur,if_pos rfl] at nonnegative
    have low : (1 : ℚ) ≤ arity P r u := by linarith
    have low' : 1 ≤ arity P r u := by exact_mod_cast low
    omega
  have zOcc : occupancyQ P z u = arity P r u := by
    rw [←initial_occ P r u]
    exact occupancy_congr_on P (fun v vu => rep.bLow v (uLevel vu))
  have hOcc : occupancyQ P h u = arity P r u := by
    rw [join,Branch222.anchor_occupancy,if_pos xu,Branch222.combine_occupancy,
      Branch222.combine_occupancy,initial_occ,zOcc,Branch222.repaired_occupancy P r ray,
      if_neg ur,if_pos rfl] at uUnit
    rw [uArity] at uUnit ⊢
    norm_num at uUnit ⊢
    linarith only [uUnit]
  intro v vu
  apply Classical.byContradiction
  intro moved
  have col : P.part v = false := by
    cases col : P.part v
    · rfl
    · exact (moved (fixedWhite vu col)).elim
  have point (w : Fin n) (wu : w ∈ u.val) :
      signedValue P h w ≤ signedValue P (initial P r) w := by
    cases c : P.part w
    · rcases rep.aBands.range P r w with same|down
      · simp [signedValue,c,same]
      · simp [signedValue,c,down]
    · simp [signedValue,c,fixedWhite wu c]
  have down := (rep.aBands.range P r v).resolve_left moved
  have strict : signedValue P h v < signedValue P (initial P r) v := by
    simp [signedValue,col,down]
  have sum := sum_map_le_strict point vu strict
  change occupancyQ P h u < occupancyQ P (initial P r) u at sum
  rw [initial_occ,hOcc] at sum
  exact (lt_irrefl _ sum)

/-- Returning the fractional terminal to the root shore removes
the outward source ray. Both inward arms are retained; the strict
high set loses precisely the anchor if it was high. -/
theorem MixedRepairs.anchor_far_projected_rollback
    {s u : Face G} {x : Fin n} {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    (anchor : level P r x = height P r (corner u)/6) (pos : 0 < level P r x)
    (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (fixed : ∀ v ∈ u.val, h v = initial P r v)
    (occ : ∀ q, 0 < occupancyQ P F q)
    {d : Face G → Bool} (cut : MixedLevelCut F d (level P r x : ℚ)) (farX : Strict d (!d r) x) :
    let H := Branch222.combine (initial P r) h z
    let S := Branch411.restoreRoot r d u
    let k := level P r x
    MixedLevelCut H S (k : ℚ) ∧
      (∀ g : Face G, height P r (corner g) ≤ 6*k → g ≠ u → d g = d r) ∧
      (∀ g : Face G, S g = !S r → x ∉ g.val → ∃ v ∈ g.val, (k : ℚ) < H v ∧ Strict S (!S r) v) ∧
      ∀ v, ((k : ℚ) < H v ∧ Strict S (!S r) v) ↔
        (((k : ℚ) < F v ∧ Strict d (!d r) v) ∧ v ≠ x) := by
  classical
  let H := Branch222.combine (initial P r) h z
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
  have upper {v : Fin n} (vx : v ≠ x) (hi : k ≤ level P r v) : F v = H v := by
    simp [join,H,anchorPotential,Branch222.combine,vx,fHigh hi]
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
  let S := Branch411.restoreRoot r d u
  have sr : S r = d r := by simp [S,Branch411.restoreRoot]
  have su : S u = d r := by simp [S,Branch411.restoreRoot]
  have farU := farX u xu
  have notRoot : (!d r) ≠ d r := by cases hr : d r <;> simp [hr]
  obtain ⟨lowCorners,z',zu,zw,zl,zRoot,altered,blackRoot⟩ := root_below_ray_tip P r ray pos uH lowF
  have preRoot {v : Fin n} (lo : level P r v < k) (atK : f v = (k : ℚ)) :
      Strict S (d r) v := by
    have rough : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
      rcases ray.range P r v with a|a <;> unfold Branch411.initial at a <;> linarith
    have same : level P r v+1 = k := by
      have b : k ≤ level P r v+1 := by exact_mod_cast rough
      omega
    have change : f v ≠ initial P r v := by
      rw [atK,initial]
      exact (show (level P r v : ℚ) < k by exact_mod_cast lo).ne'
    intro g vg
    by_cases gu : g = u
    · exact gu.symm ▸ su
    change (if g = u then d r else d g) = d r
    rw [if_neg gu]
    cases co : P.part v
    · exact blackRoot v co same change g vg
    · exact zRoot g ((altered v co same change) ▸ vg) gu
  have fBound {v : Fin n} (lo : level P r v < k) : f v ≤ (k : ℚ) := by
    have bound : (level P r v : ℚ)+1 ≤ k := by
      exact_mod_cast (show level P r v+1 ≤ k by omega)
    rcases ray.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
  have uLevel {v : Fin n} (vu : v ∈ u.val) : level P r v ≤ k := (level_at_face P r vu uH).1
  have Fu {v : Fin n} (vu : v ∈ u.val) (vx : v ≠ x) : F v = f v := by
    have zFixed := rep.bLow v (by have := uLevel vu; omega)
    simp [join,anchorPotential,Branch222.combine,vx,zFixed,fixed v vu]
  have fuAt {v : Fin n} (vu : v ∈ u.val) : f v = (k : ℚ) := by
    apply le_antisymm
    · rcases eq_or_lt_of_le (uLevel vu) with eq|lo
      · simp [fHigh eq.ge,initial,eq]
      · exact fBound lo
    apply le_of_not_gt
    intro small
    exact notRoot (farU.symm.trans (lowF v small u vu))
  have HAt {v : Fin n} (vu : v ∈ u.val) (kEq : level P r v = k) : H v = (k : ℚ) := by
    have zFixed := rep.bLow v (by omega)
    simp [H,Branch222.combine,zFixed,fixed v vu,initial,kEq]
  have cutS : MixedLevelCut H S (k : ℚ) := by
    intro e diff
    have lm := side_contains (e := e) (show left G e ∈ sides e by simp [sides])
    have rm := side_contains (e := e) (show right G e ∈ sides e by simp [sides])
    have onU {v : Fin n} (vu : v ∈ u.val) (vl : v ∈ (left G e).val) (vr : v ∈ (right G e).val) :
        H v = (k : ℚ) := by
      rcases eq_or_lt_of_le (uLevel vu) with eq|lo
      · exact HAt vu eq
      · have root := preRoot lo (fuAt vu)
        exact (diff ((root _ vl).trans (root _ vr).symm)).elim
    by_cases el : left G e = u
    · exact ⟨onU (el ▸ lm.1) lm.1 rm.1,onU (el ▸ lm.2) lm.2 rm.2⟩
    by_cases er : right G e = u
    · exact ⟨onU (er ▸ rm.1) lm.1 rm.1,onU (er ▸ rm.2) lm.2 rm.2⟩
    have old : BondEdge d e := by simpa [BondEdge,S,Branch411.restoreRoot,el,er] using diff
    have offU {v : Fin n} (vl : v ∈ (left G e).val) (vr : v ∈ (right G e).val)
        (atK : F v = (k : ℚ)) : H v = (k : ℚ) := by
      have vx : v ≠ x := fun eq => old ((farX _ (eq ▸ vl)).trans (farX _ (eq ▸ vr)).symm)
      by_cases hi : k ≤ level P r v
      · exact (upper vx hi).symm.trans atK
      have lo := lt_of_not_ge hi
      have root := preRoot lo (le_antisymm (fBound lo) (atK ▸ lower vx lo))
      exact (diff ((root _ vl).trans (root _ vr).symm)).elim
    exact ⟨offU lm.1 rm.1 (cut e old).1,offU lm.2 rm.2 (cut e old).2⟩
  have HLe (v : Fin n) : H v ≤ (level P r v : ℚ) := by
    rcases rep.aBands.range P r v with a|a <;> rcases rep.bBands.range P r v with b|b <;>
      simp only [H,Branch222.combine,a,b,initial] <;> linarith
  have keep {v : Fin n} (off : v ∉ u.val) :
      Strict S (!S r) v ↔ Strict d (!d r) v := by
    constructor <;> intro pure g vg <;> simpa [S,Branch411.restoreRoot,show g ≠ u from fun eq => off (eq ▸ vg)]
      using pure g vg
  have region (v : Fin n) : ((k : ℚ) < H v ∧ Strict S (!S r) v) ↔
      (((k : ℚ) < F v ∧ Strict d (!d r) v) ∧ v ≠ x) := by
    constructor
    · rintro ⟨gt,pure⟩
      have lv : k < level P r v := by exact_mod_cast gt.trans_le (HLe v)
      have off : v ∉ u.val := fun mem => (not_le_of_gt lv) (uLevel mem)
      have vx : v ≠ x := fun e => off (e ▸ xu)
      exact ⟨⟨(upper vx lv.le).symm ▸ gt,keep off |>.mp pure⟩,vx⟩
    · rintro ⟨⟨gt,pure⟩,vx⟩
      have hi : k ≤ level P r v := le_of_not_gt
        (fun lo => not_lt_of_ge ((lower vx lo).trans (fBound lo)) gt)
      have gt' := (upper vx hi) ▸ gt
      have lv : k < level P r v := by exact_mod_cast gt'.trans_le (HLe v)
      have off : v ∉ u.val := fun mem => (not_le_of_gt lv) (uLevel mem)
      exact ⟨gt',keep off |>.mpr pure⟩
  refine ⟨cutS,lowCorners,?_,region⟩
  intro g sg xOff
  have gu : g ≠ u := by
    intro e
    have bad := e ▸ sg
    exact notRoot ((bad.trans (congrArg (fun b : Bool => !b) sr)).symm.trans su)
  have far : d g = !d r := by simpa [S,Branch411.restoreRoot,gu] using sg
  obtain ⟨v,vg,pure,notK⟩ := occupied_strict P cut g (occ g)
  have vx : v ≠ x := fun e => xOff (e ▸ vg)
  have hi : k ≤ level P r v := by
    apply le_of_not_gt
    intro lo
    have le := fBound lo
    by_cases atK : f v = (k : ℚ)
    · have move : f v ≠ initial P r v := by
        rw [atK,initial]
        exact (show (level P r v : ℚ) < k by exact_mod_cast lo).ne'
      have hf := (mixed_vertex_disjoint P r ray rep.aBands v).resolve_left move
      have hz := rep.bLow v (by omega)
      exact notK (by simp [join,anchorPotential,Branch222.combine,vx,hf,hz,atK])
    · exact notRoot (far.symm.trans (lowF v (lt_of_le_of_ne le atK) g vg))
  have lowH := (mixed_inward_low_shore P r rep.aBands rep.bBands rep.inwardDisjoint rfl cutS).1
  have gt : (k : ℚ) < H v := by
    apply lt_of_le_of_ne _ (fun e => notK ((upper vx hi).trans e.symm))
    apply le_of_not_gt
    intro below
    have clash := (lowH v below g vg).symm.trans sg
    change S r = !S r at clash
    cases co : S r <;> simp [co] at clash
  exact ⟨v,vg,gt,((region v).mpr ⟨⟨(upper vx hi).symm ▸ gt,far ▸ pure⟩,vx⟩).2⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.integer_arm_fixes_terminal
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_far_projected_rollback
