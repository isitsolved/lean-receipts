import HeZhangSphere.Branch411DoubleCutRollback
import HeZhangSphere.SixLevel

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem doubleCut_arm_height {base k p u} (a : Arm P r base k p u) :
    height P r (corner p) = 6*k := by
  induction a with
  | start => simp [root_height]
  | step _ step _ ih => have := step.unitRise; omega

private theorem doubleCut_arrival_of_follows {p q : Face G} {u b : Fin n}
    (fan : Fan P r q b) (step : Follows P r p u q b) : ∃ z, Arrival P r p u q z := by
  obtain ⟨z,zq,uz,zp,uq,wz,lo,_⟩ := step.witness
  refine ⟨z,⟨⟨zq,wz,lo,?_⟩,uz,zp,uq,step.unitRise⟩⟩
  intro v touch
  have bv : P.part v = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) touch),wz]
  exact fan_black_high P r fan v (touch_ends touch).2 bv

/-- A continuing fan has only one low white tip, and the arrival through
that tip has a unique preceding black fan. -/
theorem doubleCut_previous_fan_unique {a b q : Face G} {u v x z w : Fin n}
    (fan : Fan P r q x) (fa : Fan P r a u) (fb : Fan P r b v)
    (az : Arrival P r a u q z) (bw : Arrival P r b v q w) : a = b ∧ u = v := by
  have none : lows P r q false = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy => by
    obtain ⟨yq,by',h⟩ : y ∈ q.val ∧ P.part y = false ∧ height P r (center y) < height P r (corner q) := by
      simpa [lows,below,and_assoc] using hy
    exact not_lt_of_ge (fan_black_high P r fan y yq by').le h)
  have zMem : z ∈ lows P r q true := by simp [lows,below,az.wedge.1,az.wedge.2.1,az.wedge.2.2.1]
  have wMem : w ∈ lows P r q true := by simp [lows,below,bw.wedge.1,bw.wedge.2.1,bw.wedge.2.2.1]
  have small : arity P r q ≤ 1 := by
    apply le_of_not_gt
    intro large
    exact saddle_ends_arm P r (by omega) x fan
  have zw : z = w := by
    apply Classical.byContradiction
    intro ne
    have cap := packing_length [z,w] (lows P r q true) (by simp [ne]) (by simp [zMem,wMem])
    simp [arity,none] at small
    simp at cap
    omega
  subst w
  have levels := arrival_levels P r fa az
  have next := arrival_levels P r fb bw
  have uv : u = v := by
    apply Classical.byContradiction
    intro ne
    have hv := levels.2.2.2 v (G.symmetric _ _ bw.across) (Ne.symm ne)
    have rises := az.unitRise
    have rises' := bw.unitRise
    omega
  subst v
  have ab : a = b := by
    apply Classical.byContradiction
    intro ne
    have up := fa.2.2 b fb.2.1 (Ne.symm ne)
    have ha := az.unitRise
    have hb := bw.unitRise
    omega
  exact ⟨ab,rfl⟩

/-- Branches that reach the same regular fan at one band have the same
source black center. -/
theorem doubleCut_arm_origin_unique {a b k p u} (left : Arm P r a k p u)
    (right : Arm P r b k p u) : a = b := by
  induction left with
  | start _ => cases right; rfl
  | step prev step fan ih =>
    cases right with
    | step prior nxt _ =>
      obtain ⟨z,arr⟩ := doubleCut_arrival_of_follows P r fan step
      obtain ⟨w,last⟩ := doubleCut_arrival_of_follows P r fan nxt
      obtain ⟨rfl,rfl⟩ := doubleCut_previous_fan_unique P r fan (prev.fan P r) (prior.fan P r) arr last
      exact ih prior

theorem doubleCut_same_ear {a b : Fin n} {k : ℕ} {p q g t : Face G} {u v z w : Fin n}
    (first : Arm P r a k p u) (second : Arm P r b k q v)
    (arr : Arrival P r p u g z) (last : Arrival P r q v t w) (same : z = w) : a = b := by
  subst w
  have l := arrival_levels P r (first.fan P r) arr
  have m := arrival_levels P r (second.fan P r) last
  have hu := doubleCut_arm_height P r first
  have hv := doubleCut_arm_height P r second
  have uv : u = v := by
    apply Classical.byContradiction
    intro ne
    have := l.2.2.2 v (G.symmetric _ _ last.across) (Ne.symm ne)
    omega
  subst v
  have pq : p = q := by
    apply Classical.byContradiction
    intro ne
    have := (first.fan P r).2.2 q (second.fan P r).2.1 (Ne.symm ne)
    omega
  subst q
  exact doubleCut_arm_origin_unique P r first second

private theorem doubleCut_arrival_side {s h} (cut : BoundaryAt s (level P r) h)
    {a k p q u z} (arm : Arm P r a k p u) (arr : Arrival P r p u q z) (higher : h < k) : s p = s q := by
  have hlev := arrival_levels P r (arm.fan P r) arr
  have band := doubleCut_arm_height P r arm
  have hu : level P r u ≠ h := by omega
  have hz : level P r z ≠ h := by omega
  obtain ⟨g,_,_,ug,zg,_⟩ := edge_faces arr.across
  exact (strict_off_level cut hu (arm.fan P r).2.1 g ug).symm.trans
    (strict_off_level cut hz arr.wedge.1 g zg)

private theorem doubleCut_arm_ear {s h} (cut : BoundaryAt s (level P r) h)
    {a k p u} (arm : Arm P r a k p u) (higher : h < k) :
    ∃ b g v z, Arm P r a h b v ∧ Arrival P r b v g z ∧ s g = s p := by
  induction arm with
  | start => omega
  | @step k p u q w prev step fan ih =>
    obtain ⟨z,arr⟩ := doubleCut_arrival_of_follows P r fan step
    by_cases eq : h = k
    · subst k; exact ⟨p,q,u,z,prev,arr,rfl⟩
    have lt : h < k := by omega
    obtain ⟨b,g,v,w,trace,arrival,side⟩ := ih lt
    exact ⟨b,g,v,w,trace,arrival,side.trans (doubleCut_arrival_side P r cut prev arr lt)⟩

/-- At every band strictly below the terminal face, the actual low ear
of the source ray is on the same side as that terminal face. -/
theorem doubleCut_terminal_ear {s h} (cut : BoundaryAt s (level P r) h)
    {base q z} (ends : ArmEnds P r base q z) (lower : 6*h < height P r (corner q)) :
    ∃ p g u w, Arm P r base h p u ∧ Arrival P r p u g w ∧ s g = s q := by
  obtain ⟨k,p,u,arm,arr,_⟩ := ends
  have hk := doubleCut_arm_height P r arm
  have ht := arr.unitRise
  by_cases eq : h = k
  · subst k; exact ⟨p,q,u,z,arm,arr,rfl⟩
  have lt : h < k := by omega
  obtain ⟨b,g,v,w,trace,arrival,side⟩ := doubleCut_arm_ear P r cut arm lt
  exact ⟨b,g,v,w,trace,arrival,side.trans (doubleCut_arrival_side P r cut arm arr lt)⟩

private theorem doubleCut_ear_is_pure {s h} (cut : BoundaryAt s (level P r) h)
    {base p g u w} (arm : Arm P r base h p u) (arr : Arrival P r p u g w) :
    Strict s (s g) w := by
  intro q wq
  obtain ⟨v,tg,tq⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property)
    (List.mem_toFinset.mp q.property) arr.wedge.1 wq
  have vu : v ≠ u := fun eq => arr.leftNew (eq ▸ (touch_ends tg).2)
  have lv := (arrival_levels P r (arm.fan P r) arr).2.2.2 v
    (touch_adj (List.mem_toFinset.mp g.property) tg) vu
  have hp := doubleCut_arm_height P r arm
  exact strict_off_level cut (by omega : level P r v ≠ h) (touch_ends tg).2 q (touch_ends tq).2

private theorem doubleCut_origins {a b : Fin n} (sq : r.val.length = 4)
    (aa : a ∈ r.val) (ab : P.part a = false) (bb : b ∈ r.val) (bc : P.part b = false) (ne : a ≠ b)
    {k p u d} (arm : Arm P r d k p u) : d = a ∨ d = b := by
  let roots := r.val.filter (fun v => !P.part v)
  have len : roots.length = 2 := by
    have tot := (List.filter_append_perm P.part r.val).length_eq
    have wh := face_whites P r
    simp only [List.length_append] at tot
    unfold roots
    omega
  have fan := arm.base_fan P r
  apply Classical.byContradiction
  intro no
  have da : d ≠ a := fun eq => no (Or.inl eq)
  have db : d ≠ b := fun eq => no (Or.inr eq)
  have cap := packing_length [a,b,d] roots (by simp [ne,da.symm,db.symm])
    (by simp [roots,aa,ab,bb,bc,fan.1,fan.2.1])
  simp [len] at cap

/-- Below a double terminal, a rollback of a missed rhombus cut produces
two distinct old pure ears. One surviving ordinary ear pins down the
side of the terminal and hence of both rays. -/
theorem doubleCut_rollback_ears {k t f} (rep : Repaired P r k t f) (sq : r.val.length = 4)
    {w₀ w₁ : Fin n} (saddle : 2 ≤ arity P r t) (one : LowWedge P r t w₀)
    (two : LowWedge P r t w₁) (diff : w₀ ≠ w₁) {s j}
    (cut : MissedLevel (G := G) f j s) (lower : 6*(j+1) < height P r (corner t))
    (substantial : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)))
    (zero : charge P s (!s r) = 0) {q : Face G}
    (qh : height P r (corner q) ≤ 6*(j+1)) (sq' : s q = !s r) :
    let S := restoreRoot r s q
    S t = !S r ∧ (lowWhites P r S (j+1)).card = 2 := by
  classical
  let h := j+1
  let S := restoreRoot r s q
  obtain ⟨bound,_⟩ := rep.rollback_exception P r cut qh sq'
  have many := rep.width_by_ears P r j s cut zero
  have large : 0 < (ordinaryEars P r s h).card := by
    change 6 ≤ boundaryLength (G := G) (highShore P r s h) at substantial
    change boundaryLength (G := G) (highShore P r s h) ≤ 3*((ordinaryEars P r s h).card+1) at many
    omega
  obtain ⟨w,wm⟩ := Finset.card_pos.mp large
  obtain ⟨pure',exposed⟩ := Finset.mem_filter.mp wm
  have pure : Strict s (!s r) w := (Finset.mem_filter.mp pure').2.1
  have no : w ∉ q.val := fun m => (not_lt_of_ge qh) (exposed q m)
  have keep : Strict S (!S r) w := by
    intro g wg
    have ne : g ≠ q := fun e => no (e ▸ wg)
    simpa [S,restoreRoot,ne] using pure g wg
  obtain ⟨p,u,fan,ph,wu,wp⟩ := ordinary_ear_fan P r wm
  obtain ⟨base,l,arm,hh⟩ := every_fan_on_arm P r fan
  have hl : l = h := by omega
  subst l
  obtain ⟨a,aa,ab,first⟩ := saddle_wedge_on_terminal_arm P r saddle one
  obtain ⟨b,bb,bc,second⟩ := saddle_wedge_on_terminal_arm P r saddle two
  have ne : a ≠ b := by
    intro eq; subst b
    exact diff (terminal_unique P r first second).2
  obtain ⟨p₀,g₀,u₀,z₀,left,arr,oldLeft⟩ := doubleCut_terminal_ear P r bound first lower
  obtain ⟨p₁,g₁,u₁,z₁,right,last,oldRight⟩ := doubleCut_terminal_ear P r bound second lower
  have side : S t = !S r := by
    rcases doubleCut_origins P r sq aa ab bb bc ne arm with eq|eq
    · subst base
      obtain ⟨rfl,rfl⟩ := arm.deterministic P r left
      have wz := next_white_unique fan.2.1 wu arr.across wp arr.leftOld
      exact oldLeft.symm.trans (keep g₀ (wz ▸ arr.wedge.1))
    · subst base
      obtain ⟨rfl,rfl⟩ := arm.deterministic P r right
      have wz := next_white_unique fan.2.1 wu last.across wp last.leftOld
      exact oldRight.symm.trans (keep g₁ (wz ▸ last.wedge.1))
  have here {d p g v z} (trace : Arm P r d h p v) (visit : Arrival P r p v g z)
      (agree : S g = S t) : z ∈ lowWhites P r S h := by
    have hp := doubleCut_arm_height P r trace
    have lev := (arrival_levels P r (trace.fan P r) visit).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,visit.wedge.2.1,by omega,
      (agree.trans side) ▸ doubleCut_ear_is_pure P r bound trace visit⟩
  have distinct : z₀ ≠ z₁ := fun e => ne (doubleCut_same_ear P r left right arr last e)
  have count := Finset.one_lt_card.mpr ⟨z₀,here left arr oldLeft,z₁,here right last oldRight,distinct⟩
  have cap := lowWhites_card P r sq bound
  change (lowWhites P r S h).card ≤ 2 at cap
  change S t = !S r ∧ (lowWhites P r S h).card = 2
  exact ⟨side,by omega⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_rollback_ears
