import HeZhangSphere.Parallel222DoubleHistory
import HeZhangSphere.Branch222RestoreBand
import HeZhangSphere.Branch411DoubleCutRollback
import HeZhangSphere.Branch222IntegerTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem join_le_descent {f h : Fin n → ℚ} (bands : Branch330.InwardBands P r h)
    (v : Fin n) : combine (initial P r) f h v ≤ f v := by
  have range := bands.range P r v
  unfold combine
  rcases range with e|e <;> linarith

private theorem join_eq_below {t : Face G} {f h : Fin n → ℚ}
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x) {v : Fin n}
    (lt : level P r v < height P r (corner t)/6) :
    combine (initial P r) f h v = f v := by simp [combine,below v lt]

/-- One full band below the inward track's start, the joined flat cut
is a flat cut of the downward repair, with the same covered high faces. -/
theorem joined_cut_below {q t : Face G} {k : ℕ} {f h : Fin n → ℚ}
    (rep : Branch411.Repaired P r k q f)
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x)
    (bands : Branch330.InwardBands P r h) {s : Face G → Bool} {K : ℕ}
    (gap : K+1 < height P r (corner t)/6)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧
      combine (initial P r) f h (dst G e) = (K : ℚ))
    (unit : ∀ g : Face G, occupancyQ P (combine (initial P r) f h) g = 1) :
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ)) ∧
    (0 < K → ∀ g : Face G, s g = !s r ↔
      ∃ v ∈ g.val, Branch411.repairedHigh r f s K v = true) := by
  classical
  let F := combine (initial P r) f h
  have far {v : Fin n} (high : height P r (corner t)/6 ≤ level P r v) : (K : ℚ) < F v := by
    have le : (K : ℚ)+2 ≤ level P r v := by exact_mod_cast (show K+2 ≤ level P r v by omega)
    have a := rep.range P r v
    have b := bands.range P r v
    change f v = (level P r v : ℚ) ∨ f v = (level P r v : ℚ)+1 at a
    change h v = (level P r v : ℚ) ∨ h v = (level P r v : ℚ)-1 at b
    change (K : ℚ) < f v + h v - (level P r v : ℚ)
    rcases a with a|a <;> rcases b with b|b <;> linarith
  have transfer {v : Fin n} (atK : F v = (K : ℚ)) : f v = (K : ℚ) := by
    have lt := lt_of_not_ge (fun hi => (far hi).ne atK.symm)
    exact (join_eq_below P r below (f := f) lt).symm.trans atK
  have cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ) :=
    fun e cross => ⟨transfer (flat e cross).1,transfer (flat e cross).2⟩
  refine ⟨cut,?_⟩
  cases K with
  | zero => omega
  | succ j =>
    have low := rep.low_shore P r j s (by simpa [Branch411.MissedLevel] using cut)
    intro _ g
    constructor
    · intro side
      obtain ⟨v,vg,pure,diff⟩ := Branch330.occupied_strict P flat g (by rw [unit]; norm_num)
      have notLow : ¬ F v < (j+1 : ℕ) := by
        intro fv
        have lowV : f v < (j : ℚ)+1 := by
          have lt := lt_of_not_ge (fun hi => (not_lt_of_ge (le_of_lt (far hi))) fv)
          change combine (initial P r) f h v < ↑(j+1) at fv
          rw [join_eq_below P r below lt, Nat.cast_succ] at fv
          exact fv
        have bad := (low v lowV g vg).symm.trans side
        cases br : s r <;> simp [br] at bad
      have hi : ((j+1 : ℕ) : ℚ) < F v := lt_of_le_of_ne (le_of_not_gt notLow) diff.symm
      exact ⟨v,vg,decide_eq_true ⟨hi.trans_le (join_le_descent P r bands v),side ▸ pure⟩⟩
    · exact fun ⟨v,vg,hv⟩ => (of_decide_eq_true hv).2 g vg

/-- In the gap between the two tracks, the stopped descending ray
excludes every balanced flat cut of the joined unit potential. -/
theorem no_joined_cut_between {q t : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    (rep : Branch411.Repaired P r k q f) (qs : 2 ≤ arity P r q) (sq : r.val.length = 4)
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x)
    (bands : Branch330.InwardBands P r h) {s : Face G → Bool}
    (lower : height P r (corner q)/6 < K) (upper : K+1 < height P r (corner t)/6)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧
      combine (initial P r) f h (dst G e) = (K : ℚ))
    (unit : ∀ g : Face G, occupancyQ P (combine (initial P r) f h) g = 1)
    (opp : ∃ g, s g = !s r) (zero : charge P s (!s r) = 0) : False := by
  classical
  obtain ⟨cut,faces⟩ := joined_cut_below P r rep below bands upper flat unit
  have old {v : Fin n} (atK : f v = (K : ℚ)) : level P r v = K := by
    rcases rep.range P r v with eq|eq
    · change f v = (level P r v : ℚ) at eq
      exact_mod_cast eq.symm.trans atK
    · change f v = (level P r v : ℚ)+1 at eq
      have lv : level P r v+1 = K := by exact_mod_cast eq.symm.trans atK
      have fixed := (rep.invariants P r).2.1 v (by omega)
      change f v = (level P r v : ℚ) at fixed
      linarith
  have original : BoundaryAt s (level P r) K := fun e cross =>
    ⟨old (cut e cross).1,old (cut e cross).2⟩
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r qs
  obtain ⟨base,baseMem,baseBlack,stop⟩ := saddle_wedge_on_terminal_arm P r qs wedge
  obtain ⟨g,side⟩ := opp
  obtain ⟨v,_,pure⟩ := (faces (by omega) g).mp side
  exact no_pure_after_stop P r stop baseMem baseBlack sq (by omega) original zero
    (of_decide_eq_true pure).2

/-- Above the last descending band, a joined missed level transfers
to the inward potential without changing the shores. -/
theorem joined_cut_above {q : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    (rep : Branch411.Repaired P r k q f) (bands : Branch330.InwardBands P r h)
    {s : Face G → Bool} (above : height P r (corner q)/6 < K)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧
      combine (initial P r) f h (dst G e) = (K : ℚ)) :
    ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      h (src G e) = (K : ℚ) ∧ h (dst G e) = (K : ℚ) := by
  have transfer {v : Fin n} (fv : combine (initial P r) f h v = (K : ℚ)) :
      h v = (K : ℚ) := by
    have high : height P r (corner q)/6 ≤ level P r v := by
      by_contra! lo
      have bound : (level P r v : ℚ)+1 < K := by
        exact_mod_cast (show level P r v+1 < K by omega)
      have range := rep.range P r v
      change f v = (level P r v : ℚ) ∨ f v = (level P r v : ℚ)+1 at range
      have le := join_le_descent P r (f := f) bands v
      rw [fv] at le
      rcases range with eq|eq <;> linarith
    have fixed := (rep.invariants P r).2.1 v high
    change f v = initial P r v at fixed
    simpa [combine,fixed] using fv
  exact fun e cross => ⟨transfer (flat e cross).1,transfer (flat e cross).2⟩

/-- Every joined value is a nonnegative integer if the inward
track starts at a nonroot band. -/
theorem joined_values_nat {q t : Face G} {k : ℕ} {f h : Fin n → ℚ}
    (rep : Branch411.Repaired P r k q f)
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x)
    (bands : Branch330.InwardBands P r h) (ts : 2 ≤ arity P r t) (v : Fin n) :
    ∃ K : ℕ, combine (initial P r) f h v = (K : ℚ) := by
  have tr : t ≠ r := by rintro rfl; simp [arity,lows,Fold.below,root_height] at ts
  obtain ⟨x,_,lo⟩ := lower_incident_center P r tr
  have mod := height_mod P r (corner t)
  simp only [phase] at mod
  have pos : 0 < height P r (corner t)/6 := by omega
  have fRange := rep.range P r v
  change f v = (level P r v : ℚ) ∨ f v = (level P r v : ℚ)+1 at fRange
  by_cases zero : level P r v = 0
  · rw [join_eq_below P r below (by omega : level P r v < height P r (corner t)/6)]
    rcases fRange with eq|eq
    · exact ⟨level P r v,eq⟩
    · exact ⟨level P r v+1,by simpa using eq⟩
  have hRange := bands.range P r v
  change h v = (level P r v : ℚ) ∨ h v = (level P r v : ℚ)-1 at hRange
  unfold combine initial
  rcases fRange with fe|fe <;> rcases hRange with he|he
  · exact ⟨level P r v,by rw [fe,he]; ring⟩
  · exact ⟨level P r v-1,by rw [fe,he,Nat.cast_sub (by omega : 1 ≤ level P r v)]; ring⟩
  · exact ⟨level P r v+1,by rw [fe,he,Nat.cast_succ]; ring⟩
  · exact ⟨level P r v,by rw [fe,he]; ring⟩

#print axioms joined_cut_below
#print axioms no_joined_cut_between
#print axioms joined_cut_above
#print axioms joined_values_nat
end HeZhang.FacialMap.Sphere.Branch222
