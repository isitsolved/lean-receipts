import HeZhangSphere.Split330IntegerHighCap
import HeZhangSphere.Branch330MainPathFullLevel

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private lowPure exposed from HeZhangSphere.Branch411Width
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
open scoped BigOperators

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

noncomputable def IntegerPeakPair.strict_B_shore {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (h : ℕ) (g : Face G) : Bool := by
  classical
  exact decide (6*h < height P r (corner g) ∧
    Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak))

theorem IntegerPeakPair.strict_B_shore_iff {t : Face G} (peaks : IntegerPeakPair P r t A B)
    {h : ℕ} {g : Face G} :
    peaks.strict_B_shore P r h g = true ↔
      6*h < height P r (corner g) ∧
      Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak) := by
  simp [IntegerPeakPair.strict_B_shore]

/-- The untruncated strict B cap has at least two units of negative
charge when the next complete layer is below the B peak. -/
theorem IntegerPeakPair.strict_B_shore_charge_le_neg_two
    {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) (integer : 2 ≤ arity P r t)
    {h : ℕ} (up : height P r (corner t) ≤ 6*h)
    (peak : 6*(h+2) ≤ height P r (corner peaks.bPeak)) :
    charge P (peaks.strict_B_shore P r h) true ≤ -2 := by
  classical
  let s := peaks.strict_B_shore P r h
  let D (z : Site G) := height P r (corner t) < height P r z
  let R (v : Fin n) := decide (h+1 ≤ level P r v ∧ Via D (center v) (corner peaks.bPeak))
  have root : s r = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have pos := ((peaks.strict_B_shore_iff P r).mp hit).1
    rw [root_height] at pos
    omega
  obtain ⟨a,b,ab,loA,loB,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
  have noEars := double_integer_ordinary_ears_empty P r sq integer ab loA loB s up
  have connect {v w : Fin n} (vPath : Via D (center v) (corner peaks.bPeak))
      (adj : w ∈ G.neighbors v) (wHi : D (center w)) :
      Via D (center w) (corner peaks.bPeak) :=
    ⟨wHi,(Relation.ReflTransGen.single ⟨Spoke.across (G.symmetric _ _ adj),wHi,vPath.1⟩).trans vPath.2⟩
  have strict (v : Fin n) : Strict s true v ↔ R v = true := by
    constructor
    · intro pure
      obtain ⟨L⟩ := link_exists (G := G) v
      have high (g : Face G) (vg : v ∈ g.val) : 6*h < height P r (corner g) :=
        ((peaks.strict_B_shore_iff P r).mp (pure g vg)).1
      have vPath := peaks.rim_in_B_component P r
        ((peaks.strict_B_shore_iff P r).mp (pure _ (L.incident 0))).2 (L.incident 0)
      refine decide_eq_true ⟨?_,vPath⟩
      by_contra! low
      cases col : P.part v
      · obtain ⟨g,vg,gh⟩ := black_has_low_corner P r col
        have f := high g vg
        have gm := height_mod P r (corner g)
        simp [phase] at gm
        unfold level at low
        omega
      · have ear : v ∈ Branch411.ordinaryEars P r s h := by
          unfold Branch411.ordinaryEars
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,by simpa [root] using pure,by omega,col⟩,high⟩
        simp [noEars] at ear
    · intro hv g vg
      obtain ⟨lev,vPath⟩ := of_decide_eq_true hv
      have rad := height_of_radius P r vg
      have gh : 6*h < height P r (corner g) := by
        unfold level at lev
        cases color : P.part v <;> simp [phase,color] at rad <;> omega
      have gHi : D (corner g) := up.trans_lt gh
      exact (peaks.strict_B_shore_iff P r).mpr ⟨gh,gHi,
        (Relation.ReflTransGen.single ⟨Spoke.out vg,gHi,vPath.1⟩).trans vPath.2⟩
  have mass := component_mass P r (h+1) R
    (fun v hv => (of_decide_eq_true hv).1) (fun v w hv adj hw => by
      have wHi : D (center w) := by change height P r (corner t) < _; unfold level at hw; omega
      exact decide_eq_true ⟨hw,connect (of_decide_eq_true hv).2 adj wHi⟩)
  have count : -3 * charge P s true = (boundaryLength (G := G) R : ℤ) := by
    rw [←mass]
    unfold charge
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : Strict s true v
    · cases col : P.part v <;> simp [spin,hv,(strict v).mp hv,col]
    · have off : R v = false := Bool.eq_false_iff.mpr (fun h => hv ((strict v).mpr h))
      simp [hv,off]
  have peakIn (v : Fin n) (vp : v ∈ peaks.bPeak.val) : R v = true := by
    have atPeak : Via D (corner peaks.bPeak) (corner peaks.bPeak) := ⟨peaks.bAbove,.refl⟩
    have rad := height_of_radius P r vp
    have lev : h+1 ≤ level P r v := by
      unfold level
      cases col : P.part v <;> simp [phase,col] at rad <;> omega
    exact decide_eq_true ⟨lev,peaks.rim_in_B_component P r atPeak vp⟩
  have rootOut (v : Fin n) (vr : v ∈ r.val) : R v = false :=
    Bool.eq_false_iff.mpr (fun hv => Bool.false_ne_true (root.symm.trans ((strict v).mpr hv r vr)))
  obtain ⟨x,xp⟩ := List.exists_mem_of_length_pos (l := peaks.bPeak.val)
    (by have size := (G.facial _ (List.mem_toFinset.mp peaks.bPeak.property)).2; omega)
  obtain ⟨z,zr⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨i,j,ij,pi,pj⟩ := two_neighbors (List.mem_toFinset.mp peaks.bPeak.property) xp
  obtain ⟨k,l,kl,rk,rl⟩ := two_neighbors (List.mem_toFinset.mp r.property) zr
  have shore : largeShore R := ⟨i,j,peakIn i (touch_ends pi).2,peakIn j (touch_ends pj).2,ij⟩
  have other : largeShore (fun v => !R v) :=
    ⟨k,l,by simp [rootOut k (touch_ends rk).2],by simp [rootOut l (touch_ends rl).2],kl⟩
  have pos : 0 < boundaryLength (G := G) R := by
    have path := G.connected [] (by simp) x z (by simp) (by simp)
    have cross : ∃ a b : Fin n, b ∈ G.neighbors a ∧ R a = true ∧ R b = false := by
      apply Classical.byContradiction
      intro no
      push_neg at no
      have propagate {v : Fin n} (walk : Reach (fun a b : Fin n => b ∈ G.neighbors a) [] x v) :
          R v = true := by
        induction walk with
        | start _ => exact peakIn x xp
        | step _ adj _ ih =>
          cases eq : R _
          · exact (no _ _ adj ih eq).elim
          · rfl
      exact Bool.false_ne_true ((rootOut z zr).symm.trans (propagate path))
    obtain ⟨a,b,adj,ha,hb⟩ := cross
    unfold boundaryLength
    exact Finset.card_pos.mpr ⟨dartOf G adj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simp [dartOf,ha,hb]⟩⟩
  have n3 : boundaryLength (G := G) R ≠ 3 := fun eq =>
    no_three_of_330 part ac bc cc qa qb qc ⟨R,eq,shore,other⟩
  change charge P s true ≤ -2
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.strict_B_shore_charge_le_neg_two
