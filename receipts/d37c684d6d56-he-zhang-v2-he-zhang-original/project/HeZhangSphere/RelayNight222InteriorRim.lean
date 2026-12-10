import HeZhangSphere.Takeover222RelayBuildClosure
import HeZhangSphere.Branch330MainPathFullLevel
import HeZhangSphere.Branch330FractionalBondsRim

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private two_next_ears from HeZhangSphere.Split222RelayBelowInterior
open private highShore_eq from HeZhangSphere.ParallelLevelCountsShort

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
variable (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)

include part ac bc cc qa qb qc ra sq none in
/-- Both shores of a positive original threshold below both actual
fractional saddles are connected on the primal graph. -/
theorem relay_night_full_threshold_connected {u v w : Fin n} {p t : Face G}
    (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {h : ℕ} (pos : 0 < h) (early : h ≤ min (level P r u) (level P r v)) :
    let R := highShore P r (fun g : Face G => decide (6*h ≤ height P r (corner g))) (h-1)
    (shoreGraph G R).Preconnected ∧ (shoreGraph G (fun x => !R x)).Preconnected := by
  classical
  let S (g : Face G) := decide (6*h ≤ height P r (corner g))
  let R := highShore P r S (h-1)
  change (shoreGraph G R).Preconnected ∧ (shoreGraph G (fun x => !R x)).Preconnected
  have cut := full_level_boundary P r h pos
  refine ⟨?_,old_high_complement_connected P r cut⟩
  intro a b
  have mask : R = (fun y => decide (h ≤ level P r y)) := highShore_eq P r pos
  have mem {x : Fin n} (hx : R x = true) : h ≤ level P r x := by
    rw [mask] at hx
    exact of_decide_eq_true hx
  have centerAbove {x : Fin n} (hx : h ≤ level P r x) : 6*h < height P r (center x) := by
    have rem := height_mod P r (center x)
    unfold level at hx
    cases col : P.part x <;> simp [phase,col] at rem <;> omega
  have beforeB := centerAbove (early.trans (min_le_left _ _))
  have beforeC := centerAbove (early.trans (min_le_right _ _))
  have range := mixed_high_region_below P r part ac bc cc qa qb qc ra sq none pb tc first second
    beforeB beforeC (centerAbove (mem a.property)) (centerAbove (mem b.property))
  have stays {g : Face G} (hg : 6*h < height P r (corner g)) (x : Fin n) (xg : x ∈ g.val) :
      6*h < height P r (center x) := by
    have rad := height_of_radius P r xg
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  have path := center_projection range (fun g hgt x xg => stays (g := g) hgt x xg)
  have on {x : Fin n} (hx : 6*h < height P r (center x)) : R x = true := by
    rw [mask]
    apply decide_eq_true
    unfold level
    omega
  have lift {z : Fin n} (walk : PrimalPath (G := G) (fun x => 6*h < height P r (center x)) a z)
      (hz : R z = true) : (shoreGraph G R).Reachable a ⟨z,hz⟩ := by
    induction walk with
    | refl => exact .refl _
    | @tail x y walk last ih =>
      exact (ih (on last.2.1)).trans
        (show (shoreGraph G R).Adj ⟨x,on last.2.1⟩ ⟨y,hz⟩ from last.1).reachable
  exact lift path b.property

include part ac bc cc qa qb qc ra sq none in
/-- The two old ears above a strictly lower omission determine an
actual three-edge arc on its connected nine-edge original rim. -/
theorem GuardedRelayResidual.interior_nine_rim_arc
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (interior : cut.bond.firstLayer+1 < min (level P r u) (level P r v)) :
    let k := cut.bond.firstLayer
    let S (g : Face G) := decide (6*(k+1) ≤ height P r (corner g))
    let R := highShore P r S k
    ∃ (o o' b b' x y : Fin n) (a a' d d' : Face G),
      o ≠ o' ∧ x ≠ y ∧ Arm P r o k a b ∧ Arm P r o' k a' b' ∧
      Arrival P r a b d x ∧ Arrival P r a' b' d' y ∧
      (lowWhites P r S k) = {x,y} ∧ boundaryLength (G := G) R = 9 ∧
      (shoreGraph G R).Preconnected ∧ OldThreeGateArc R d d' := by
  classical
  dsimp only
  let k := cut.bond.firstLayer
  let S (g : Face G) := decide (6*(k+1) ≤ height P r (corner g))
  let R := highShore P r S k
  have early : k < min (level P r u) (level P r v) := by omega
  obtain ⟨_,above,pure⟩ := (cut.lowerShore early).resolve_right (fun ⟨eq,_⟩ => by omega)
  obtain ⟨width,_,_,_⟩ := lower_relay_interior_nine_residual P r part ac bc cc qa qb qc
    ra sq none sep noThree diff pb tc first second cut.bond interior above pure
  have pred : k+1-1 = k := by omega
  have rootS : S r = false := by simp [S,root_height]
  have old : BoundaryAt S (level P r) k := by
    simpa only [pred] using full_level_boundary P r (k+1) (by omega)
  have mask : R = fun x => decide (k+1 ≤ level P r x) := by
    simpa only [pred] using highShore_eq P r (h := k+1) (by omega)
  have nine : boundaryLength (G := G) R = 9 := mask.symm ▸ width
  have sides : (shoreGraph G R).Preconnected ∧ (shoreGraph G (fun x => !R x)).Preconnected := by
    simpa only [pred] using relay_night_full_threshold_connected P r part ac bc cc qa qb qc
      ra sq none pb tc first second (h := k+1) (by omega) (by omega)
  have ears : 2 ≤ (lowWhites P r S k).card := by
    have fullEar := two_next_ears P r part ac bc cc qa qb qc ra sq none diff pb tc first second interior
    have sub : fullEars P r (k+1) ⊆ lowWhites P r S k := by
      intro x hx
      have h := (mem_fullEars P r).mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_,?_⟩
      · have ht := h.2.1
        unfold level
        omega
      · rw [rootS]
        intro g xg
        exact decide_eq_true ((h.2.2 g xg).ge)
    exact fullEar.trans (Finset.card_le_card sub)
  have earCount : (lowWhites P r S k).card = 2 := by
    have bound := lowWhites_card P r sq old
    omega
  obtain ⟨x,y,xy,all⟩ := Finset.card_eq_two.mp earCount
  have xm : x ∈ lowWhites P r S k := by rw [all]; simp
  have ym : y ∈ lowWhites P r S k := by rw [all]; simp
  obtain ⟨o,a,d,b,ax,dx,sideD⟩ := fractional_old_ear_arrival P r sq old xm ym xy
  obtain ⟨o',a',d',b',ay,dy,sideD'⟩ := fractional_old_ear_arrival P r sq old ym xm xy.symm
  have distinct : o ≠ o' := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := ax.deterministic P r ay
    exact xy (next_white_unique (ax.fan P r).2.1 dx.across dy.across dx.leftOld dy.leftOld)
  have regular (g : Face G) : arity P r g < 2 := by
    by_contra! tooMany
    have hg : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,tooMany⟩
    simp [none] at hg
  refine ⟨o,o',b,b',x,y,a,a',d,d',distinct,xy,ax,ay,dx,dy,all,nine,sides.1,?_⟩
  exact fractional_nine_rim_short_arc P r old regular nine sides.1 (ax.fan P r) dx
    (Branch411.doubleCut_arm_height P r ax) sideD (ay.fan P r) dy
    (Branch411.doubleCut_arm_height P r ay) sideD' xy

#print axioms relay_night_full_threshold_connected
#print axioms GuardedRelayResidual.interior_nine_rim_arc

end HeZhang.FacialMap.Sphere.Branch222
