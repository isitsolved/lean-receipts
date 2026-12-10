import HeZhangSphere.Takeover222CompleteInterior
import HeZhangSphere.RelayNight222FirstLayer

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem no_center_critical_of_two_saddles (sq : r.val.length = 4)
    {q t : Face G} (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) :
    ∀ x, ¬Critical P r (center x) := by
  classical
  intro x crit
  let S : Finset (Site G) := {corner q,corner t,center x}
  have ne : corner q ≠ corner t := fun eq => qt (Site.corner.inj eq)
  have all (u : Site G) (hu : u ∈ S) : Critical P r u := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption
  have bound := joint_budget P r sq all
  simp [S,ne] at bound

theorem square_core_no_first_flat_black {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) (sep : ¬Disk.AdjacentSquares G) :
    flatBlackTriangles P r 1 = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro x hx
  rcases relay_night_flat_black_wedge_or_critical P r hx with crit|⟨g,height',wedge⟩
  · exact no_center_critical_of_two_saddles P r sq qt qs ts x crit
  have gr : g ≠ r := by intro eq; rw [eq,root_height] at height'; omega
  have gq : g ≠ q := by intro eq; rw [eq,d.heightQ] at height'; have := d.positive; omega
  have gt : g ≠ t := by intro eq; rw [eq,d.heightT] at height'; have := d.positive; omega
  have gp : g ≠ d.peak := by
    intro eq
    have rise := d.moveQ.rise
    rw [eq] at height'
    rw [height',d.heightQ] at rise
    omega
  have reg := square_core_old_arity P r part ac bc cc qa qb qc ra sq qt qs ts d g gr gp gq gt
  exact sep (regular_first_high_wedge_adjacent P r (by omega) reg wedge sq)

/-- A lower omission cannot have its first crossing in the first
positive old layer. -/
theorem square_core_no_first_lower_bond {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) (sep : ¬Disk.AdjacentSquares G)
    (negative : charge P (fun g : Face G => decide (6*2 ≤ height P r (corner g))) true = -1) :
    False := by
  have flat := square_core_no_first_flat_black P r part ac bc cc qa qb qc ra sq qt qs ts d sep
  have step := full_level_mass_step_with_peaks P r 1
  rw [negative,full_level_first_charge_zero,flat,Finset.card_empty,ParallelLevelCounts.fullEars_card_one P r sq] at step
  omega

#print axioms square_core_no_first_flat_black
#print axioms square_core_no_first_lower_bond

end HeZhang.FacialMap.Sphere.Branch222
