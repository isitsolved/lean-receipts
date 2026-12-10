import HeZhangSphere.Parallel222DoubleCuts

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The restored old shore is covered by strictly high old vertices.
A flat old face would see no inward move and would have original arity one
by the unit occupancy and the endpoint formula for the downward move. -/
theorem joined_restored_high_faces {q t : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    (rep : Branch411.Repaired P r k q f)
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x)
    (qs : 2 ≤ arity P r q) (heightT : K < height P r (corner t)/6)
    (unit : ∀ g : Face G, occupancyQ P (combine (initial P r) f h) g = 1)
    {S : Face G → Bool} (cut : BoundaryAt S (level P r) K)
    (g : Face G) : S g = !S r ↔ ∃ v ∈ g.val, highShore P r S K v = true := by
  classical
  constructor
  · intro side
    by_contra none
    have atK (v) (vg : v ∈ g.val) : level P r v = K := by
      apply le_antisymm
      · exact le_of_not_gt (fun hi => none ⟨v,vg,decide_eq_true
          ⟨hi,side ▸ strict_off_level cut hi.ne' vg⟩⟩)
      · apply le_of_not_gt
        intro lo
        have bad := (low_strict_root P r cut lo g vg).symm.trans side
        cases b : S r <;> simp [b] at bad
    have gr : g ≠ r := by rintro rfl; cases b : S g <;> simp [b] at side
    have flat := flat_occupancy P g (initial P r) K (fun v vg => by simp [initial,atK v vg])
    rw [initial_occ] at flat
    have gq : g ≠ q := by
      rintro rfl
      have zero : arity P r g = 0 := by exact_mod_cast flat
      omega
    have same : occupancyQ P (combine (initial P r) f h) g = occupancyQ P f g := by
      unfold occupancyQ
      apply congrArg List.sum
      apply List.map_congr_left
      intro v vg
      have eq := below v ((atK v vg).trans_lt heightT)
      have point : combine (initial P r) f h v = f v := by simp [combine,eq]
      unfold signedValue
      rw [point]
    have occ := repaired_occupancy P r rep g
    rw [←same,unit,if_neg gr,if_neg gq,add_zero,sub_zero] at occ
    linarith
  · rintro ⟨v,vg,hi⟩
    exact (of_decide_eq_true hi).2 g vg

#print axioms joined_restored_high_faces
end HeZhang.FacialMap.Sphere.Branch222
