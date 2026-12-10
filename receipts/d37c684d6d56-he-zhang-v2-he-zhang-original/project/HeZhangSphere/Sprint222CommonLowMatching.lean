import HeZhangSphere.ParallelSharedNineMatching
import HeZhangSphere.Branch411NineStartRim
import HeZhangSphere.Branch222IntegerTerminalMass

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch411

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A width-nine rollback with at most two old ears requires a white
endpoint of the actual obstruction matching that is strict before
rollback and loses strictness during rollback. -/
theorem lower_nine_matching_requires_extra_white
    (sq : r.val.length = 4) {s S : Face G → Bool} {k : ℕ}
    (old : BoundaryAt S (level P r) k)
    (nine : boundaryLength (G := G) (highShore P r S k) = 9)
    (highPreserved : ∀ v, k < level P r v → Strict S (!S r) v → Strict s (!s r) v)
    (M : Perfect G) (preserves : ∀ b v, Strict s b v → Strict s b (M.mate v)) :
    ∃ x : Fin n, highShore P r S k x = true ∧
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict s (!s r) (M.mate x) ∧ ¬Strict S (!S r) (M.mate x) := by
  classical
  let R := highShore P r S k
  have black (d : Dart G) (hd : d ∈ crossings (G := G) R) :
      P.part d.val.1 = false := by
    obtain ⟨hi,lo⟩ := mem_crossings.mp hd
    exact (old_high_gate P r old (adjacent G d) hi lo).1
  have three : (matchingPorts R M).card = 3 :=
    Disk.monochrome_nine_matching_ports P M R nine black
  have oldTips := lowWhites_card P r sq old
  have get (v : Fin n) (hv : v ∈ matchingPorts R M) :
      R v = true ∧ P.part (M.mate v) = true ∧ level P r (M.mate v) = k ∧
        Strict s (!s r) (M.mate v) := by
    obtain ⟨hv,hm⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hv).2
    have hm' : R (M.mate v) = false := by simpa using hm
    obtain ⟨_,white,_,height⟩ := old_high_gate P r old (M.adjacent v) hv hm'
    have pure : k < level P r v ∧ Strict S (!S r) v := of_decide_eq_true hv
    exact ⟨hv,white,height,preserves _ _ (highPreserved v pure.1 pure.2)⟩
  by_contra! contrary
  let E : Fin n ↪ Fin n := ⟨M.mate,fun x y eq => by
    simpa only [M.invol] using congrArg M.mate eq⟩
  have sub : (matchingPorts R M).map E ⊆ lowWhites P r S k := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨on,white,height,pure⟩ := get v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,height,contrary v on white height pure⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_map,three] at count
  omega

open Classical in
/-- The charge lost by a negative-width rollback is accounted for by
the vertices that cease to be strict. At width nine their white excess
is exactly three minus the number of surviving old ears. -/
theorem lower_nine_rollback_charge {s S : Face G → Bool} {k : ℕ}
    (old : BoundaryAt S (level P r) k)
    (nine : boundaryLength (G := G) (highShore P r S k) = 9)
    (zero : charge P s (!s r) = 0)
    (included : ∀ v, Strict S (!S r) v → Strict s (!s r) v) :
    (∑ v : Fin n, if Strict s (!s r) v ∧ ¬Strict S (!S r) v then
      (if P.part v then (1 : ℤ) else -1) else 0) =
      3 - ((lowWhites P r S k).card : ℤ) := by
  classical
  have split : charge P s (!s r) = charge P S (!S r) +
      ∑ v : Fin n, if Strict s (!s r) v ∧ ¬Strict S (!S r) v then
        (if P.part v then (1 : ℤ) else -1) else 0 := by
    unfold charge
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : Strict S (!S r) v
    · simp [hv,included v hv]
    · by_cases hs : Strict s (!s r) v <;> simp [hv,hs]
  have size := original_ear_mass P r old
  rw [nine] at size
  omega

#print axioms lower_nine_matching_requires_extra_white
#print axioms lower_nine_rollback_charge
end HeZhang.FacialMap.Sphere.Branch222
