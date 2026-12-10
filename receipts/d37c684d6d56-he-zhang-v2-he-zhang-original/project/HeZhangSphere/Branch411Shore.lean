import HeZhangSphere.Branch411Band
import HeZhangSphere.LowEars

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- For a missed boundary of the transported ray, all strictly lower
repaired centers belong to the source shore. The proof handles paths
interrupted by a raised black center by going around the lower corner
of its own rhombus. -/
theorem Repaired.low_shore {k t f} (rep : Repaired P r k t f) (j : Nat) (s : Face G → Bool)
    (cross : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (j : ℚ)+1 ∧ f (dst G e) = (j : ℚ)+1) :
    ∀ x, f x < (j : ℚ)+1 → Strict s (s r) x := by
  classical
  let mask (x : Fin n) : Nat := if f x = (j : ℚ)+1 then 1 else 0
  have cut : BoundaryAt s mask 1 := fun e diff => by simp [mask,(cross e diff).1,(cross e diff).2]
  have off {x} (h : f x ≠ (j : ℚ)+1) {g : Face G} (xg : x ∈ g.val) : Strict s (s g) x :=
    strict_off_level cut (show mask x ≠ 1 by simp [mask,h]) xg
  have tiny {x} (h : level P r x < j) : f x < (j : ℚ)+1 := by
    have le : (level P r x : ℚ)+1 ≤ j := by exact_mod_cast h
    rcases rep.range P r x with a|a <;> unfold initial at a <;> linarith
  have near {x} (h : level P r x < j) : Strict s (s r) x := by
    exact short_path_root_side_of_low P r (k := j)
      (fun _ l _ xf => off (tiny l).ne xf) (height_path P r (center x)) (by unfold level at h; omega)
  have lowCorner {g : Face G} (gh : height P r (corner g) ≤ 6*j) : s g = s r := by
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨x,xg,h⟩ := lower_incident_center P r gr
    exact near (x := x) (by unfold level; omega) g xg
  have blackRoot {b} (bb : P.part b = false) (lb : level P r b ≤ j) (fb : f b < (j : ℚ)+1) :
      Strict s (s r) b := by
    obtain ⟨g,bg,gh⟩ := black_has_low_corner P r bb
    have modB := height_mod P r (center b)
    simp [phase,bb] at modB
    have sg := lowCorner (g := g) (by unfold level at lb; omega)
    exact sg ▸ off fb.ne bg
  intro w fw
  have oldLe : level P r w ≤ j := by
    have le : (level P r w : ℚ) < (j : ℚ)+1 := by
      rcases rep.range P r w with a|a <;> unfold initial at a <;> linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast le)
  cases cw : P.part w with
  | false => exact blackRoot cw oldLe fw
  | true =>
    by_cases lt : level P r w < j
    · exact near lt
    have wh : height P r (center w) = 6*j+4 := by
      have hm := height_mod P r (center w)
      simp [phase,cw] at hm
      unfold level at oldLe lt; omega
    obtain ⟨a,step,eq⟩ : ∃ a, ∃ weight, MeshStep P a (center w) weight ∧
        height P r a + weight = height P r (center w) := by
      have last {v m} (path : MeshPath P (corner r) v m) (same : v = center w) :
          ∃ a d l, MeshPath P (corner r) a l ∧ MeshStep P a (center w) d ∧ l+d=m := by
        cases path with
        | nil => cases same
        | step prev st => cases same; exact ⟨_,_,_,prev,st,rfl⟩
      obtain ⟨a,d,l,path,st,eq⟩ := last (height_path P r _) rfl
      have le : height P r a ≤ l := Nat.find_min' (mesh_reaches P r _) path
      have ub := height_le_step r st
      exact ⟨a,d,st,by omega⟩
    obtain ⟨st,eq⟩ := eq
    cases st with
    | @radius g _ wg =>
      simp [phase,cw] at eq
      have sg := lowCorner (g := g) (by omega)
      exact sg ▸ off fw.ne wg
    | @across b _ bw =>
      have bb : P.part b = false := by
        have opp := P.cross _ _ bw
        cases c : P.part b <;> simp_all
      simp [bb] at eq
      have bh : level P r b = j := by unfold level; omega
      by_cases fb : f b < (j : ℚ)+1
      · obtain ⟨g,gm,d⟩ := dart_iff.mp bw
        let g' : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
        obtain ⟨bg,wg⟩ := dart_ends d
        have sg := blackRoot bb bh.le fb g' bg
        exact sg ▸ off fw.ne (g := g') wg
      have changed : f b ≠ initial P r b := by simp [initial,bh] at *; linarith
      rcases rep.band P r j with flat|⟨p,q,u,z,fan,hit,hu,hz,touches⟩
      · exact False.elim (changed (flat b bh))
      have bz : b ≠ z := by intro e; simp [e,hit.wedge.2.1] at bb
      have bu : b = u := by
        by_cases h : b = u
        · exact h
        · exact False.elim (changed (by simpa [h,bz] using touches b bh))
      subst u
      have wz : w ≠ z := by
        rintro rfl
        have fz := touches w hz
        simp [initial,hz] at fz
        linarith
      have tw := external_touch fan.2.1 hit.across hit.leftOld bw wz
      have modP := height_mod P r (corner p)
      simp only [phase] at modP
      have h := (arrival_levels P r fan hit).1
      have sg := lowCorner (g := p) (by omega)
      exact sg ▸ off fw.ne (touch_ends tw).2

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.low_shore
