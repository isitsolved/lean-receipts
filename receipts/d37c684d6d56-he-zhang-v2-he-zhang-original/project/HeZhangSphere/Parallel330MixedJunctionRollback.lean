import HeZhangSphere.Parallel330MixedRepairs

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r s u : Face G}

/-- At a fractional junction below the first band that can see the integer
inward arm, removing that arm preserves the anchor star and the position
of every centroid relative to the omitted height. -/
theorem MixedRepairs.junction_rollback {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) {x : Fin n}
    (junction : level P r x = height P r (corner u)/6)
    (gap : level P r x+2 ≤ height P r (corner s)/6)
    (eq : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x) :
    let F₀ := anchorPotential P (Branch222.combine (initial P r) f z) x
    let k : ℚ := level P r x
    (∀ v, F v = F₀ v ∨ (k < F v ∧ k < F₀ v)) ∧
    (∀ e : Edge G, atVertex x e → load P F e = load P F₀ e) := by
  classical
  dsimp only
  let F₀ := anchorPotential P (Branch222.combine (initial P r) f z) x
  have fixed (v : Fin n) (hv : level P r v ≤ level P r x+1) : F v = F₀ v := by
    have same := rep.aLow v (by omega)
    simp [eq,F₀,anchorPotential,Branch222.combine,same]
  change (∀ v, F v = F₀ v ∨
      ((level P r x : ℚ) < F v ∧ (level P r x : ℚ) < F₀ v)) ∧
    (∀ e : Edge G, atVertex x e → load P F e = load P F₀ e)
  constructor
  · intro v
    by_cases hOld : h v = initial P r v
    · left
      simp [eq,F₀,anchorPotential,Branch222.combine,hOld]
    right
    have high : level P r x+2 ≤ level P r v := by
      by_contra! low
      exact hOld (rep.aLow v (by omega))
    have highQ : (level P r x : ℚ)+2 ≤ (level P r v : ℚ) := by exact_mod_cast high
    have vx : v ≠ x := fun e => by subst v; omega
    obtain ⟨_,ray⟩ := rep.source
    have hF : f v = initial P r v := (ray.invariants P r).2.1 v (by omega)
    have hZ := (rep.inwardDisjoint v).resolve_left hOld
    have hH := (rep.aBands.range P r v).resolve_left hOld
    simp only [eq,F₀,anchorPotential,if_neg vx,add_zero,Branch222.combine,hF,hZ,hH,initial]
    constructor <;> linarith
  · intro e atX
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    have bands : level P r (src G e) ≤ level P r (dst G e)+1 ∧
        level P r (dst G e) ≤ level P r (src G e)+1 := by
      cases black : P.part (src G e)
      · have := level_step r adj black
        omega
      · have other : P.part (dst G e) = false := by simp [P.cross _ _ adj,black]
        have := level_step r (G.symmetric _ _ adj) other
        omega
    have ls : level P r (src G e) ≤ level P r x+1 := by
      rcases atX with h|h
      · rw [h]; omega
      · exact bands.1.trans (by rw [h])
    have ld : level P r (dst G e) ≤ level P r x+1 := by
      rcases atX with h|h
      · exact bands.2.trans (by rw [h])
      · rw [h]; omega
    simp only [load,fixed _ ls,fixed _ ld]

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.junction_rollback
