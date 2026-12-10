import HeZhangSphere.Branch411Double
import HeZhangSphere.Branch600Six

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def repairedHigh (f : Fin n → ℚ) (s : Face G → Bool) (h : ℕ) (v : Fin n) :=
  decide ((h : ℚ) < f v ∧ Strict s (!s r) v)

/-- Every non-root-shore face touches a strictly high primal vertex for
the repaired potential. This also handles the unique face of occupancy zero
using the actual black peak anchor and its doubled edge. -/
theorem Repaired.high_faces {k t f} (rep : Repaired P r k t f) {p : Face G} {x : Fin n}
    (regular : ∀ g, occupancyQ P f g = if g = p then 0 else 1)
    (xp : x ∈ p.val) (black : P.part x = false) {e : Edge G} (xe : atVertex x e)
    (doubled : load P (anchorPotential P f x) e = 2)
    {s : Face G → Bool} {h : ℕ} (sealed : ∀ d ∈ support P (anchorPotential P f x),
      s (left G d) = s (right G d)) (cut : ∀ d : Edge G, s (left G d) ≠ s (right G d) →
        f (src G d) = (h : ℚ) ∧ f (dst G d) = (h : ℚ)) (g : Face G) :
    s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s h v = true := by
  classical
  let mask (v : Fin n) : ℕ := if f v = (h : ℚ) then 1 else 0
  have boundary : BoundaryAt s mask 1 := fun d diff => by simp [mask,(cut d diff).1,(cut d diff).2]
  have low {v} (lt : f v < (h : ℚ)) : Strict s (s r) v := by
    cases h with
    | zero =>
      have nn : (0 : ℚ) ≤ (level P r v : ℚ) := by positivity
      obtain l|l := rep.range P r v <;> simp [initial,l] at lt <;> linarith
    | succ j => exact rep.low_shore P r j s (by simpa using cut) v (by simpa using lt)
  have ge {q : Face G} (sq : s q = !s r) {v} (vq : v ∈ q.val) : (h : ℚ) ≤ f v := by
    apply le_of_not_gt
    intro lt
    have eq := (low lt q vq).symm.trans sq
    cases b : s r <;> simp [b] at eq
  have strict {q : Face G} (sq : s q = !s r) {v} (vq : v ∈ q.val) (hi : (h : ℚ) < f v) :
      repairedHigh r f s h v = true := decide_eq_true ⟨hi,sq ▸ strict_off_level boundary
        (show mask v ≠ 1 by simp [mask,hi.ne']) vq⟩
  constructor
  · intro sg
    by_cases gp : g = p
    · subst g
      have unit := (rep.invariants P r).2.2
      let tag (v : Fin n) : ℕ := if v = x then 1 else 0
      have bc : BoundaryAt s tag 0 := by
        intro d diff
        have miss : ¬atVertex x d := by
          intro hit
          apply diff (sealed d (Finset.mem_filter.mpr ⟨by simp,?_⟩))
          rw [anchor_load,if_pos hit]
          rcases unit d with zero|one <;> simp_all
        obtain ⟨ns,nd⟩ := not_or.mp miss
        simp [tag,ns,nd]
      have pure := strict_off_level bc (by simp [tag] : tag x ≠ 0) xp
      have ends := side_contains (Finset.mem_insert_self _ _ : left G e ∈ sides e)
      have xl : x ∈ (left G e).val := by rcases xe with v|v <;> first | exact v ▸ ends.1 | exact v ▸ ends.2
      have same := (pure _ xl).trans sg
      have hs := ge same ends.1
      have hd := ge same ends.2
      rw [anchor_load,if_pos xe] at doubled
      have pos : 0 < load P f e := by linarith
      have cross := P.cross _ _ (adjacent G e.val)
      change P.part (dst G e) = !P.part (src G e) at cross
      have hi : (h : ℚ) < f x := by
        unfold load at pos
        rcases xe with eq|eq
        · rw [eq,black] at pos; simp at pos; linarith
        · have wh : P.part (src G e) = true := by rw [eq,black] at cross; simpa using cross.symm
          simp only [wh,if_true,eq] at pos; linarith
      exact ⟨x,xp,strict sg xp hi⟩
    · apply Classical.byContradiction
      intro none
      have flat (v : Fin n) (vg : v ∈ g.val) : f v = (h : ℚ) := by
        apply le_antisymm _ (ge sg vg)
        exact le_of_not_gt (fun hi => none ⟨v,vg,strict sg vg hi⟩)
      have zero := flat_occupancy P g f h flat
      have occ := regular g
      simp [gp,zero] at occ
  · rintro ⟨v,vg,yes⟩
    exact (of_decide_eq_true yes).2 g vg

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.high_faces
