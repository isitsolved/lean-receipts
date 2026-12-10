import HeZhangSphere.Layers

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped BigOperators Matrix
open Site
variable {n : Nat} {G : Map n}

noncomputable def level (P : Bipartition G) (r : Face G) (x : Fin n) : ℕ :=
  height P r (center x) / 6

theorem level_step {P : Bipartition G} (r : Face G) {x y} (adj : y ∈ G.neighbors x)
    (black : P.part x = false) :
    level P r x = level P r y ∨ level P r x = level P r y + 1 := by
  have gap := centroid_gap r adj black
  have hb := height_mod P r (center x)
  have hw := height_mod P r (center y)
  simp [phase,P.cross _ _ adj,black] at hb hw
  unfold level
  omega

noncomputable def selected (P : Bipartition G) (r : Face G) (e : Edge G) : Prop :=
  level P r (src G e) ≠ level P r (dst G e)

/-- The positive dual orientation depends on which endpoint of the
fixed primal edge numbering is black. -/
noncomputable instance (P : Bipartition G) (r : Face G) (e : Edge G) : Decidable (selected P r e) :=
  inferInstanceAs (Decidable (level P r (src G e) ≠ level P r (dst G e)))
def tail (P : Bipartition G) (e : Edge G) : Face G :=
  if P.part (src G e) then right G e else left G e

def head (P : Bipartition G) (e : Edge G) : Face G :=
  if P.part (src G e) then left G e else right G e

private theorem oriented_weight (P : Bipartition G) (r : Face G) (e : Edge G) :
    (level P r (src G e) : ℚ) - level P r (dst G e) =
    (if P.part (src G e) then -1 else 1) *
      (if selected P r e then 1 else 0) := by
  have h := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at h
  by_cases hb : P.part (src G e) = false
  · rcases level_step r h hb with eq|eq <;> simp [selected,hb,eq]
  · have hw : P.part (src G e) = true := by cases h : P.part (src G e) <;> simp_all
    have opp : P.part (dst G e) = false := by simp [P.cross _ _ h,hw]
    rcases level_step r (G.symmetric _ _ h) opp with eq|eq <;> simp [selected,hw,eq]

/-- Actual unit weight, with conservation at each actual face for the
initial level selection. -/
theorem selected_circulation (P : Bipartition G) (r : Face G) (f : Face G) :
    (∑ e : Edge G, if selected P r e ∧ tail P e = f then (1 : ℚ) else 0) =
      ∑ e : Edge G, if selected P r e ∧ head P e = f then (1 : ℚ) else 0 := by
  classical
  let q (v) : ℚ := level P r v
  have z := chain_zero (K := ℚ) G (LinearMap.mem_range_self
    (incidence (src G) (dst G)).mulVecLin q)
  have h := congrFun (LinearMap.mem_ker.mp z) f
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ h
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply]
  apply Finset.sum_congr rfl
  intro e _
  change _ = incidence (left G) (right G) e f * ((incidence (src G) (dst G)).mulVecLin q e)
  rw [incidence_apply]
  change _ = _ * ((level P r (src G e) : ℚ) - _)
  rw [oriented_weight]
  by_cases hs : selected P r e <;> cases hb : P.part (src G e) <;>
    simp [tail,head,incidence,hs,hb]

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.selected_circulation
