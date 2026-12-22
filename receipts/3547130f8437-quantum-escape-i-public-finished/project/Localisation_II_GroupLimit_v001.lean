import Localisation_II_BoundedFlow_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {M c d : ℝ} {R S : H →L[ℂ] H}
variable {B : ℕ → H →L[ℂ] H} {V : ℝ → H →L[ℂ] H}
open Scatter

theorem orbit_map (ha : IsSelfAdjoint A)
    (hb : ∀ n, IsSelfAdjoint (B n)) (hc : ∀ m n, Commute (B m) (B n))
    (hl : ∀ u : A.domain, Tendsto (fun n => B n u) atTop (𝓝 (A u))) :
    ∃ V : ℝ → H →L[ℂ] H, ∀ t x, Tendsto (fun n => U (B n) t x) atTop (𝓝 (V t x)) := by
  choose g hg using orbit_limit ha hb hc hl
  have hh (t : ℝ) : ∃ R : H →L[ℂ] H, ∀ x, Tendsto (fun n => U (B n) t x) atTop (𝓝 (R x)) := by
    let L : H →ₗ[ℂ] H :=
      { toFun := g t
        map_add' := fun x y => tendsto_nhds_unique (hg t (x+y))
          (((hg t x).add (hg t y)).congr' (Eventually.of_forall fun _ => (map_add _ _ _).symm))
        map_smul' := fun c x => tendsto_nhds_unique (hg t (c • x))
          (((hg t x).const_smul c).congr' (Eventually.of_forall fun _ => (map_smul _ _ _).symm)) }
    have he (x : H) : ‖L x‖ ≤ 1*‖x‖ := by
      rw [one_mul]
      apply le_of_tendsto (hg t x).norm
      exact Eventually.of_forall fun n => (U_norm (hb n) t x).le
    exact ⟨L.mkContinuous 1 he,hg t⟩
  exact Classical.axiomOfChoice hh

theorem orbit_group (hb : ∀ n, IsSelfAdjoint (B n))
    (hv : ∀ t x, Tendsto (fun n => U (B n) t x) atTop (𝓝 (V t x))) :
    (∀ x, V 0 x = x) ∧ (∀ t s x, V (t+s) x = V t (V s x)) ∧
      (∀ t x y, ⟪V t x,V t y⟫_ℂ = ⟪x,y⟫_ℂ) ∧ (∀ t x y, dist (V t x) (V t y) = dist x y) := by
  refine ⟨fun x => tendsto_nhds_unique (hv 0 x) ?_,?_,?_,?_⟩
  · simp only [U_zero]; exact tendsto_const_nhds
  · intro t s x
    apply tendsto_nhds_unique (hv (t+s) x)
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := (tendsto_iff_dist_tendsto_zero.mp (hv s x)).add
      (tendsto_iff_dist_tendsto_zero.mp (hv t (V s x)))
    rw [add_zero] at hh
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
    rw [U_add]
    apply (dist_triangle _ (U (B n) t (V s x)) _).trans
    rw [exp_dist (hb n)]
  · intro t x y
    apply tendsto_nhds_unique ((hv t x).inner (𝕜 := ℂ) (hv t y))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (U_inner (hb n) t x y).symm)
  intro t x y
  apply tendsto_nhds_unique ((hv t x).dist (hv t y))
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (exp_dist (hb n) t x y).symm)

end LocalisationII.Separation
