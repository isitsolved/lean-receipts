import Localisation_II_GroupLimit_v001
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

theorem orbit_derivative
    (hb : ∀ n, IsSelfAdjoint (B n)) (hc : ∀ m n, Commute (B m) (B n))
    (hl : ∀ u : A.domain, Tendsto (fun n => B n u) atTop (𝓝 (A u)))
    (hv : ∀ t x, Tendsto (fun n => U (B n) t x) atTop (𝓝 (V t x))) : Generates A V := by
  have h0 := (orbit_group hb hv).1
  intro u
  have ht (n : ℕ) (s : ℝ) :
      dist (V s u) (U (B n) s u) ≤ dist (A u) (B n u) * |s| := by
    exact le_of_tendsto_of_tendsto ((hv s u).dist tendsto_const_nhds)
      (((hl u).dist tendsto_const_nhds).mul_const _)
      (Eventually.of_forall fun m => cross_bound (hb m) (hb n) (hc m n) s u)
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (hl u) (ε/3) (by positivity)).exists
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (U_vec (B n) (u:H) 0)
  simp only [U_zero,zero_add] at hd
  filter_upwards [Metric.tendsto_nhds.mp hd (ε/3) (by positivity),
    eventually_mem_nhdsWithin] with s hs hs0
  simp only [zero_add,h0]
  have hne : s ≠ 0 := hs0
  have hq : dist (s⁻¹ • (V s u - (u:H))) (s⁻¹ • (U (B n) s u - (u:H))) ≤
      dist (B n u) (A u) := by
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_inv,
      Real.norm_eq_abs,← dist_eq_norm,inv_mul_le_iff₀ (abs_pos.mpr hne),
      mul_comm,dist_comm (B n u)]
    exact ht n s
  have hp : dist (-Complex.I • B n u) (-Complex.I • A u) < ε/3 := by
    rw [dist_eq_norm,← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,← dist_eq_norm]
    exact hn
  exact (dist_triangle4 _ (s⁻¹ • (U (B n) s u - (u:H))) (-Complex.I • B n u) _).trans_lt
    (by linarith)

end LocalisationII.Separation
