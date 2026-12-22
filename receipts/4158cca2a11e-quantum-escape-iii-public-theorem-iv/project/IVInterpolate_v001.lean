module
public import IVMix_v001
@[expose] public section
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
/-- Choose the mixing coefficient in the two-interval comparison. -/
theorem interpolate {x y z ε r : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hx : x ≤ 4*Real.pi*z + ε) (hy : z ≤ 28*y) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 2*r/(4*Real.pi) ≤ u*(2*r)+v*(2*(4*r)) ∧
      u*(2*r)+v*(2*(4*r)) ≤ 224*r ∧ |z-(u*x+v*y)| ≤ ε := by
  let F (t : ℝ) := (1-t)/(4*Real.pi)*x + (t*28)*y
  have hπ : 1 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  have h₀ : F 0 ≤ z+ε := by
    simp only [F,sub_zero,zero_mul,add_zero,one_div,inv_mul_eq_div]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₁ : z ≤ F 1 := by simpa [F] using hy
  obtain ⟨t,ht,h⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, |z-F t| ≤ ε := by
    by_cases hz : z ≤ F 0
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one
      (show ContinuousOn F (Set.Icc 0 1) by unfold F;fun_prop) (show z ∈ Set.Icc (F 0) (F 1) from
        ⟨le_of_not_ge hz,h₁⟩)
    exact ⟨t,ht,by simpa [ht'] using he.le⟩
  obtain ⟨ha,hb⟩ := ht
  have hm : 2*r/(4*Real.pi) ≤ 224*r :=
    (div_le_self (by positivity) hπ).trans (by linarith)
  have eq : (1-t)/(4*Real.pi)*(2*r)+(t*28)*(2*(4*r)) =
      (1-t)*(2*r/(4*Real.pi))+t*(224*r) := by ring
  refine ⟨(1-t)/(4*Real.pi),t*28,div_nonneg (by linarith) (by positivity),by positivity,?_,?_,h⟩
  · rw [eq];nlinarith
  · rw [eq];nlinarith
end IV.Time.Limit
