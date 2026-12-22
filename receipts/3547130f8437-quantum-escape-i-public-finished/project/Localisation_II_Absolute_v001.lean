import Localisation_II_Asymptotes_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

/-! A closed subspace defined by the absolute continuity of the vector measures. -/

theorem total (ha : IsSelfAdjoint A) (z : H) :
    endpointMeasure ha z univ = ENNReal.ofReal (‖z‖^2) := by
  have hv := vector_integral ha z _ (continuous_const (y := (1:ℝ)))
  rw [integral_const, smul_eq_mul, mul_one, cfc_const_one ℝ A ha, Measure.real_def] at hv
  change _ = (⟪z,z⟫_ℂ).re at hv
  rw [inner_self_eq_norm_sq_to_K] at hv
  have he : (endpointMeasure ha z univ).toReal = ‖z‖^2 := by
    refine hv.trans ?_
    change ((↑‖z‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← he, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem measure_parallelogram (ha : IsSelfAdjoint A) (x y : H) :
    endpointMeasure ha (x+y) + endpointMeasure ha (x-y) =
    (endpointMeasure ha x + endpointMeasure ha x) + (endpointMeasure ha y + endpointMeasure ha y) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hi (v : H) := c_int ha v f.continuous
  rw [integral_add_measure (hi _) (hi _),
    integral_add_measure ((hi x).add_measure (hi x)) ((hi y).add_measure (hi y)),
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [vector_integral ha _ f f.continuous, map_add, map_sub, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

theorem measure_scale (ha : IsSelfAdjoint A) (z : H) (c : ℂ) :
    endpointMeasure ha (c • z) = ENNReal.ofReal (‖c‖^2) • endpointMeasure ha z := by
  let : IsFiniteMeasure (ENNReal.ofReal (‖c‖^2) • endpointMeasure ha z) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    vector_integral ha _ f f.continuous, vector_integral ha _ f f.continuous, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj c), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, smul_eq_mul]

theorem measure_add_le (ha : IsSelfAdjoint A) (x y : H) (S : Set ℝ) :
    endpointMeasure ha (x+y) S ≤
      endpointMeasure ha x S + endpointMeasure ha x S +
      (endpointMeasure ha y S + endpointMeasure ha y S) := by
  have h := congrArg (fun μ : Measure ℝ => μ S) (measure_parallelogram ha x y)
  simp only [add_apply] at h
  exact le_trans le_self_add h.le

def AC (ha : IsSelfAdjoint A) : Submodule ℂ H where
  carrier := {z | endpointMeasure ha z ≪ volume}
  zero_mem' := by
    intro S _
    apply le_bot_iff.mp
    apply (measure_mono (subset_univ S) (μ := endpointMeasure ha 0)).trans
    simp [total]
  add_mem' := by
    intro x y hx hy S hS
    apply le_bot_iff.mp
    apply (measure_add_le ha x y S).trans
    simp [show endpointMeasure ha x S = 0 from hx hS,show endpointMeasure ha y S = 0 from hy hS]
  smul_mem' := by
    intro c x hx
    change endpointMeasure ha (c • x) ≪ volume
    rw [measure_scale]
    exact (show endpointMeasure ha x ≪ volume from hx).smul_left _

theorem mem_AC (ha : IsSelfAdjoint A) (z : H) :
    z ∈ AC ha ↔ endpointMeasure ha z ≪ volume := Iff.rfl

theorem AC_closed (ha : IsSelfAdjoint A) : IsClosed (AC ha : Set H) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hz
  rw [SetLike.mem_coe, mem_AC]
  intro S hS
  have hl : Tendsto (fun n => ENNReal.ofReal (‖z-x n‖^2) + ENNReal.ofReal (‖z-x n‖^2))
      atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := z)).sub ht).norm.pow 2
    simpa using (ENNReal.tendsto_ofReal hh).add (ENNReal.tendsto_ofReal hh)
  apply le_bot_iff.mp
  apply ge_of_tendsto' hl
  intro n
  have hx' : endpointMeasure ha (x n) S = 0 := ((mem_AC ha _).mp (hx n)) hS
  have hb := measure_add_le ha (x n) (z-x n) S
  rw [add_sub_cancel, hx', zero_add, zero_add] at hb
  have hk := measure_mono (μ := endpointMeasure ha (z-x n)) (subset_univ S)
  rw [total] at hk
  exact hb.trans (add_le_add hk hk)

instance AC_complete (ha : IsSelfAdjoint A) : CompleteSpace (AC ha) :=
  (AC_closed ha).completeSpace_coe

def proj (ha : IsSelfAdjoint A) : H →L[ℂ] H := (AC ha).starProjection

theorem proj_ac (ha : IsSelfAdjoint A) (z : H) : endpointMeasure ha (proj ha z) ≪ volume :=
  (mem_AC ha _).mp ((AC ha).starProjection_apply_mem z)

theorem proj_split (ha : IsSelfAdjoint A) (z : H) :
    ‖z‖^2 = ‖z - proj ha z‖^2 + ‖proj ha z‖^2 := by
  have ho := Submodule.starProjection_inner_eq_zero z _ ((AC ha).starProjection_apply_mem z)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_cancel] at he
  simpa only [sq, proj] using he
end LocalisationII.Scatter
