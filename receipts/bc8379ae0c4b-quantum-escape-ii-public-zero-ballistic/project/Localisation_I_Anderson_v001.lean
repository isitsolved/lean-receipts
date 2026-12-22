module
public import Localisation_I_Representative_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

/-! The iid Anderson case, one orbital per site, with no auxiliary trace or model hypotheses. -/
variable {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem field_integrable (A : BF d) (x : State d) :
    Integrable (fun ω => ‖A.val ω x‖^2) (law d μ) := by
  obtain ⟨C,b⟩ := (goodF A).bd
  refine Integrable.of_bound (((goodF A).meas x).norm.pow_const 2).aestronglyMeasurable
    ((C*‖x‖)^2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.val ω).le_of_opNorm_le (b ω) x) _

theorem gram_bound (A : BF d) (b : ∀ ω, ‖A.val ω‖ ≤ 4) :
    ‖embed μ d (gram A)‖^2 ≤ 16 * ‖embed μ d A‖^2 := by
  rw [ht_sq,ht_sq,tauSq,tauSq,← integral_const_mul]
  apply integral_mono (field_integrable μ (gram A) _)
    ((field_integrable μ A _).const_mul 16)
  intro ω
  have e : ‖ContinuousLinearMap.adjoint (A.val ω)‖ ≤ 4 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact b ω
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.adjoint (A.val ω)).le_of_opNorm_le e (A.val ω (site 0))) 2).trans_eq ?_
  rw [mul_pow]; norm_num

def realise (c : ℝ) (j : Fin d) (W : BF d) (b : ∀ ω, ‖W.val ω‖ ≤ 2)
    (q : embed μ d W = (modelAction μ c j).Q) :
    Realisation (law d μ) (modelAction μ c j) (andersonFlow c) (andersonAvg c j) W.val where
  events := tests μ c j
  square t := embed μ d (gram (means c j t - W))
  b := 16
  rep i := by rw [← q,ht_sq,(goodF W).column μ i]
  column i t _ := by
    rw [mean_embed,← q,← map_sub,ht_sq,(goodF _).column μ i]; rfl
  bd t _ := by
    rw [mean_embed,← q,← map_sub]
    apply gram_bound
    intro ω
    change ‖andersonAvg c j ω t - W.val ω‖ ≤ 4
    exact (norm_sub_le _ _).trans ((add_le_add (andersonBound c j ω t) (b ω)).trans_eq
      (by norm_num))
  meas i t := ((goodF (means c j t - W)).meas (site i)).norm
  integ i t s := field_integrable μ
    ⟨_, (goodF (means c j t - W)).prod (regularU d c s)⟩ (site i)
  eval i t s _ _ ha := gram_pair μ c j i s ha (means c j t - W)

/-- For every finite dimension and fixed nonzero coupling with nonconstant iid real law,
the projection of each current is zero. All states and speeds share one full event.
The expectation limit is for each fixed initial state of finite second moment. -/
theorem andersonI (d : ℕ) (c : ℝ) (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0) :
    (∀ j : Fin d, (modelAction μ c j).Q = 0) ∧
    (∀ᵐ ω ∂law d μ, (∀ j : Fin d,
      Strong (andersonAvg c j ω) 0 ∧ ZeroTransport (coordinate j) (andersonFlow c ω)) ∧
      Radial coordinate (andersonFlow c ω)) ∧
    ∀ x ∈ dom (radius (@coordinate d)),
      Tendsto (fun t => (∫ ω, m2 coordinate (andersonFlow c ω) x t ∂law d μ) / t^2)
        both (𝓝 0) := by
  choose W h using fun j : Fin d => projection_field μ c j
  obtain ⟨proj,almost,mean⟩ := andersonTraceOnly (W := fun j => (W j).val)
    (modelAction μ c) nd hc (fun j => realise μ c j (W j) (h j).1 (h j).2)
  exact ⟨proj,almost.mono fun ω hh => ⟨fun j => (hh.1 j).2,hh.2⟩,mean⟩

#print axioms realise
#print axioms andersonI
end Ballistic
