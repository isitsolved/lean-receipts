module
public import Localisation_I_Fields_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

/-! The trace per site. The matrix coefficient proof works with no moments of the potential. -/
variable {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Field d}

def tauSq (A : Field d) := ∫ ω, ‖A ω (site 0)‖^2 ∂law d μ

theorem Reg.column (h : Reg A) (i : Lattice d) :
    tauSq μ A = ∫ ω, ‖A ω (site i)‖^2 ∂law d μ := by
  unfold tauSq
  rw [← (stationary μ i).integral_comp (env i).measurableEmbedding]
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by dsimp only; rw [← hi,h.cov,tr_norm]

def entry (A : Field d) (i : Lattice d) (ω : Config d) : ENNReal :=
  ENNReal.ofReal (‖A ω (site 0) i‖^2)

theorem Reg.entry_meas (h : Reg A) (i : Lattice d) : Measurable (entry A i) :=
  ((meas_at (h.meas _) i).norm.pow_const 2).ennreal_ofReal

omit [IsProbabilityMeasure μ] in
theorem Reg.series (h : Reg A) :
    tauSq μ A = (∑' i, ∫⁻ ω, entry A i ω ∂law d μ).toReal := by
  rw [tauSq,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (((h.meas _).norm.pow_const 2).aestronglyMeasurable),
    ← lintegral_tsum (fun i => (h.entry_meas i).aemeasurable)]
  congr 1
  apply lintegral_congr; intro ω
  rw [← (hasSquares (A ω (site 0))).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (hasSquares _).summable]
  rfl

theorem Reg.transpose (h : Reg A) (i : Lattice d) (ω : Config d) :
    entry (adjF A) (-i) (env i ω) = entry A i ω := by
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  have hj : tr i (site 0) = site (-i) := by simpa using tr_site i (-i)
  have p (x y : State d) : ⟪tr i x,tr i y⟫ = ⟪x,y⟫ := permuteIP _ _ _
  unfold entry
  rw [← atSite,adjF,ContinuousLinearMap.adjoint_inner_right,← hj,← hi,h.cov,
    p,← inner_conj_symm,Complex.norm_conj,atSite]

theorem Reg.tracial (h : Reg A) : tauSq μ (adjF A) = tauSq μ A := by
  rw [h.adj.series μ,h.series μ,← (Equiv.neg (Lattice d)).tsum_eq
    (fun i => ∫⁻ ω, entry (adjF A) i ω ∂law d μ)]
  congr 1
  apply tsum_congr; intro i
  rw [← (stationary μ i).lintegral_comp (h.adj.entry_meas _)]
  simp only [Equiv.neg_apply,h.transpose]

def propagator (c t : ℝ) : Field d := fun ω => (andersonFlow c ω).U t
def alpha (c t : ℝ) (A : Field d) : Field d :=
  prodF (propagator c (-t)) (prodF A (propagator c t))

theorem regularU (d : ℕ) (c t : ℝ) : Reg (propagator (d := d) c t) := by
  refine ⟨cov_U _ _,fun x => meas_state (evolution_meas (hopReal d) c t x),1,fun ω => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x; rw [propagator,Flow.norm,one_mul]

theorem Reg.alphaReg (h : Reg A) (c t : ℝ) : Reg (alpha c t A) :=
  (regularU _ _ _).prod (h.prod (regularU _ _ _))

theorem adj_prop (d : ℕ) (c t : ℝ) :
    adjF (propagator (d := d) c t) = propagator c (-t) := by
  funext ω; ext x : 1
  apply ext_inner_right ℂ; intro y
  rw [adjF,ContinuousLinearMap.adjoint_inner_left]
  exact ((andersonGroup c ω).adj t x y).symm

omit [IsProbabilityMeasure μ] in
theorem tau_left (c t : ℝ) (B : Field d) :
    tauSq μ (prodF (propagator c t) B) = tauSq μ B := by
  simp only [tauSq,prodF,ContinuousLinearMap.comp_apply,propagator,Flow.norm]

theorem Reg.isometry (h : Reg A) (c t : ℝ) : tauSq μ (alpha c t A) = tauSq μ A := by
  have e : adjF (prodF A (propagator c t)) =
      prodF (adjF (propagator c t)) (adjF A) := by
    funext ω
    exact ContinuousLinearMap.adjoint_comp _ _
  rw [alpha,tau_left,← (h.prod (regularU d c t)).tracial μ,e,adj_prop,tau_left,h.tracial μ]

#print axioms Reg.tracial
#print axioms Reg.isometry
end Ballistic
