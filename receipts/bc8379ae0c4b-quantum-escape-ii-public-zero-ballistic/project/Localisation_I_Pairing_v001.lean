module
public import Localisation_I_Events_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

variable {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem state_inner (x y : State d) : ⟪x,y⟫ = RCLike.re (inner ℂ x y) := by
  linarith only [norm_add_sq_real x y,norm_add_sq (𝕜 := ℂ) x y]

theorem ht_site (i : Lattice d) (A B : BF d) : ⟪embed μ d A,embed μ d B⟫ =
    ∫ ω, ⟪A.val ω (site i),B.val ω (site i)⟫ ∂law d μ := by
  rw [ht_inner,← (stationary μ i).integral_comp (env i).measurableEmbedding]
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  apply integral_congr_ae
  filter_upwards with ω
  rw [← hi,(goodF A).cov,(goodF B).cov,state_inner,state_inner]
  exact congrArg _ (permuteIP _ _ _)

theorem event_test (i : Lattice d) {A : Set (Config d)} (ha : MeasurableSet A) (B : BF d) :
    ⟪embed μ d (eventF i A),embed μ d B⟫ =
      ∫ ω in A, ⟪site i,B.val ω (site i)⟫ ∂law d μ := by
  rw [ht_site μ i,← integral_indicator ha]
  apply integral_congr_ae; filter_upwards with ω
  rw [event_at i ha,mask_site]; by_cases h : ω ∈ A <;> simp [h]

theorem alpha_eval (c t : ℝ) (A : BF d) (ω : Config d) (x : State d) :
    ⟪x,(turn c t A).val ω x⟫ =
      ⟪(andersonFlow c ω).U t x,A.val ω ((andersonFlow c ω).U t x)⟫ := by
  let F := andersonFlow c ω
  change ⟪x,F.U (-t) (A.val ω (F.U t x))⟫ = _
  rw [state_inner,state_inner,← F.ip t x (F.U (-t) _),(andersonGroup c ω).cancel]

theorem event_one (c t : ℝ) (i : Lattice d) : turn c t (eventF i univ) = eventF i univ := by
  apply Subtype.ext; funext ω; ext x : 1
  let F := andersonFlow c ω
  change F.U (-t) ((eventF i univ).val ω (F.U t x)) = (eventF i univ).val ω x
  rw [event_at i MeasurableSet.univ,mask_one,mask_one,andersonGroup c ω,neg_add_cancel,F.init]

def tests (c : ℝ) (j : Fin d) (i : Lattice d) : Indicators (law d μ) (modelAction μ c j) where
  p A := embed μ d (eventF i A)
  empty := by rw [event_empty,map_zero]
  one t := by
    change heisIso μ d c t _ = _
    rw [heis_on,event_one]
  comp A ha := by rw [← map_add,event_compl i A ha]
  finite s D m dis := by rw [event_fin i s D m dis,map_sum]
  mass A ha := by
    rw [event_test μ i ha,event_at i MeasurableSet.univ]
    simp only [mask_one,real_inner_self_eq_norm_sq,site,lp.norm_single (p := 2) (by simp),norm_one,one_pow,
      setIntegral_const,smul_eq_mul,mul_one]
  pos A B ha hb t := by
    change 0 ≤ ⟪heisIso μ d c t _,_⟫
    rw [heis_on,real_inner_comm,event_test μ i hb]
    apply integral_nonneg; intro ω; dsimp only [Pi.zero_apply]
    rw [alpha_eval,event_at i ha,mask_pos]
    exact sq_nonneg _

def gram (A : BF d) : BF d :=
  ⟨prodF (adjF A.val) A.val, (goodF A).adj.prod (goodF A)⟩

theorem gram_diag (A : BF d) (ω : Config d) (x : State d) :
    ⟪x,(gram A).val ω x⟫ = ‖A.val ω x‖^2 := by
  change ⟪x,ContinuousLinearMap.adjoint (A.val ω) (A.val ω x)⟫ = _
  rw [state_inner,ContinuousLinearMap.adjoint_inner_right,← state_inner,real_inner_self_eq_norm_sq]

theorem gram_pair (c : ℝ) (j : Fin d) (i : Lattice d) (s : ℝ)
    {A : Set (Config d)} (ha : MeasurableSet A) (B : BF d) :
    ⟪(modelAction μ c j).T (-s) ((tests μ c j i).p A), embed μ d (gram B)⟫ =
      ∫ ω in A, ‖B.val ω ((andersonFlow c ω).U s (site i))‖^2 ∂law d μ := by
  let a := modelAction μ c j
  rw [← a.ip s,a.mul,add_neg_cancel,a.zero]
  change ⟪embed μ d (eventF i A),heisIso μ d c s (embed μ d (gram B))⟫ = _
  rw [heis_on,event_test μ i ha]
  simp only [alpha_eval,gram_diag]

#print axioms tests
#print axioms gram_pair
end Ballistic
