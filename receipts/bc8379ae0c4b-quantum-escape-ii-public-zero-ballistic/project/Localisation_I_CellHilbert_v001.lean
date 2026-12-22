module
public import Localisation_I_BandMotion_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

variable {d : Spec} {A : Field d}
def alpha (c t : ℝ) (A : Field d) : Field d :=
  prodF (propagator c (-t)) (prodF A (propagator c t))

theorem Reg.alphaReg (h : Reg A) (c t : ℝ) : Reg (alpha c t A) :=
  (regularU _ _ _).prod (h.prod (regularU _ _ _))

theorem adj_prop (d : Spec) (c t : ℝ) :
    adjF (propagator (d := d) c t) = propagator c (-t) := by
  funext ω; ext x : 1
  apply ext_inner_right ℂ; intro y
  rw [adjF,ContinuousLinearMap.adjoint_inner_left]
  exact ((group c ω).adj t x y).symm

def turn (c t : ℝ) : BF d →ₗ[ℝ] BF d where
  toFun A := ⟨alpha c t A.val,(goodF A).alphaReg c t⟩
  map_add' A B := by
    apply Subtype.ext; funext ω; ext x : 1
    exact map_add ((flow c ω).U (-t)) _ _
  map_smul' r A := by
    apply Subtype.ext; funext ω; ext x : 1
    exact ContinuousLinearMap.map_smul_of_tower ((flow c ω).U (-t)) r _

variable (μ : Ensemble d)

def ensTauSq (A : Field d) := ∫ ω, ‖A ω (site 0)‖^2 ∂μ.P

theorem Reg.ensColumn (h : Reg A) (i : Index d) :
    ensTauSq μ A = ∫ ω, ‖A ω (site i)‖^2 ∂μ.P := by
  unfold ensTauSq
  rw [← (μ.inv i).integral_comp (env i).measurableEmbedding]
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by dsimp only; rw [← hi,h.cov,tr_norm]

theorem Reg.ensSeries (h : Reg A) :
    ensTauSq μ A = (∑' i, ∫⁻ ω, entry A i ω ∂μ.P).toReal := by
  rw [ensTauSq,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (((h.meas _).norm.pow_const 2).aestronglyMeasurable),
    ← lintegral_tsum (fun i => (h.entry_meas i).aemeasurable)]
  congr 1
  apply lintegral_congr; intro ω
  rw [← (hasSquares (A ω (site 0))).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (hasSquares _).summable]
  rfl

theorem Reg.ensTracial (h : Reg A) : ensTauSq μ (adjF A) = ensTauSq μ A := by
  rw [h.adj.ensSeries μ,h.ensSeries μ,← (Equiv.neg (Index d)).tsum_eq
    (fun i => ∫⁻ ω, entry (adjF A) i ω ∂μ.P)]
  congr 1
  apply tsum_congr; intro i
  rw [← (μ.inv i).lintegral_comp (h.adj.entry_meas _)]
  simp only [Equiv.neg_apply,h.transpose]

theorem ensTau_left (c t : ℝ) (B : Field d) :
    ensTauSq μ (prodF (propagator c t) B) = ensTauSq μ B := by
  simp only [ensTauSq,prodF,ContinuousLinearMap.comp_apply,propagator,Flow.norm]

theorem Reg.ensIsometry (h : Reg A) (c t : ℝ) : ensTauSq μ (alpha c t A) = ensTauSq μ A := by
  have e : adjF (prodF A (propagator c t)) =
      prodF (adjF (propagator c t)) (adjF A) := by
    funext ω
    exact ContinuousLinearMap.adjoint_comp _ _
  rw [alpha,ensTau_left,← (h.prod (regularU d c t)).ensTracial μ,e,adj_prop,ensTau_left,h.ensTracial μ]

theorem ensColmem (A : BF d) : MemLp (fun ω => A.val ω (site 0)) 2 (μ.P) := by
  obtain ⟨C,b⟩ := (goodF A).bd
  exact MemLp.of_bound ((goodF A).meas _).aestronglyMeasurable (C*‖site (0 : Index d)‖)
    (Eventually.of_forall fun ω => (A.val ω).le_of_opNorm_le (b ω) _)

def ensColumnMap : BF d →ₗ[ℝ] Lp (Vec d) 2 (μ.P) where
  toFun A := (ensColmem μ A).toLp _
  map_add' A B := MemLp.toLp_add (ensColmem μ A) (ensColmem μ B)
  map_smul' r A := MemLp.toLp_const_smul r (ensColmem μ A)

def ensTraceSub := (LinearMap.range (ensColumnMap μ)).topologicalClosure
abbrev ensHT := ↥(ensTraceSub μ)
instance ensTraceComplete : CompleteSpace (ensHT μ) :=
  by
    have h : IsClosed (↑(ensTraceSub μ) : Set (Lp (Vec d) 2 (μ.P))) := isClosed_closure
    exact h.completeSpace_coe

def ensEmbed : BF d →ₗ[ℝ] ensHT μ := (ensColumnMap μ).codRestrict (ensTraceSub μ)
  fun A => subset_closure (LinearMap.mem_range_self _ A)

theorem ensDense_embed : DenseRange (ensEmbed μ) := by
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ (show x.val ∈ closure (Set.range (ensColumnMap μ)) from x.property)
  rintro _ ⟨A,rfl⟩
  exact ⟨ensEmbed μ A,mem_range_self _,rfl⟩

theorem ensColumn_ae (A : BF d) :
    (fun ω => (ensEmbed μ A).val ω) =ᵐ[μ.P] fun ω => A.val ω (site 0) :=
  (ensColmem μ A).coeFn_toLp

theorem ensHt_inner (A B : BF d) : ⟪ensEmbed μ A,ensEmbed μ B⟫ =
    ∫ ω, ⟪A.val ω (site 0),B.val ω (site 0)⟫ ∂μ.P := by
  change ⟪(ensEmbed μ A).val,(ensEmbed μ B).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ensColumn_ae μ A,ensColumn_ae μ B] with ω ha hb
  rw [ha,hb]

theorem ensHt_sq (A : BF d) : ‖ensEmbed μ A‖^2 = ensTauSq μ A.val := by
  rw [← real_inner_self_eq_norm_sq,ensHt_inner]
  simp only [real_inner_self_eq_norm_sq,ensTauSq]

theorem ensTurn_norm (c t : ℝ) (A : BF d) : ‖ensEmbed μ (turn c t A)‖ = ‖ensEmbed μ A‖ := by
  have e : ‖ensEmbed μ (turn c t A)‖^2 = ‖ensEmbed μ A‖^2 := by
    rw [ensHt_sq,ensHt_sq]; exact (goodF A).ensIsometry μ c t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

def ensHeisIso (c t : ℝ) : ensHT μ →ₗᵢ[ℝ] ensHT μ :=
  ((ensEmbed μ).comp (turn c t)).extendOfIsometry (ensDense_embed μ) (ensTurn_norm μ c t)

theorem ensHeis_on (c t : ℝ) (A : BF d) :
    ensHeisIso μ c t (ensEmbed μ A) = ensEmbed μ (turn c t A) :=
  LinearMap.extendOfIsometry_eq _ _ _ _

theorem ensHeis_zero (c : ℝ) (x : ensHT μ) : ensHeisIso μ c 0 x = x := by
  refine (ensDense_embed μ).induction ?_ (isClosed_eq (by fun_prop) continuous_id) x
  rintro _ ⟨A,rfl⟩
  rw [ensHeis_on]; congr 1
  apply Subtype.ext; funext ω; ext v : 1
  change (flow c ω).U (-0) (A.val ω ((flow c ω).U 0 v)) = A.val ω v
  rw [neg_zero,Flow.init,Flow.init]

theorem ensHeis_mul (c t s : ℝ) (x : ensHT μ) :
    ensHeisIso μ c t (ensHeisIso μ c s x) = ensHeisIso μ c (t+s) x := by
  refine (ensDense_embed μ).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨A,rfl⟩
  rw [ensHeis_on,ensHeis_on,ensHeis_on]; congr 1
  apply Subtype.ext; funext ω; ext v : 1
  let F := flow c ω
  change F.U (-t) (F.U (-s) (A.val ω (F.U s (F.U t v)))) = F.U (-(t+s)) (A.val ω (F.U (t+s) v))
  rw [group c ω,group c ω,add_comm s t,neg_add]


#print axioms ensHeis_mul
end Ballistic.Cell
