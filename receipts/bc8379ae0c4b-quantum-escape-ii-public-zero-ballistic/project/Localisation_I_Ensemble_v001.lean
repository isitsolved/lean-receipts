module
public import Localisation_I_Anderson_v001
public import Localisation_I_Conditional_v001
/-! Replace the iid law with an arbitrary stationary law on scalar diagonal entries.
The bounded covariant fields, dynamics, masks and pointwise operator limits are shared.
The Hilbert norm and all probabilistic calculations are now taken with the new law. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

structure Ensemble (d : ℕ) where
  P : Measure (Config d)
  prob : IsProbabilityMeasure P
  inv : ∀ a, MeasurePreserving (env a) P P

attribute [instance] Ensemble.prob
variable {d : ℕ} (μ : Ensemble d) {A : Field d}

def ensTauSq (A : Field d) := ∫ ω, ‖A ω (site 0)‖^2 ∂μ.P

theorem Reg.ensColumn (h : Reg A) (i : Lattice d) :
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
  rw [h.adj.ensSeries μ,h.ensSeries μ,← (Equiv.neg (Lattice d)).tsum_eq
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
  exact MemLp.of_bound ((goodF A).meas _).aestronglyMeasurable (C*‖site (0 : Lattice d)‖)
    (Eventually.of_forall fun ω => (A.val ω).le_of_opNorm_le (b ω) _)

def ensColumnMap : BF d →ₗ[ℝ] Lp (State d) 2 (μ.P) where
  toFun A := (ensColmem μ A).toLp _
  map_add' A B := MemLp.toLp_add (ensColmem μ A) (ensColmem μ B)
  map_smul' r A := MemLp.toLp_const_smul r (ensColmem μ A)

def ensTraceSub := (LinearMap.range (ensColumnMap μ)).topologicalClosure
abbrev ensHT := ↥(ensTraceSub μ)
instance ensTraceComplete : CompleteSpace (ensHT μ) :=
  by
    have h : IsClosed (↑(ensTraceSub μ) : Set (Lp (State d) 2 (μ.P))) := isClosed_closure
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
  change (andersonFlow c ω).U (-0) (A.val ω ((andersonFlow c ω).U 0 v)) = A.val ω v
  rw [neg_zero,Flow.init,Flow.init]

theorem ensHeis_mul (c t s : ℝ) (x : ensHT μ) :
    ensHeisIso μ c t (ensHeisIso μ c s x) = ensHeisIso μ c (t+s) x := by
  refine (ensDense_embed μ).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨A,rfl⟩
  rw [ensHeis_on,ensHeis_on,ensHeis_on]; congr 1
  apply Subtype.ext; funext ω; ext v : 1
  let F := andersonFlow c ω
  change F.U (-t) (F.U (-s) (A.val ω (F.U s (F.U t v)))) = F.U (-(t+s)) (A.val ω (F.U (t+s) v))
  rw [andersonGroup c ω,andersonGroup c ω,add_comm s t,neg_add]

theorem ensTrace_deriv (c : ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s => ensEmbed μ (moveD c j s))
      (ensHeisIso μ c t (ensEmbed μ (instJ j))) t := by
  let B := fun h : ℝ => h⁻¹ • (moveD c j (t+h) - moveD c j t) - turn c t (instJ j)
  let x := site (0 : Lattice d)
  let J := currentOp j
  let f := fun h ω => ‖(B h).val ω x‖^2
  have bound (h : ℝ) (ω : Config d) : ‖f h ω‖ ≤ (‖J‖ * ‖x‖ + ‖J‖ * ‖x‖)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (disp_diff (andersonCont c ω) J x t h) _
  have lim (ω : Config d) : Tendsto (fun h => f h ω) (𝓝[≠] 0) (𝓝 0) := by
    have z := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope_zero.mp
      (disp_deriv (andersonCont c ω) J t x))
    simpa only [zero_pow (by decide : 2 ≠ 0)] using! z.pow 2
  have e := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ => 0)
    (μ := μ.P) (fun _ => (‖J‖ * ‖x‖ + ‖J‖ * ‖x‖)^2)
    (Eventually.of_forall fun h => (((goodF (B h)).meas x).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall (bound h)) (integrable_const _)
    (Eventually.of_forall lim)
  rw [integral_zero] at e
  change Tendsto (fun h => ensTauSq μ (B h).val) _ _ at e
  simp only [← ensHt_sq] at e
  rw [hasDerivAt_iff_tendsto_slope_zero,ensHeis_on,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [B,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero,map_sub,map_smul] using! e.sqrt

def ensModelAction (c : ℝ) (j : Fin d) : Action (ensHT μ) where
  T t := (ensHeisIso μ c t).toContinuousLinearMap
  zero := ensHeis_zero μ c
  mul := ensHeis_mul μ c
  ip t x y := (ensHeisIso μ c t).inner_map_map x y
  J := ensEmbed μ (instJ j)
  D t := ensEmbed μ (moveD c j t)
  start := by rw [move_start,map_zero]
  deriv := ensTrace_deriv μ c j

theorem ensHt_site (i : Lattice d) (A B : BF d) : ⟪ensEmbed μ A,ensEmbed μ B⟫ =
    ∫ ω, ⟪A.val ω (site i),B.val ω (site i)⟫ ∂μ.P := by
  rw [ensHt_inner,← (μ.inv i).integral_comp (env i).measurableEmbedding]
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  apply integral_congr_ae
  filter_upwards with ω
  rw [← hi,(goodF A).cov,(goodF B).cov,state_inner,state_inner]
  exact congrArg _ (permuteIP _ _ _)

theorem ensEvent_test (i : Lattice d) {A : Set (Config d)} (ha : MeasurableSet A) (B : BF d) :
    ⟪ensEmbed μ (eventF i A),ensEmbed μ B⟫ =
      ∫ ω in A, ⟪site i,B.val ω (site i)⟫ ∂μ.P := by
  rw [ensHt_site μ i,← integral_indicator ha]
  apply integral_congr_ae; filter_upwards with ω
  rw [event_at i ha,mask_site]; by_cases h : ω ∈ A <;> simp [h]

def ensTests (c : ℝ) (j : Fin d) (i : Lattice d) : Indicators (μ.P) (ensModelAction μ c j) where
  p A := ensEmbed μ (eventF i A)
  empty := by rw [event_empty,map_zero]
  one t := by
    change ensHeisIso μ c t _ = _
    rw [ensHeis_on,event_one]
  comp A ha := by rw [← map_add,event_compl i A ha]
  finite s D m dis := by rw [event_fin i s D m dis,map_sum]
  mass A ha := by
    rw [ensEvent_test μ i ha,event_at i MeasurableSet.univ]
    simp only [mask_one,real_inner_self_eq_norm_sq,site,lp.norm_single (p := 2) (by simp),norm_one,one_pow,
      setIntegral_const,smul_eq_mul,mul_one]
  pos A B ha hb t := by
    change 0 ≤ ⟪ensHeisIso μ c t _,_⟫
    rw [ensHeis_on,real_inner_comm,ensEvent_test μ i hb]
    apply integral_nonneg; intro ω; dsimp only [Pi.zero_apply]
    rw [alpha_eval,event_at i ha,mask_pos]
    exact sq_nonneg _

theorem ensGram_pair (c : ℝ) (j : Fin d) (i : Lattice d) (s : ℝ)
    {A : Set (Config d)} (ha : MeasurableSet A) (B : BF d) :
    ⟪(ensModelAction μ c j).T (-s) ((ensTests μ c j i).p A), ensEmbed μ (gram B)⟫ =
      ∫ ω in A, ‖B.val ω ((andersonFlow c ω).U s (site i))‖^2 ∂μ.P := by
  let a := ensModelAction μ c j
  rw [← a.ip s,a.mul,add_neg_cancel,a.zero]
  change ⟪ensEmbed μ (eventF i A),ensHeisIso μ c s (ensEmbed μ (gram B))⟫ = _
  rw [ensHeis_on,ensEvent_test μ i ha]
  simp only [alpha_eval,gram_diag]

theorem ensRepresentative (B : ℕ → BF d) (hb : ∀ n ω, ‖(B n).val ω‖ ≤ 2)
    (Q : ensHT μ) (h : Tendsto (fun n => ensEmbed μ (B n)) atTop (𝓝 Q)) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ 2) ∧ ensEmbed μ W = Q := by
  have z : Tendsto (fun n => (ensEmbed μ (B n)).val) atTop (𝓝 Q.val) :=
    (continuous_subtypeVal.tendsto Q).comp h
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp z).exists_seq_tendsto_ae
  let C := fun n => B (p n)
  have y : ∀ᵐ ω ∂μ.P, Tendsto (fun n => (C n).val ω (site 0)) atTop (𝓝 (Q.val ω)) := by
    filter_upwards [hp,ae_all_iff.mpr fun n => ensColumn_ae μ (C n)] with ω hw eq
    exact hw.congr eq
  have ev : ∀ᵐ ω ∂μ.P, ω ∈ valid C := by
    apply ae_all_iff.mpr; intro i
    filter_upwards [(μ.inv i).quasiMeasurePreserving.ae y] with ω hω
    have ht := ((tr (-i)).continuous.tendsto _).comp hω
    have e : tr i (site i) = site 0 := by simpa using tr_site i 0
    apply Tendsto.cauchySeq (x := tr (-i) (Q.val (env i ω)))
    apply ht.congr
    intro n
    change tr (-i) ((C n).val (env i ω) (site 0)) = _
    rw [← e,(goodF _).cov,tr_inv]
  obtain ⟨W,b,v⟩ := masked_sequence C (fun n => hb (p n))
  refine ⟨W,b,Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [ev,y,ensColumn_ae μ W] with ω good lim col
  exact col.trans (tendsto_nhds_unique (v ω good (site 0)) lim)

theorem ensMean_embed (c : ℝ) (j : Fin d) (t : ℝ) :
    (ensModelAction μ c j).mean t = ensEmbed μ (means c j t) := by
  rw [means,map_smul]; rfl

theorem ensProjection_field (c : ℝ) (j : Fin d) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ 2) ∧ ensEmbed μ W = (ensModelAction μ c j).Q := by
  apply ensRepresentative μ (fun n => means c j n) (fun n ω => andersonBound c j ω n)
  simpa only [ensMean_embed] using (ensModelAction μ c j).mean_limit

theorem ensField_integrable (A : BF d) (x : State d) :
    Integrable (fun ω => ‖A.val ω x‖^2) (μ.P) := by
  obtain ⟨C,b⟩ := (goodF A).bd
  refine Integrable.of_bound (((goodF A).meas x).norm.pow_const 2).aestronglyMeasurable
    ((C*‖x‖)^2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.val ω).le_of_opNorm_le (b ω) x) _

theorem ensGram_bound (A : BF d) (b : ∀ ω, ‖A.val ω‖ ≤ 4) :
    ‖ensEmbed μ (gram A)‖^2 ≤ 16 * ‖ensEmbed μ A‖^2 := by
  rw [ensHt_sq,ensHt_sq,ensTauSq,ensTauSq,← integral_const_mul]
  apply integral_mono (ensField_integrable μ (gram A) _)
    ((ensField_integrable μ A _).const_mul 16)
  intro ω
  have e : ‖ContinuousLinearMap.adjoint (A.val ω)‖ ≤ 4 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact b ω
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.adjoint (A.val ω)).le_of_opNorm_le e (A.val ω (site 0))) 2).trans_eq ?_
  rw [mul_pow]; norm_num

def ensRealise (c : ℝ) (j : Fin d) (W : BF d) (b : ∀ ω, ‖W.val ω‖ ≤ 2)
    (q : ensEmbed μ W = (ensModelAction μ c j).Q) :
    Realisation (μ.P) (ensModelAction μ c j) (andersonFlow c) (andersonAvg c j) W.val where
  events := ensTests μ c j
  square t := ensEmbed μ (gram (means c j t - W))
  b := 16
  rep i := by rw [← q,ensHt_sq,(goodF W).ensColumn μ i]
  column i t _ := by
    rw [ensMean_embed,← q,← map_sub,ensHt_sq,(goodF _).ensColumn μ i]; rfl
  bd t _ := by
    rw [ensMean_embed,← q,← map_sub]
    apply ensGram_bound
    intro ω
    change ‖andersonAvg c j ω t - W.val ω‖ ≤ 4
    exact (norm_sub_le _ _).trans ((add_le_add (andersonBound c j ω t) (b ω)).trans_eq
      (by norm_num))
  meas i t := ((goodF (means c j t - W)).meas (site i)).norm
  integ i t s := ensField_integrable μ
    ⟨_, (goodF (means c j t - W)).prod (regularU d c s)⟩ (site i)
  eval i t s _ _ ha := ensGram_pair μ c j i s ha (means c j t - W)

#print axioms ensProjection_field
#print axioms ensRealise
end Ballistic
