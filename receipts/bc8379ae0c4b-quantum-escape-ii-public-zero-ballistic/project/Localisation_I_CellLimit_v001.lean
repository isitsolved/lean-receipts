module
public import Localisation_I_CellTests_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

variable {d : Spec}
theorem speed_nn (j : Fin d.dim) : 0 ≤ speed j := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)


theorem strong_exists (j : Fin d.dim) (B : ℕ → Op (Index d)) (hb : ∀ n, ‖B n‖ ≤ speed j)
    (hs : ∀ i, CauchySeq fun n => B n (site i)) :
    ∃ V : Op (Index d), ‖V‖ ≤ speed j ∧ ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (V x)) := by
  let R := fun p : ℕ × ℕ => B p.1 - B p.2
  have hd : ∀ x ∈ Submodule.span ℂ (range (@site (Index d) _)),
      Tendsto (fun p => R p x) atTop (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [dist_eq_norm] using! cauchySeq_iff_tendsto_dist_atTop_0.mp (hs i)
    | zero => simp
    | add x y _ _ ha hb => simpa only [map_add,zero_add] using ha.add hb
    | smul a x _ ha => simpa only [map_smul,smul_zero] using ha.const_smul a
  have hh : ∀ x, CauchySeq fun n => B n x := by
    intro x
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    simp only [dist_eq_norm]
    apply tendsto_zero_iff_norm_tendsto_zero.mp
    refine extendZero (g := fun p u => R p u) siteDense (show (0:ℝ) ≤ speed j + speed j from add_nonneg (speed_nn j) (speed_nn j)) ?_ hd x
    intro p u v
    rw [← map_sub]
    exact (R p).le_of_opNorm_le ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) _
  choose V hv using fun x => cauchySeq_tendsto_of_complete (hh x)
  let L : Vec d →ₗ[ℂ] Vec d :=
    { toFun := V
      map_add' := fun x y => tendsto_nhds_unique (hv (x+y))
        (by simpa only [map_add] using (hv x).add (hv y))
      map_smul' := fun z x => tendsto_nhds_unique (hv (z • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hv x).const_smul z) }
  have b (x) : ‖L x‖ ≤ speed j*‖x‖ := le_of_tendsto (hv x).norm
    (Eventually.of_forall fun n => (B n).le_of_opNorm_le (hb n) x)
  exact ⟨L.mkContinuous (speed j) b,L.mkContinuous_norm_le (speed_nn j) b,hv⟩

def valid (B : ℕ → BF d) : Set (World d) :=
  {ω | ∀ i, CauchySeq fun n => (B n).val ω (site i)}

theorem valid_meas (B : ℕ → BF d) : MeasurableSet (valid B) := by
  unfold valid
  simp only [cauchySeq_iff_tendsto_dist_atTop_0,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_tendsto _ fun p =>
    ((goodF (B p.1)).meas (site i)).dist ((goodF (B p.2)).meas (site i))

theorem valid_tr (B : ℕ → BF d) (ω : World d) (a : Index d) (h : ω ∈ valid B) :
    env a ω ∈ valid B := by
  intro i
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (h (i+a))
  have e : (fun n => (B n).val (env a ω) (site i)) =
      fun n => tr a ((B n).val ω (site (i+a))) := by
    funext n
    rw [← (goodF (B n)).cov,tr_site]
  rw [e]; exact (((tr a).continuous.tendsto y).comp hy).cauchySeq

theorem masked_sequence (j : Fin d.dim) (B : ℕ → BF d) (hb : ∀ n ω, ‖(B n).val ω‖ ≤ speed j) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ speed j) ∧
      ∀ ω ∈ valid B, ∀ x, Tendsto (fun n => (B n).val ω x) atTop (𝓝 (W.val ω x)) := by
  classical
  let C : ℕ → Field d := fun n ω => if ω ∈ valid B then (B n).val ω else 0
  have b (ω) (n) : ‖C n ω‖ ≤ speed j := by
    dsimp [C]; split
    · exact hb _ _
    · simpa only [norm_zero] using speed_nn j
  have h (ω) (i) : CauchySeq fun n => C n ω (site i) := by
    by_cases hω : ω ∈ valid B
    · simpa only [C,ite_eq_left hω] using hω i
    · simp only [C,ite_eq_right hω]; exact tendsto_const_nhds.cauchySeq
  choose V v using fun ω => strong_exists j (fun n => C n ω) (b ω) (h ω)
  have k (n) : Cov (C n) := by
    intro a ω x
    have e : env a ω ∈ valid B ↔ ω ∈ valid B :=
      ⟨fun hh => by simpa only [env_add,neg_add_cancel,env_zero] using (valid_tr B (env a ω) (-a) hh),valid_tr B ω a⟩
    by_cases hω : ω ∈ valid B
    · simp only [C,ite_eq_left hω,ite_eq_left (e.mpr hω)]; exact (goodF (B n)).cov _ _ _
    · simp [C,hω,e]
  have reg : Reg V := by
    refine ⟨?_,?_,speed j,fun ω => (v ω).1⟩
    · intro a ω x
      refine tendsto_nhds_unique ((v (env a ω)).2 (tr a x)) ?_
      apply (((tr a).continuous.tendsto _).comp ((v ω).2 x)).congr
      intro n; exact (k n a ω x).symm
    · intro x
      apply measurable_of_tendsto_metrizable (f := fun n ω => C n ω x)
      · intro n
        have e : (fun ω => C n ω x) = (valid B).indicator (fun ω => (B n).val ω x) := by
          funext ω; by_cases hω : ω ∈ valid B <;> simp [C,hω]
        rw [e]; exact ((goodF (B n)).meas _).indicator (valid_meas B)
      · exact tendsto_pi_nhds.mpr fun ω => (v ω).2 x
  refine ⟨⟨V,reg⟩,fun ω => (v ω).1,fun ω hω x => ?_⟩
  simpa only [C,ite_eq_left hω] using (v ω).2 x

variable (μ : Ensemble d)
theorem ensRepresentative (j : Fin d.dim) (B : ℕ → BF d) (hb : ∀ n ω, ‖(B n).val ω‖ ≤ speed j)
    (Q : ensHT μ) (h : Tendsto (fun n => ensEmbed μ (B n)) atTop (𝓝 Q)) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ speed j) ∧ ensEmbed μ W = Q := by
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
  obtain ⟨W,b,v⟩ := masked_sequence j C (fun n => hb (p n))
  refine ⟨W,b,Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [ev,y,ensColumn_ae μ W] with ω good lim col
  exact col.trans (tendsto_nhds_unique (v ω good (site 0)) lim)

theorem ensMean_embed (c : ℝ) (j : Fin d.dim) (t : ℝ) :
    (ensModelAction μ c j).mean t = ensEmbed μ (means c j t) := by
  rw [means,map_smul]; rfl

theorem ensProjection_field (c : ℝ) (j : Fin d.dim) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ speed j) ∧ ensEmbed μ W = (ensModelAction μ c j).Q := by
  apply ensRepresentative μ j (fun n => means c j n) (fun n ω => avgBound c j ω n)
  simpa only [ensMean_embed] using (ensModelAction μ c j).mean_limit

theorem ensField_integrable (A : BF d) (x : Vec d) :
    Integrable (fun ω => ‖A.val ω x‖^2) (μ.P) := by
  obtain ⟨C,b⟩ := (goodF A).bd
  refine Integrable.of_bound (((goodF A).meas x).norm.pow_const 2).aestronglyMeasurable
    ((C*‖x‖)^2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.val ω).le_of_opNorm_le (b ω) x) _

theorem ensGram_bound (j : Fin d.dim) (A : BF d) (b : ∀ ω, ‖A.val ω‖ ≤ speed j + speed j) :
    ‖ensEmbed μ (gram A)‖^2 ≤ ((speed j + speed j)^2) * ‖ensEmbed μ A‖^2 := by
  rw [ensHt_sq,ensHt_sq,ensTauSq,ensTauSq,← integral_const_mul]
  apply integral_mono (ensField_integrable μ (gram A) _)
    ((ensField_integrable μ A _).const_mul ((speed j + speed j)^2))
  intro ω
  have e : ‖ContinuousLinearMap.adjoint (A.val ω)‖ ≤ speed j + speed j := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact b ω
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.adjoint (A.val ω)).le_of_opNorm_le e (A.val ω (site 0))) 2).trans_eq ?_
  rw [mul_pow]

def ensRealise (c : ℝ) (j : Fin d.dim) (W : BF d) (b : ∀ ω, ‖W.val ω‖ ≤ speed j)
    (q : ensEmbed μ W = (ensModelAction μ c j).Q) :
    Realisation (μ.P) (ensModelAction μ c j) (flow c) (avg c j) W.val where
  events := ensTests μ c j
  square t := ensEmbed μ (gram (means c j t - W))
  b := ((speed j + speed j)^2)
  rep i := by rw [← q,ensHt_sq,(goodF W).ensColumn μ i]
  column i t _ := by
    rw [ensMean_embed,← q,← map_sub,ensHt_sq,(goodF _).ensColumn μ i]; rfl
  bd t _ := by
    rw [ensMean_embed,← q,← map_sub]
    apply ensGram_bound μ j
    intro ω
    change ‖avg c j ω t - W.val ω‖ ≤ speed j + speed j
    exact (norm_sub_le _ _).trans (add_le_add (avgBound c j ω t) (b ω))
  meas i t := ((goodF (means c j t - W)).meas (site i)).norm
  integ i t s := ensField_integrable μ
    ⟨_, (goodF (means c j t - W)).prod (regularU d c s)⟩ (site i)
  eval i t s _ _ ha := ensGram_pair μ c j i s ha (means c j t - W)

#print axioms ensRealise
#print axioms ensProjection_field
end Ballistic.Cell
