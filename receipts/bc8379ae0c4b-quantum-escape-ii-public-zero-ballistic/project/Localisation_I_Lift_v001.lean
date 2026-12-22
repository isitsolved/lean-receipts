module
public import Localisation_I_Trace_v001
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
/-!
# Derive invariance and the representative norm bound
The common trace estimate selects one cofinal sequence for every column.
An arbitrary real time shift has a bounded endpoint error in the displacement.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ENNReal ComplexInnerProductSpace

variable {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {a : Action E}

theorem summableErrors {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) P)
    (hn : ∀ n ω, 0 ≤ f n ω)
    (hi : Summable fun n => ∫ ω, f n ω ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have e : ∀ n, eLpNorm (f n) 1 P = ENNReal.ofReal (∫ ω, f n ω ∂P) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hf n) (Eventually.of_forall (hn n))]
    simp only [Real.eNorm_eq_ofReal (hn n _)]
  have he : ∑' n, eLpNorm (f n) 1 P ≠ ∞ := by
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hi]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl he] with ω h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h.tendsto_atTop_zero

variable [DecidableEq ι] {U : Ω → Flow (Space ι) K}
    {C : Ω → ℝ → Op ι} {W : Ω → Op ι} {B : ℝ}

theorem Realisation.extract [Countable ι] (h : Realisation P a U C W) :
    ∃ p : ℕ → ℝ, Tendsto p atTop atTop ∧ (∀ k, 0 < p k) ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => (C ω (p k) - W ω) (site i)) atTop (𝓝 0) := by
  have pick : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
      ‖a.mean (1*(n+1:ℝ)) - a.Q‖^2 < (1/2:ℝ)^k := by
    intro k
    exact ((eventually_ge_atTop k).and
      ((a.signed_error 1 (by simp)).eventually (gt_mem_nhds (by positivity)))).exists
  choose n hn he using pick
  let p := fun k => 1*(n k+1:ℝ)
  have hp : ∀ k, 0 < p k := by intro k; unfold p; positivity
  have top : Tendsto p atTop atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro k; unfold p; rw [one_mul]
    exact (Nat.cast_le.mpr (hn k)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨p,top,hp,ae_all_iff.mpr fun i => ?_⟩
  let f := fun k ω => ‖(C ω (p k) - W ω) (site i)‖^2
  have hf : ∀ k, Integrable (f k) P := by
    intro k; simpa only [f,Flow.init] using h.integ i (p k) 0
  have hs : Summable fun k => ∫ ω, f k ω ∂P := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => sq_nonneg _))
      ?_ (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro k
    exact (h.column i (p k) (hp k).ne').symm.le.trans (he k).le
  filter_upwards [summableErrors hf (fun _ _ => sq_nonneg _) hs] with ω hw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [f,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hw.sqrt

variable {F : Flow (Space ι) K} {A : ℝ → Op ι} {V : Op ι} {X : ι → ℝ}

theorem subsequenceStrong {p : ℕ → ℝ} (bd : ∀ t, ‖A t‖ ≤ B)
    (h : ∀ i, Tendsto (fun k => (A (p k) - V) (site i)) atTop (𝓝 0)) :
    ∀ x, Tendsto (fun k => A (p k) x) atTop (𝓝 (V x)) := by
  have hd : ∀ x ∈ Submodule.span ℂ (range (@site ι _)),
      Tendsto (fun k => (A (p k) - V) x) atTop (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ ha hb => simpa only [map_add,zero_add] using ha.add hb
    | smul a x _ ha => simpa only [map_smul,smul_zero] using ha.const_smul a
  have hb := (norm_nonneg _).trans (bd 0)
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  refine extendZero (g := fun k u => (A (p k) - V) u) siteDense
    (add_nonneg hb (norm_nonneg V)) ?_ hd x
  intro k u v
  rw [← map_sub]
  exact (A (p k) - V).le_of_opNorm_le
    ((norm_sub_le _ _).trans (add_le_add_left (bd _) _)) _

omit [DecidableEq ι] in
theorem PositionIdentity.swapBound (pos : PositionIdentity X F A) (g : GroupLaw F)
    (bd : ∀ t, ‖A t‖ ≤ B) {x : Space ι} (hx : x ∈ dom X)
    (s t : ℝ) (ht : 0 < t) :
    ‖A t (F.U s x) - F.U s (A t x)‖ ≤ t⁻¹ * (|s| * (B*‖x‖) + |s| * (B*‖x‖)) := by
  let D := fun r : ℝ => r • A r x
  have hs : ‖D s‖ ≤ |s| * (B*‖x‖) := by
    rw [show D s = s • A s x from rfl,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((A s).le_of_opNorm_le (bd _) _) (abs_nonneg _)
  have hi : ‖D (t+s) - D t‖ ≤ |s| * (B*‖x‖) := by
    rw [add_comm,← F.norm t]
    unfold D
    rw [pos.cocycle g hx,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((A s).le_of_opNorm_le (bd _) _).trans_eq (by rw [F.norm])
  rw [le_inv_mul_iff₀ ht]
  conv_lhs => lhs; rw [← abs_of_pos ht,← Real.norm_eq_abs]
  rw [← norm_smul]
  rw [smul_sub,← pos.cocycle g hx t s,← (F.U s).map_smul_of_tower t (A t x),
    ← map_sub,F.norm,sub_right_comm]
  exact norm_sub_le_of_le hi hs

theorem PositionIdentity.limitComm (pos : PositionIdentity X F A) (g : GroupLaw F)
    (bd : ∀ t, ‖A t‖ ≤ B) {p : ℕ → ℝ} (pt : Tendsto p atTop atTop)
    (hp : ∀ k, 0 < p k) (h : ∀ x, Tendsto (fun k => A (p k) x) atTop (𝓝 (V x))) :
    ∀ s x, V (F.U s x) = F.U s (V x) := by
  intro s
  apply funext_iff.mp
  refine Continuous.ext_on (domDense X) (by fun_prop) (by fun_prop) ?_
  intro x hx
  have l := (h (F.U s x)).sub (((F.U s).continuous.tendsto _).comp (h x))
  have z : Tendsto (fun k => A (p k) (F.U s x) - F.U s (A (p k) x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => pos.swapBound g bd hx s (p k) (hp k))
    simpa using ((tendsto_inv_atTop_zero.comp pt).mul_const
      (|s| * (B*‖x‖) + |s| * (B*‖x‖)))
  exact sub_eq_zero.mp (tendsto_nhds_unique l z)

theorem Realisation.invariant [Countable ι] (h : Realisation P a U C W)
    (good : ∀ᵐ ω ∂P, PositionIdentity X (U ω) (C ω) ∧ GroupLaw (U ω) ∧
      ∀ t, ‖C ω t‖ ≤ B) :
    ∀ᵐ ω ∂P, (∀ t x, W ω ((U ω).U t x) = (U ω).U t (W ω x)) ∧
      ∀ t, ‖C ω t - W ω‖ ≤ B+B := by
  obtain ⟨p,pt,hp,all⟩ := h.extract
  filter_upwards [all,good] with ω hw g
  have b := g.2.2
  have v := subsequenceStrong b hw
  have hb : ‖W ω‖ ≤ B := by
    apply (W ω).opNorm_le_bound ((norm_nonneg _).trans (b 0))
    exact fun x => le_of_tendsto (v x).norm
      (Eventually.of_forall fun k => (C ω (p k)).le_of_opNorm_le (b _) x)
  exact ⟨g.1.limitComm g.2.1 b pt hp v,fun t =>
    (norm_sub_le _ _).trans (add_le_add (b t) hb)⟩

/-- Conditional i.i.d. result. The evolution, current,
trace Hilbert action, finite-time column identities and uniform current bound
are hypotheses of this theorem. -/
theorem andersonFromTrace {d : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    {U : (Lattice d → ℝ) → Flow (Space (Lattice d)) K}
    {C : Fin d → (Lattice d → ℝ) → ℝ → Op (Lattice d)}
    {W : Fin d → (Lattice d → ℝ) → Op (Lattice d)} {B : Fin d → ℝ}
    (a : Fin d → Action E)
    (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0)
    (meas : ∀ t x i, Measurable (fun ω => (U ω).U t x i))
    (trace : ∀ j, Realisation (Measure.infinitePi (fun _ : Lattice d => μ))
      (a j) U (C j) (W j))
    (good : ∀ᵐ ω ∂Measure.infinitePi (fun _ : Lattice d => μ),
      Solves (U ω) (dom (potential c ω)) (ham (hopping d) c ω) ∧
      ∀ j, PositionIdentity (coordinate j) (U ω) (C j ω) ∧ ∀ t, ‖C j ω t‖ ≤ B j) :
    (∀ j, (a j).Q = 0) ∧
    Conclusion (Measure.infinitePi (fun _ : Lattice d => μ)) coordinate U C W := by
  have inv := ae_all_iff.mpr fun j => (trace j).invariant (X := coordinate j)
    (B := B j) (good.mono fun ω h =>
      ⟨(h.2 j).1,h.1.groupLaw (domDense _) (by
        intro x hx y hy
        rw [ham,ham,inner_add_left,inner_add_right,hopSymm,diagSymm _ x hx y hy]),(h.2 j).2⟩)
  apply conditionalTheoremI (B := fun j => B j + B j) a nd hc meas trace
  filter_upwards [good,inv] with ω h i
  exact ⟨h.1,fun j => ⟨(h.2 j).1,i j⟩⟩

#print axioms Realisation.invariant
#print axioms andersonFromTrace
end Ballistic
