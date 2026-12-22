module
public import Localisation_I_AlmostSure_v001
public import Localisation_I_Elimination_v001
/-!
# From averaged increments and trace-square pairings to pointwise convergence
-/
@[expose] public section
noncomputable section
namespace Ballistic.Dual
open Finset MeasureTheory Filter
open scoped RealInnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
theorem telescope (d : ℕ → H) (m n : ℕ) :
    ∑ k ∈ range n, (d (m+k) - d k) = ∑ k ∈ range m, (d (n+k) - d k) := by
  have h := sum_range_add d m n
  rw [add_comm m n, sum_range_add d n m] at h
  rw [sum_sub_distrib,sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using h.symm

theorem blockSquare {m n : ℕ} (d : ℕ → H) (g : ℕ → ℝ) {L ε : ℝ} (hm : 0 < m)
    (hl : 0 ≤ L) (he : 0 < ε) (large : 4*m*L ≤ n*ε)
    (hd : ∀ k : ℕ, ‖d k‖ ≤ k*L)
    (hlip : ∀ k : ℕ, ‖d (n+k) - d n‖ ≤ k*L)
    (hinc : ∀ k, ‖d (m+k) - d k‖ = m*g k)
    (big : n*ε ≤ ‖d n‖) : (n:ℝ)*(ε^2/4) ≤ ∑ k ∈ range n, (g k)^2 := by
  have aux : ∀ k ∈ range m, ‖d n - (d (n+k) - d k)‖ ≤ 2*m*L := by
    intro k hk
    rw [← sub_add]
    have hkr : (k:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hk).le
    linarith [norm_add_le (d n - d (n+k)) (d k), norm_sub_rev (d n) (d (n+k)),
      hlip k,hd k,mul_le_mul_of_nonneg_right hkr hl]
  have b := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ aux)
  rw [sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    nsmul_eq_mul, ← telescope] at b
  have up := (norm_sub_norm_le _ _).trans b
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg m)] at up
  have lo := norm_sum_le (range n) (fun k => d (m+k) - d k)
  simp only [hinc,← mul_sum] at lo
  have tot : (n:ℝ)*ε/2 ≤ ∑ k ∈ range n, g k := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
    linarith [mul_le_mul_of_nonneg_left large (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left big (Nat.cast_nonneg m)]
  have sq := sum_le_sum (s := range n)
    (fun k _ => show ε*g k - ε^2/4 ≤ (g k)^2 by linarith [sq_nonneg (g k - ε/2)])
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at sq
  linarith [mul_le_mul_of_nonneg_left tot he.le]

/-- For time direction σ, take d(t)=t (C(σt)-V)x and
a(t,s)=‖(C(σt)-V)U(σs)x‖. Only nonnegative times are used. -/
structure Increments (L : ℝ) (d : ℝ → H) (a : ℝ → ℝ → ℝ) : Prop where
  zero : d 0 = 0
  bounded : ∀ t s, 0 ≤ t → 0 ≤ s → 0 ≤ a t s ∧ a t s ≤ L
  eq : ∀ t s, 0 ≤ t → 0 ≤ s → ‖d (t+s) - d s‖ = t * a t s

variable {d : ℝ → H} {a : ℝ → ℝ → ℝ} {L : ℝ}
omit [NormedSpace ℝ H] in
theorem Increments.origin (h : Increments L d a) {t : ℝ} (ht : 0 ≤ t) :
    ‖d t‖ = t * a t 0 := by simpa [h.zero] using h.eq t 0 ht le_rfl

omit [NormedSpace ℝ H] in
theorem Increments.lip (h : Increments L d a) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖d (t+s) - d s‖ ≤ t * L := by
  rw [h.eq _ _ ht hs]; exact mul_le_mul_of_nonneg_left (h.bounded t s ht hs).2 ht

theorem Increments.block (h : Increments L d a) {m n : ℕ} {ε : ℝ}
    (hm : 0 < m) (he : 0 < ε) (large : 4*m*L ≤ n*ε)
    (big : ε ≤ a n 0) : (n:ℝ)*(ε^2/4) ≤ ∑ k ∈ range n, (a m k)^2 := by
  have nn : 0 ≤ L := le_trans (h.bounded 0 0 le_rfl le_rfl).1 (h.bounded 0 0 le_rfl le_rfl).2
  apply blockSquare (fun k => d k) (fun k => a m k) hm nn he large
  · intro k; rw [h.origin (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.bounded _ _ (by positivity) le_rfl).2 (by positivity)
  · intro k; rw [add_comm,Nat.cast_add]; exact h.lip (by positivity) (by positivity)
  · intro k; rw [Nat.cast_add]; exact h.eq _ _ (by positivity) (by positivity)
  · rw [h.origin (by positivity)]; exact mul_le_mul_of_nonneg_left big (by positivity)

omit [NormedSpace ℝ H] in
theorem Increments.realTimes (h : Increments L d a)
    (seq : Tendsto (fun n : ℕ => a (n+1:ℝ) 0) atTop (𝓝 0)) :
    Tendsto (fun t => a t 0) atTop (𝓝 0) := by
  have nn : 0 ≤ L := le_trans (h.bounded 0 0 le_rfl le_rfl).1 (h.bounded 0 0 le_rfl le_rfl).2
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have half := half_pos he
  have aux := (seq.comp (tendsto_nat_floor_atTop (α := ℝ))).eventually (gt_mem_nhds half)
  filter_upwards [aux,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop ((L+ε/2)/(ε/2))] with t ht ht0 ht1
  let r : ℝ := ⌊t⌋₊ + 1
  have hr : t < r := Nat.lt_floor_add_one _
  have hrt : r - t ≤ 1 := by unfold r; linarith [Nat.floor_le ht0.le]
  have b := h.lip (sub_nonneg.mpr hr.le) ht0.le
  rw [sub_add_cancel] at b
  have u := (norm_sub_norm_le (d t) (d r))
  rw [norm_sub_rev, h.origin ht0.le, h.origin (ht0.trans hr).le] at u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h.bounded t 0 ht0.le le_rfl).1]
  change a r 0 < ε/2 at ht
  rw [div_lt_iff₀ half] at ht1
  apply lt_of_mul_lt_mul_left _ ht0.le
  linarith [mul_lt_mul_of_pos_left ht (ht0.trans hr),
    mul_le_mul_of_nonneg_right hrt nn, mul_le_mul_of_nonneg_right hrt half.le]

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trace data for one column. z m represents the square of the length m+1
average of the residual current. The convergence input is mean square only. -/
structure TraceData (T : EventTests P E) (a : Ω → ℝ → ℝ → ℝ) where
  z : ℕ → E
  b : ℝ
  mean : Tendsto (fun m : ℕ => ∫ ω, (a ω (m+1:ℝ) 0)^2 ∂P) atTop (𝓝 0)
  bound : ∀ m : ℕ, ‖z m‖^2 ≤ b * ∫ ω, (a ω (m+1:ℝ) 0)^2 ∂P
  measurable : ∀ n : ℕ, Measurable (fun ω => a ω (n+1:ℝ) 0)
  integ : ∀ m k : ℕ, Integrable (fun ω => (a ω (m+1:ℝ) k)^2) P
  pairing : ∀ m k : ℕ, ∀ A, MeasurableSet A →
    ⟪T.q A k,z m⟫ = ∫ ω in A, (a ω (m+1:ℝ) k)^2 ∂P

variable {T : EventTests P E} {a : Ω → ℝ → ℝ → ℝ} {d : Ω → ℝ → H}

theorem TraceData.small (r : TraceData T a)
    (inc : ∀ᵐ ω ∂P, Increments L (d ω) (a ω)) :
    Small T (fun n ω => a ω (n+1:ℝ) 0) := by
  intro ε he η hη
  have hlim := r.mean.const_mul r.b
  rw [mul_zero] at hlim
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨r.z m,(r.bound m).trans_lt hm,?_⟩
  have hn : Tendsto (fun n : ℕ => (n+1:ℝ)*ε) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const he
  filter_upwards [hn.eventually (eventually_ge_atTop (4*(m+1:ℝ)*L))] with n hN
  intro A hA sub
  have hi : ∀ k ∈ range (n+1), Integrable (fun ω => (a ω (m+1:ℝ) k)^2) (P.restrict A) :=
    fun k _ => (r.integ m k).integrableOn
  have hh : ∀ᵐ ω ∂P.restrict A, (n+1:ℝ)*(ε^2/4) ≤
      ∑ k ∈ range (n+1), (a ω (m+1:ℝ) k)^2 := by
    filter_upwards [ae_restrict_of_ae inc,ae_restrict_mem hA] with ω hω ha
    have hb : ε ≤ a ω (n+1:ℝ) 0 := sub ha
    simpa only [Nat.cast_add, Nat.cast_one] using hω.block (m := m+1) (n := n+1)
      (by omega) he (by push_cast; exact hN) (by push_cast; exact hb)
  have int := integral_mono_ae (integrable_const _) (integrable_finsetSum _ hi) hh
  rw [setIntegral_const,smul_eq_mul,integral_finsetSum _ hi] at int
  rw [avg,real_inner_smul_left,sum_inner,le_inv_mul_iff₀ (by positivity)]
  simp only [r.pairing _ _ A hA]
  linarith

theorem TraceData.converges (r : TraceData T a)
    (inc : ∀ᵐ ω ∂P, Increments L (d ω) (a ω)) (hn : ∀ t ω, 0 ≤ a ω t 0) :
    ∀ᵐ ω ∂P, Tendsto (fun t => a ω t 0) atTop (𝓝 0) := by
  have hd := (r.small inc).ae r.measurable (fun _ _ => hn _ _)
  filter_upwards [hd,inc] with ω h hω
  exact hω.realTimes h

#print axioms TraceData.converges
end Ballistic.Dual
