import Gao.Function
import Gao.EM
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The parameter variable of Gao's family

Only the Euler–Maclaurin identity on q ≥ 1 is used here. Translation by positive
integers brings arbitrary q > 0 into that range. The tail vanishes there, giving
the endpoint at one and strict decrease without differentiating in q.
-/

open Set Real Filter Topology MeasureTheory

noncomputable section
namespace Gao

private def emTail (q s : ℝ) :=
  q ^ (-s) / 2 + s * q ^ (-s - 1) / 12 + emRemainder q s

private theorem emMoment_vanish {s : ℝ} (hs : 0 < s) :
    Tendsto (fun q => emMoment q 0 s) atTop (𝓝 0) := by
  have he : -(s+3) < -1 := by linarith
  have ht : Tendsto (fun q : ℝ => -q ^ (-(s+3) + 1) / (-(s+3) + 1) / 20) atTop (𝓝 0) := by
    rw [show -(s+3) + 1 = -(s+2) by ring]
    simpa using (((tendsto_rpow_neg_atTop (by linarith : 0 < s + 2)).neg.div_const
      (-(s+2))).div_const 20)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [← integral_Ioi_rpow_of_lt he hq, ← integral_div, emMoment]
  refine norm_integral_le_of_norm_le (Integrable.div_const (integrableOn_Ioi_rpow_of_lt he hq) 20) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := Real.rpow_nonneg (hq.trans (mem_Ioi.mp hx)).le (-(s+3))
  rw [emKernel, pow_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_right (bernoulliThree_fract_bound _).le hp).trans_eq (by ring)

private theorem emTail_vanish {s : ℝ} (hs : 0 < s) :
    Tendsto (fun q => emTail q s) atTop (𝓝 0) := by
  have h₀ := (tendsto_rpow_neg_atTop hs).div_const 2
  have h₁ : Tendsto (fun q : ℝ => s * q ^ (-s - 1) / 12) atTop (𝓝 0) := by
    rw [show -s - 1 = -(s+1) by ring]
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < s+1)).const_mul s).div_const 12
  have h₂ := ((emMoment_vanish hs).const_mul (emP s)).neg
  simpa [emTail, emRemainder] using (h₀.add h₁).add h₂

private theorem psi_sub_log_vanish : Tendsto (fun q => psi q - log q) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds ?_ ?_
    (g := fun x : ℝ => -(1/x))
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := log_lt_psi_add_one hx
    rw [psi_add_one hx] at h
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact sub_nonpos.mpr (psi_lt_log hx).le

private theorem nat_shift_atTop (q : ℝ) : Tendsto (fun n : ℕ => q + n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b - q))] with n hn
  linarith

theorem F_at_zero {q : ℝ} (hq : 0 < q) :
    F q 0 = Real.eulerMascheroniConstant + 1/2 - q := by
  have h := F_eq_emModel (q := q + 1) (s := 0) (by linarith) (by norm_num)
  rw [F_shift hq, emModel_def (show 1 ≤ q+1 by linarith),
    show (2 : ℝ) - 0 = 1 + 1 by norm_num, psi_add_one zero_lt_one, psi_one] at h
  simp only [neg_zero, Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul,
    zero_mul, zero_div] at h
  linarith

theorem F_at_one {q : ℝ} (hq : 0 < q) :
    F q 1 = Real.eulerMascheroniConstant - psi q := by
  have hlim : Tendsto (fun x => F x 1 + psi x) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have ht := (psi_sub_log_vanish.add (emTail_vanish zero_lt_one)).const_add
      Real.eulerMascheroniConstant
    simp only [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [F_eq_emModel hx (by norm_num : (-1 : ℝ) < 1), emModel, ← intervalIntegral.integral_of_le hx,
      show (2 : ℝ) - 1 = 1 by norm_num, psi_one]
    simp only [Real.rpow_neg_one, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx),
      div_one, emTail]
    ring
  have he (n : ℕ) : F (q+n) 1 + psi (q+n) = F q 1 + psi q := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 < q + n := by positivity
      rw [Nat.cast_succ, ← add_assoc, F_shift hp, psi_add_one hp, Real.rpow_neg_one, one_div]
      linarith
  have hconst : Tendsto (fun _ : ℕ => F q 1 + psi q) atTop (𝓝 Real.eulerMascheroniConstant) :=
    (hlim.comp (nat_shift_atTop q)).congr' (Eventually.of_forall he)
  exact eq_sub_iff_add_eq.mpr (tendsto_nhds_unique tendsto_const_nhds hconst)

private theorem power_integral_mono {q r s : ℝ} (hqr : q ≤ r) :
    (∫ x in Ioc (1 : ℝ) q, x ^ (-s)) ≤ ∫ x in Ioc (1 : ℝ) r, x ^ (-s) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ (-s)) (Icc 1 r) := fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (zero_lt_one.trans_le hx.1).ne')).continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => x ^ (-s)) (Ioc 1 r) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine setIntegral_mono_set hi ?_ (Eventually.of_forall (Ioc_subset_Ioc le_rfl hqr))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact Real.rpow_nonneg (zero_lt_one.trans hx.1).le _

theorem F_param_strictAnti {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun q => F q s) (Ioi 0) := by
  intro q hq r hr hqr
  change 0 < q at hq
  change 0 < r at hr
  change F r s < F q s
  rcases hs.1.eq_or_lt with he | hp
  · rw [← he, F_at_zero hq, F_at_zero hr]; linarith
  let D := fun n : ℕ => F (q+n) s - F (r+n) s
  have hd : StrictAnti D := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hqn : 0 < q + n := by positivity
    have hrn : 0 < r + n := by positivity
    unfold D
    rw [Nat.cast_succ, ← add_assoc q, ← add_assoc r, F_shift hqn, F_shift hrn]
    linarith only [Real.rpow_lt_rpow_of_neg hqn (add_lt_add_left hqr (n : ℝ)) (neg_neg_of_pos hp)]
  have hlim : Tendsto (fun n : ℕ => emTail (q+n) s - emTail (r+n) s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_zero] using
      ((emTail_vanish hp).comp (nat_shift_atTop q)).sub ((emTail_vanish hp).comp (nat_shift_atTop r))
  have hd1 : 0 ≤ D 1 := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn': (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hqn : 1 ≤ q + n := by linarith
    have hrn : 1 ≤ r + n := by linarith
    have hns : -1 < s := by linarith
    refine le_trans ?_ (hd.antitone hn)
    unfold D emTail
    rw [F_eq_emModel hqn hns, F_eq_emModel hrn hns, emModel, emModel]
    linarith only [power_integral_mono (s := s) (show q + n ≤ r + n by linarith)]
  have hh := hd1.trans_lt (hd Nat.zero_lt_one)
  simpa [D, sub_pos] using hh

/-- The finite difference obtained by shifting n times is continuous in q.
The proof uses just a finite number of ordinary powers. -/
private theorem shift_difference_continuous {q : ℝ} (hq : 0 < q) (s : ℝ) (n : ℕ) :
    ContinuousAt (fun x : ℝ => F x s - F (x+n) s) q := by
  induction n with
  | zero => simp; exact continuousAt_const
  | succ n ih =>
    have hp : 0 < q + n := by positivity
    have hd : ContinuousAt (fun x : ℝ => (x + n) ^ (-s)) q :=
      (show ContinuousAt (fun x : ℝ => x + n) q from continuousAt_id.add continuousAt_const).rpow_const (Or.inl hp.ne')
    refine (ih.add hd).congr ?_
    filter_upwards [eventually_gt_nhds hq] with x hx
    rw [Nat.cast_succ, ← add_assoc x, F_shift (show 0 < x + n by positivity)]
    ring

/-- For fixed s > 0 the oscillation left over after n shifts is bounded by
(q+n)^(-s), by monotonicity and a single unit shift. At zero the endpoint
formula supplies continuity directly. -/
theorem F_param_continuousAt {q s : ℝ} (hq : 0 < q) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun x => F x s) q := by
  rcases hs.1.eq_or_lt with he | hp
  · rw [← he]
    have hc : ContinuousAt (fun x : ℝ => Real.eulerMascheroniConstant + 1/2 - x) q :=
      continuousAt_const.sub continuousAt_id
    refine hc.congr ?_
    filter_upwards [eventually_gt_nhds hq] with x hx using (F_at_zero hx).symm
  have hm := (F_param_strictAnti hs).antitoneOn
  have ht : Tendsto (fun n : ℕ => (q+n) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp (nat_shift_atTop q)
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro m hm'
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds (sub_pos.mpr hm'))).exists
    have hqn : 0 < q + n := by positivity
    have hl : m - F (q+n+1) s < F q s - F (q+n) s := by
      rw [F_shift hqn]
      linarith
    have hd := (shift_difference_continuous hq s n).eventually (eventually_gt_nhds hl)
    filter_upwards [hd, eventually_gt_nhds hq, eventually_lt_nhds (show q < q+1 by linarith)]
      with x hx hx0 hx1
    have hb : F (q+n+1) s ≤ F (x+n) s :=
      hm (show 0 < x+n by positivity) (show 0 < q+n+1 by positivity) (by linarith)
    change m - F (q+n+1) s < F x s - F (x+n) s at hx
    linarith
  · intro M hM
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds (sub_pos.mpr hM))).exists
    have hqn : 0 < q + n := by positivity
    have hu : F q s - F (q + ((n+1 : ℕ) : ℝ)) s < M - F (q+n) s := by
      rw [Nat.cast_succ, ← add_assoc, F_shift hqn]
      linarith
    have hd := (shift_difference_continuous hq s (n+1)).eventually (eventually_lt_nhds hu)
    filter_upwards [hd, eventually_gt_nhds hq, eventually_gt_nhds (show q-1 < q by linarith)]
      with x hx hx0 hx1
    have hb : F (x+((n+1 : ℕ) : ℝ)) s ≤ F (q+n) s :=
      hm hqn (show 0 < x+((n+1 : ℕ) : ℝ) by positivity) (by rw [Nat.cast_succ]; linarith)
    change F x s - F (x+((n+1 : ℕ) : ℝ)) s < M - F (q+n) s at hx
    linarith

/-- Separate continuity plus parameter monotonicity, including both endpoints. -/
theorem F_joint_continuous :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi 0 ×ˢ Icc 0 1) := by
  rintro ⟨q,s⟩ ⟨hq, hs⟩
  change 0 < q at hq
  change s ∈ Icc (0 : ℝ) 1 at hs
  have hc := F_param_continuousAt hq hs
  have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (q,s) := continuous_fst.continuousAt
  have hsnd (r : ℝ) : ContinuousAt (fun p : ℝ × ℝ => F r p.2) (q,s) :=
    (analyticAt_F_unit r hs).continuousAt.comp (f := fun p : ℝ × ℝ => p.2) (x := (q,s)) continuous_snd.continuousAt
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro m hm
    change m < F q s at hm
    have hr : ∀ᶠ r in 𝓝[>] q, m < F r s :=
      (hc.eventually (eventually_gt_nhds hm)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hmr, hqr⟩ := (hr.and self_mem_nhdsWithin).exists
    change q < r at hqr
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hfst.eventually (eventually_lt_nhds hqr),
      (hsnd r).eventually (eventually_gt_nhds hmr)] with p hp1 hp2 hp
    exact lt_trans hp2 (F_param_strictAnti hp.2 hp.1 (hq.trans hqr) hp1)
  · intro M hM
    change F q s < M at hM
    have hr : ∀ᶠ r in 𝓝[<] q, F r s < M ∧ 0 < r :=
      ((hc.eventually (eventually_lt_nhds hM)).and (eventually_gt_nhds hq)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨r, ⟨hrM, hr0⟩, hrq⟩ := (hr.and self_mem_nhdsWithin).exists
    change r < q at hrq
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hfst.eventually (eventually_gt_nhds hrq),
      (hsnd r).eventually (eventually_lt_nhds hrM)] with p hp1 hp2 hp
    exact lt_trans (F_param_strictAnti hp.2 hr0 hp.1 hp1) hp2

end Gao

