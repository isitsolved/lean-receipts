import Localisation_II_Crossings_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Cancellation after clipping

Shift the integral by half a period. The phase changes sign. Translation
continuity handles the fixed L¹ factor. The varying polynomial can make
a large change only near one of the controlled crossings.
-/

namespace LocalisationII

def phase (t x : ℝ) : ℂ := Complex.exp (((-t*x : ℝ) : ℂ) * Complex.I)

theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_cont (t : ℝ) : Continuous (phase t) := by unfold phase; fun_prop

theorem phase_flip {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    phase t (x + π/t) = -phase t x := by
  have e : -t * (x + π/t) = -t * x + -π := by field_simp; ring
  rw [phase, e, Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul (π : ℂ),
    Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one, phase]

theorem translation_L1 {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun s : ℝ => ∫ x, ‖g (x+s) - g x‖) (𝓝 0) (𝓝 0) := by
  let T : ℝ → C(ℝ, ℝ) := fun s => ⟨fun x => x + s, by fun_prop⟩
  have hm (s : ℝ) : MeasurePreserving (T s) volume volume := measurePreserving_add_right _ s
  have hc : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.add continuous_fst)
  let G := hg.toL1 g
  let H := fun s => Lp.compMeasurePreserving (T s) (hm s) G
  have hH : Continuous H :=
    (continuous_const (y := G)).compMeasurePreservingLp hc hm (by norm_num)
  have he (s : ℝ) : ⇑(H s) =ᵐ[volume] fun x => g (x+s) :=
    (Lp.coeFn_compMeasurePreserving G (hm s)).trans
      ((hm s).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1)
  have he' : H 0 = G := by
    apply Lp.ext
    exact (he 0).trans (by simp only [add_zero]; exact hg.coeFn_toL1.symm)
  have hh : Tendsto (fun s => ‖H s - G‖) (𝓝 0) (𝓝 0) := by
    simpa only [he', sub_self, norm_zero] using
      ((hH.tendsto 0).sub (tendsto_const_nhds (x := G))).norm
  refine hh.congr' (Eventually.of_forall fun s => ?_)
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (H s) G, he s, hg.coeFn_toL1] with x hx h₁ h₂
  change G x = g x at h₂
  simp only [hx, Pi.sub_apply, h₁, h₂]

def wave (t : ℝ) (g b : ℝ → ℂ) (x : ℝ) : ℂ :=
  phase t x * g x * conj (b x)

def clipped (L : ℝ) (p : ℂ[X]) (x : ℝ) : ℂ := cap L (val p x)

theorem clipped_int {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ)
    {L : ℝ} (hL : 0 ≤ L) (p : ℂ[X]) (t : ℝ) :
    Integrable (wave t g (clipped L p)) μ := by
  have hc : Continuous (clipped L p) := (cap_cont L).comp (val_cont p)
  exact (hg.bdd_mul (phase_cont t).aestronglyMeasurable
    (Eventually.of_forall fun x => (phase_norm t x).le)).mul_bdd
    (show Continuous (fun x => conj (clipped L p x)) by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun x => (Complex.norm_conj _).le.trans (cap_le hL _))

private theorem paired {t : ℝ} (ht : t ≠ 0) (g b : ℝ → ℂ) (x : ℝ) :
    ‖wave t g b x + wave t g b (x + π/t)‖ ≤
      ‖b (x + π/t)‖ * ‖g (x + π/t) - g x‖ +
      ‖b x - b (x + π/t)‖ * ‖g x‖ := by
  have e : wave t g b x + wave t g b (x + π/t) =
      phase t x * (conj (b (x + π/t)) * (g x - g (x + π/t)) +
        conj (b x - b (x + π/t)) * g x) := by
    unfold wave
    rw [phase_flip ht, map_sub]
    ring
  rw [e, norm_mul, phase_norm, one_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev (g x)]

/-- A uniform bound for the clipped integral at one nonzero time. -/
theorem clipped_bound {g : ℝ → ℂ} (hg : Integrable g)
    {t L d : ℝ} (ht : t ≠ 0) (hL : 0 ≤ L) (hd : 0 < d)
    (p : ℂ[X]) (S : Finset ℝ)
    (hS : ∀ x y : ℝ, d ≤ ‖cap L (val p x) - cap L (val p y)‖ →
      ∃ z ∈ S, z ∈ uIcc x y) :
    2 * ‖∫ x, wave t g (clipped L p) x‖ ≤
      2*L * (∫ x, ‖g (x + π/t) - g x‖) + d * (∫ x, ‖g x‖) +
        4*L * (∫ x in bad S (π/t), ‖g x‖) := by
  let s := π/t
  let b := clipped L p
  let f := wave t g b
  let B := bad S s
  have hf : Integrable f := clipped_int hg hL p t
  have hb (x : ℝ) : ‖b x‖ ≤ 2*L := cap_le hL _
  have ha : Integrable (fun x => 2*L * ‖g (x+s) - g x‖) :=
    ((hg.comp_add_right s).sub hg).norm.const_mul (2*L)
  have hc : Integrable (fun x => d * ‖g x‖) := hg.norm.const_mul d
  have he : Integrable (fun x => 4*L * B.indicator (fun y => ‖g y‖) x) :=
    (hg.norm.indicator (bad_meas S s)).const_mul (4*L)
  have hac : Integrable (fun x => 2*L * ‖g (x+s) - g x‖ + d * ‖g x‖) := ha.add hc
  have hint : Integrable (fun x => 2*L * ‖g (x+s) - g x‖ + d * ‖g x‖ +
      4*L * B.indicator (fun y => ‖g y‖) x) := (ha.add hc).add he
  have hbound (x : ℝ) : ‖f x + f (x+s)‖ ≤
      2*L * ‖g (x+s) - g x‖ + d * ‖g x‖ + 4*L * B.indicator (fun y => ‖g y‖) x := by
    apply (paired ht g b x).trans
    rw [add_assoc]
    apply add_le_add (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have hh : ‖b x - b (x+s)‖ ≤ 4*L :=
        (norm_sub_le _ _).trans (by linarith [hb x, hb (x+s)])
      exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hx, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le_of_not_ge fun h => hx (bad_of_between (hS x (x+s) h))
  have h := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_add hf (hf.comp_add_right s), integral_add_right_eq_self, ← two_mul,
    norm_mul, Complex.norm_two] at h
  rw [integral_add hac he, integral_add ha hc,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator (show MeasurableSet B from bad_meas S s)] at h
  exact h
/-- The two-sided escape filter, expressed by absolute value going to infinity. -/
theorem abs_time : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := by
  exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr'
    (Eventually.of_forall fun x => Real.norm_eq_abs x)

theorem shift_zero : Tendsto (fun t : ℝ => π/t) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def, abs_div, abs_of_pos Real.pi_pos] using
    (tendsto_const_nhds (x := π)).div_atTop abs_time

/-- The exceptional sets have vanishing Lebesgue measure whenever the degree
budget is sublinear. The centres may be arbitrarily selected at each time. -/
theorem bad_vanish {n : ℝ → ℕ} (hn : Tendsto (fun t => (n t : ℝ)/|t|)
    (cocompact ℝ) (𝓝 0)) {K : ℕ} {S : ℝ → Finset ℝ}
    (hS : ∀ t, (S t).card ≤ K * n t) :
    Tendsto (fun t => volume (bad (S t) (π/t))) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun t => ENNReal.ofReal (((K:ℝ) * (2*π)) * ((n t : ℝ)/|t|)))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hn.const_mul ((K:ℝ) * (2*π)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le)
  intro t
  apply (bad_size (S t) (π/t)).trans
  apply ENNReal.ofReal_le_ofReal
  have hh : ((S t).card : ℝ) ≤ (K:ℝ) * (n t : ℝ) := by exact_mod_cast hS t
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*|π/t| by positivity)).trans
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact le_of_eq (by ring)

/-- The selector p need have no measurability, bounded coefficients or fixed
degree. Only its degree budget enters this clipped limit. -/
theorem clipped_limit {g : ℝ → ℂ} (hg : Integrable g) {L : ℝ} (hL : 0 ≤ L)
    {n : ℝ → ℕ} (hn : Tendsto (fun t => (n t : ℝ)/|t|) (cocompact ℝ) (𝓝 0))
    (p : ℝ → ℂ[X]) (hp : ∀ t, (p t).natDegree ≤ n t) :
    Tendsto (fun t => ‖∫ x, wave t g (clipped L (p t)) x‖) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
    lt_of_lt_of_le ha (norm_nonneg _), ?_⟩
  intro ε hε
  let A := ∫ x, ‖g x‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  let d := ε / (A+1)
  have hd : 0 < d := by unfold d; positivity
  have hdA : d*A < ε := calc
    _ < d*(A+1) := mul_lt_mul_of_pos_left (by linarith) hd
    _ = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨K, hK⟩ := crossing_count hL hd
  choose S hcard hcross using fun t => hK (p t)
  have hB := bad_vanish hn (S := S) (K := K)
    (fun t => (hcard t).trans (Nat.mul_le_mul_left K (hp t)))
  have hnear : Tendsto (fun t => ∫ x in bad (S t) (π/t), ‖g x‖)
      (cocompact ℝ) (𝓝 0) :=
    hg.norm.tendsto_setIntegral_nhds_zero (s := fun t => bad (S t) (π/t)) hB
  have htrans : Tendsto (fun t => ∫ x, ‖g (x+π/t) - g x‖) (cocompact ℝ) (𝓝 0) :=
    (translation_L1 hg).comp shift_zero
  have hu := ((htrans.const_mul (2*L)).add (tendsto_const_nhds (x := d*A))).add
    (hnear.const_mul (4*L))
  simp only [mul_zero, zero_add, add_zero] at hu
  filter_upwards [abs_time.eventually (eventually_gt_atTop 0),
    hu.eventually (gt_mem_nhds hdA)] with t ht h
  have ht' : t ≠ 0 := abs_pos.mp ht
  have hlt := lt_of_le_of_lt (clipped_bound hg ht' hL hd (p t) (S t) (hcross t)) h
  linarith

end LocalisationII

