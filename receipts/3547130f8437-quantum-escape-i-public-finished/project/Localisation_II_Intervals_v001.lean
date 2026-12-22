import Mathlib.MeasureTheory.Function.L2Space
import Localisation_II_Dirichlet_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# From finite orthonormal families to the endpoint bound

Only a one-sided approximation against nonnegative continuous functions
of compact support is needed. The hypothesis contains no test vector,
polynomial, time evolution or propagation limit. Finite interval modes
are viewed in the common space L²(ℝ), for instance by extension by zero.
-/
namespace LocalisationII

/-- A collection of normalised modes agreeing with the endpoint solution
on [0,L]. For real solutions one may conjugate the modes without effect. -/
structure Modes (s : ℝ → ℝ → ℂ) (L : ℝ) where
  count : ℕ
  energy : Fin count → ℝ
  scale : Fin count → ℂ
  mode : Fin count → Lp ℂ 2 (volume : Measure ℝ)
  orth : Orthonormal ℂ mode
  agrees : ∀ i, ∀ᵐ x ∂volume.restrict (Icc 0 L),
    conj (mode i x) = scale i * s (energy i) x

def IntervalApprox (s : ℝ → ℝ → ℂ) (ν : Measure ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    (∀ E, 0 ≤ φ E) → ∀ ε : ℝ, 0 < ε → ∃ q : Modes s L,
      (∫ E, φ E ∂ν) ≤ (∑ i, ‖q.scale i‖^2 * φ (q.energy i)) + ε

variable {R : ℝ} {s : ℝ → ℝ → ℂ} {v : ℝ → ℂ}

theorem modes_bound (q : Modes s R) (hv : UnitSegment R v) :
    (∑ i, ‖q.scale i‖^2 * ‖endpoint s R v (q.energy i)‖^2) ≤ 1 := by
  have hw : MemLp ((Icc 0 R).indicator v) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hv.1
  let w := hw.toLp _
  have he : ∀ᵐ x ∂volume, w x = (Icc 0 R).indicator v x := hw.coeFn_toLp
  have hn : ‖w‖^2 ≤ 1 := by
    have hi : inner ℂ w w = (↑(∫ x in Icc 0 R, ‖v x‖^2) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
      by_cases h : x ∈ Icc 0 R
      · simp only [indicator_of_mem h, RCLike.inner_apply, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · simp [indicator_of_notMem h]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    exact hv.2
  have hp (i : Fin q.count) : inner ℂ (q.mode i) w =
      q.scale i * endpoint s R v (q.energy i) := by
    rw [L2.inner_def, endpoint, ← integral_const_mul]
    calc
      _ = ∫ x in Icc 0 R, v x * conj (q.mode i x) := by
        rw [← integral_indicator measurableSet_Icc]
        apply integral_congr_ae
        filter_upwards [he] with x hx
        rw [RCLike.inner_apply, hx]
        by_cases h : x ∈ Icc 0 R <;> simp [h]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [q.agrees i] with x hx
        rw [hx]; ring
  simpa only [hp, norm_mul, mul_pow] using
    (q.orth.sum_inner_products_le (s := Finset.univ) w).trans hn


variable {ν : Measure ℝ} {U : ℝ → ℝ} {M B : ℝ}

/-- A sufficient input in terms of ordinary vague convergence. For a
fixed spatial radius the sequence must work simultaneously for all tests. -/
theorem approx_of_vague {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    (hν : ν ≤ μ) (hvague : ∀ R : ℝ, 0 ≤ R → ∃ q : ℕ → Modes s R,
      ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun n => ∑ i, ‖(q n).scale i‖^2 * φ ((q n).energy i))
          atTop (𝓝 (∫ E, φ E ∂μ))) : IntervalApprox s ν := by
  intro R hR φ hc hk hn ε hε
  obtain ⟨q, hq⟩ := hvague R hR
  obtain ⟨n, hh⟩ := ((hq φ hc hk).eventually
    (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨q n, le_trans ?_ (sub_lt_iff_lt_add.mp hh).le⟩
  exact integral_mono_measure hν (Eventually.of_forall hn)
    (hc.integrable_of_hasCompactSupport hk)

/-- For a band-limited measure the finite-mode approximation implies the
full bound needed by the polynomial transfer theorem. -/
theorem interval_bessel [IsFiniteMeasure ν] (hU : Potential U M)
    (hs : Dirichlet U s) (ha : IntervalApprox s ν) (hI : ∀ᵐ E ∂ν, |E| ≤ B) :
    Bessel s ν := by
  intro R hR v hv
  let f := endpoint s R v
  have hf : Continuous f := endpoint_continuous hU hs hv hR
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-B) B))
  apply unit_of_square (MemLp.of_bound hf.aestronglyMeasurable C
    (hI.mono (fun E hE => hC E (abs_le.mp hE))))
  let w := fun E : ℝ => max 0 (min 1 (B + 1 - |E|))
  have hw : Continuous w := by unfold w; fun_prop
  have hk : HasCompactSupport w := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -(B+1)) (b := B+1))
    intro E hE
    have hlt : B + 1 < |E| := lt_of_not_ge (fun he => hE (abs_le.mp he))
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hlt.le))
  let φ := fun E => w E * ‖f E‖^2
  have he : (∫ E, ‖f E‖^2 ∂ν) = ∫ E, φ E ∂ν := by
    apply integral_congr_ae
    filter_upwards [hI] with E hE
    simp only [φ, w, min_eq_left (by linarith : 1 ≤ B + 1 - |E|), max_eq_right zero_le_one, one_mul]
  rw [he]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, hq⟩ := ha R hR φ (hw.mul (hf.norm.pow 2))
    (hk.mul_right (f' := fun E => ‖f E‖^2))
    (fun E => mul_nonneg (le_max_left _ _) (sq_nonneg _)) ε hε
  apply hq.trans
  apply add_le_add_left
  apply le_trans _ (modes_bound q hv)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mul_le_of_le_one_left (sq_nonneg _)
    (max_le zero_le_one (min_le_left _ _))

end LocalisationII
