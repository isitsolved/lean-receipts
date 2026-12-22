import Localisation_II_Mixed_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# An individual-time lower speed and second moment

A diagonal argument turns control of every sublinear window into a single
positive speed for every prescribed mass strictly below the lower bound.
All time filters here cover both signs.
-/
namespace LocalisationII.Lattice

theorem speed_of_windows {F : ℝ → ℝ → ℝ} {b : ℝ}
    (h : ∀ R : ℝ → ℝ, (∀ t, 0 ≤ R t) →
      Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0) →
        ∀ᶠ t in cocompact ℝ, b ≤ F t (R t)) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t in cocompact ℝ, b ≤ F t (v * |t|) := by
  classical
  by_contra hn
  let d := fun n : ℕ => ((n:ℝ) + 1)⁻¹
  have hd : ∀ n, 0 < d n := fun n => by unfold d; positivity
  have hd0 : Tendsto d atTop (𝓝 0) :=
    (show Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have bad (n : ℕ) : ∃ t : ℝ, (n:ℝ) ≤ |t| ∧ F t (d n * |t|) < b := by
    by_contra h'
    apply hn
    refine ⟨d n, hd n, ?_⟩
    filter_upwards [abs_time.eventually (eventually_ge_atTop (n:ℝ))] with t ht
    exact le_of_not_gt (fun he => h' ⟨t, ht, he⟩)
  choose τ hτ hbad using bad
  have hτ' : Tendsto τ atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun n => (hτ n).trans_eq (Real.norm_eq_abs _).symm)
      tendsto_natCast_atTop_atTop
  let u := fun t : ℝ => if ht : t ∈ Set.range τ then d ht.choose else 0
  have hu (t : ℝ) : 0 ≤ u t := by
    unfold u
    split
    · exact (hd _).le
    · exact le_rfl
  have hlim : Tendsto u (cocompact ℝ) (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ ha => Eventually.of_forall fun t => ha.trans_le (hu t), ?_⟩
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hd0.eventually (gt_mem_nhds hε))
    have hk := ((Finset.range N).finite_toSet.image τ).isCompact
    filter_upwards [hk.compl_mem_cocompact] with t ht
    unfold u
    split
    · rename_i htr
      apply hN
      exact le_of_not_gt (fun hlt => ht ⟨htr.choose, Finset.mem_range.mpr hlt, htr.choose_spec⟩)
    · exact hε
  let R := fun t => u t * |t|
  have hR : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [abs_time.eventually (eventually_gt_atTop (0:ℝ))] with t ht
    exact (mul_div_cancel_right₀ _ ht.ne').symm
  obtain ⟨n, hn'⟩ := (hτ'.eventually (h R (fun t => mul_nonneg (hu t) (abs_nonneg _)) hR)).exists
  have hm : τ n ∈ Set.range τ := ⟨n, rfl⟩
  have hf := hbad hm.choose
  rw [hm.choose_spec] at hf
  exact (not_lt.mpr hn') (by simpa only [R, u, dite_eq_left hm] using hf)

variable {W : ℕ → ℝ} {K : ℝ}

theorem positive_speed (hw : ∀ j, |W j| ≤ K) (z : Space) {b : ℝ}
    (hb : b < ‖acProjection hw z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t in cocompact ℝ, b ≤ exterior (v * |t|) (evolution hw t z) := by
  apply speed_of_windows (F := fun t r => exterior r (evolution hw t z))
  intro R hR hr
  have ht := mixed_escape hw z hR hr
  exact (eventually_lt_of_lt_liminf (hb.trans_le ht)
    ⟨0, eventually_map.mpr (Eventually.of_forall (fun _ => sq_nonneg _))⟩).mono (fun _ h' => h'.le)

/-- The extended second moment permits infinite moments. -/
def secondMoment (z : Space) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal ((j:ℝ)^2 * ‖z j‖^2)

theorem moment_tail {r : ℝ} (hr : 0 ≤ r) (z : Space) :
    ENNReal.ofReal (r^2 * exterior r z) ≤ secondMoment z := by
  let u := z - window r z
  have hs : Summable (fun j : ℕ => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp u).summable (by norm_num)
  have he : exterior r z = ∑' j, ‖u j‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, exterior, u] using
      lp.norm_rpow_eq_tsum (by norm_num) u
  rw [he, ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_tsum_of_nonneg
    (fun _ => sq_nonneg _) hs, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg r)]
  apply ENNReal.ofReal_le_ofReal
  change r^2 * ‖z j - window r z j‖^2 ≤ _
  rw [window_site]
  split
  · simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · rename_i hj
    rw [sub_zero]
    have he : r < j := lt_of_not_ge (fun h' => hj (Nat.le_floor h'))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr he.le 2) (sq_nonneg _)

theorem ballistic_lower (hw : ∀ j, |W j| ≤ K) (z : Space) (ha : 0 < ‖acProjection hw z‖^2) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in cocompact ℝ,
      ‖acProjection hw z‖^2 / 2 ≤ exterior (v * |t|) (evolution hw t z) ∧
      ENNReal.ofReal (c * t^2) ≤ secondMoment (evolution hw t z) := by
  obtain ⟨v, hv, he⟩ := positive_speed hw z (half_lt_self ha)
  refine ⟨v, v^2 * (‖acProjection hw z‖^2 / 2), hv, mul_pos (sq_pos_of_pos hv) (half_pos ha), ?_⟩
  filter_upwards [he] with t ht
  refine ⟨ht, le_trans ?_ (moment_tail (mul_nonneg hv.le (abs_nonneg t)) (evolution hw t z))⟩
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, sq_abs, mul_right_comm (v^2)]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end LocalisationII.Lattice
