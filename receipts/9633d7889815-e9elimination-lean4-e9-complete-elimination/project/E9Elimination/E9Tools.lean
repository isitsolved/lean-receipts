import E9Elimination.RealWalsh
import E9Elimination.Quadratic
import E9Elimination.Uncertainty

/-!
# Shared Analytic, Algebraic, and Lattice Tools for Unconditional `E₉` Elimination

Provides the core shared lemmas used across all spectral classes of Paper 8:
1. `IsEvenInt`: even-integer coordinate predicate `∀ z, ∃ k : ℤ, w z = 2 * k`.
2. `hasSign_of_real`: every real vector `w : Vec m → ℝ` is sign-compatible with its canonical
   sign pattern `g z := if 0 ≤ w z then 0 else 1`.
3. `onesided_dual_l1_bound`: sharpened one-sided LP-duality inequality using `max 0 (1 - sgn(g z) * h z)`
   rather than `|sgn(g z) - h z|`, valid whenever `HasSign g w`.
4. `zero_mean_l2_from_l1_e9`: Zero-Mean Piecewise-Quadratic Lemma at `K = 8`: any zero-mean
   `w : Vec 6 → ℝ` with `|w z| ≤ 8` and `∑ |w| ≤ 1376 / 3` satisfies `∑ w² ≤ 32768 / 9 < 3648`
   (deficit `≥ 455 + 1/9 > 448`).
5. `sharp_parabola_from_l1_52_3` & `sharp_parabola_from_l1_50_4`: one-line deductions of the
   exact `d = 3` Sharp Parabola `∑ w² ≤ 56 K² + (7/8) Δ²` for all `K, Δ ≥ 0`.
6. `isQuadratic_div8_of_eight_dvd_W` & `isQuadratic_div8_of_mod8_four`: proves `IsQuadratic`
   directly from `W_third_diff_mod_sixteen` for both Class `IIa` (`8 ∣ W g'`) and Class `Ib`
   (`8 ∣ (W g - 4)`).
7. `quadratic_spectral_full`: complete Walsh spectrum structure for any quadratic `Q : Vec m → ZMod 2`
   (without requiring `Q 0 = 0`), including support cardinality `2^{2r}`, exact three-valued
   spectrum `W Q ω ∈ {0, ±2^{m-r}}`, and subspace/radical structure when `W Q 0 ≠ 0`.
-/

open Finset BigOperators

namespace E9Elimination

/-! ### Even-Integer Predicate and Canonical Sign Pattern -/

/-- A real vector `w : Vec m → ℝ` lies in the even-integer lattice `(2ℤ)^{2^m}`. -/
def IsEvenInt {m : ℕ} (w : Vec m → ℝ) : Prop :=
  ∀ z : Vec m, ∃ k : ℤ, w z = 2 * (k : ℝ)

lemma isEvenInt_neg {m : ℕ} {w : Vec m → ℝ} (hw : IsEvenInt w) :
    IsEvenInt (fun z => -w z) := fun z => by
  rcases hw z with ⟨k, hk⟩
  exact ⟨-k, by dsimp only; rw [hk]; push_cast; ring⟩

lemma isEvenInt_translate {m : ℕ} {w : Vec m → ℝ} (hw : IsEvenInt w) (u : Vec m) :
    IsEvenInt (fun z => w (z + u)) := fun z => hw (z + u)

lemma isEvenInt_comp_linearEquiv {m : ℕ} {w : Vec m → ℝ} (hw : IsEvenInt w)
    (e : Vec m ≃ₗ[ZMod 2] Vec m) : IsEvenInt (fun z => w (e z)) := fun z => hw (e z)

lemma abs_evenInt_eq {m : ℕ} {w : Vec m → ℝ} (hw : IsEvenInt w) (z : Vec m) :
    ∃ k : ℕ, |w z| = 2 * (k : ℝ) := by
  rcases hw z with ⟨t, ht⟩
  refine ⟨t.natAbs, ?_⟩
  rw [ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |(t : ℝ)| = (t.natAbs : ℝ) := by
    rcases Int.natAbs_eq t with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg t.natAbs)
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      rw [abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg t.natAbs)
  rw [h1]

/-- Every real vector `w` is sign-compatible with the Boolean function `g z = 0` iff `0 ≤ w z`. -/
lemma hasSign_of_real {m : ℕ} (w : Vec m → ℝ) :
    ∃ g : Vec m → ZMod 2, HasSign g w := by
  classical
  refine ⟨fun z => if 0 ≤ w z then 0 else 1, fun z => ?_⟩
  by_cases hz : 0 ≤ w z
  · simp [hz, sgnR_zero]
  · simp only [if_neg hz, sgnR_one]
    linarith

/-! ### InPolytope Equivariance Helpers -/

lemma inPolytope_neg {d : ℕ} {K Δ : ℝ} {w : Vec (2 * d) → ℝ} (hw : InPolytope d K Δ w) :
    InPolytope d K Δ (fun z => -w z) := by
  refine ⟨fun z => by simpa using hw.1 z, ?_, fun ω hω => ?_⟩
  · simp [Finset.sum_neg_distrib, hw.2.1]
  · have : walshR (fun z => -w z) ω = -walshR w ω := by
      simp only [walshR, neg_mul, Finset.sum_neg_distrib]
    rw [this, abs_neg]; exact hw.2.2 ω hω

lemma hasSign_neg {m : ℕ} {g : Vec m → ZMod 2} {w : Vec m → ℝ} (hs : HasSign g w) :
    HasSign (fun z => g z + 1) (fun z => -w z) := fun z => by
  simp only [sgnR_add, sgnR_one]; linarith [hs z]

lemma inPolytope_translate {d : ℕ} {K Δ : ℝ} {w : Vec (2 * d) → ℝ}
    (hw : InPolytope d K Δ w) (u : Vec (2 * d)) :
    InPolytope d K Δ (fun z => w (z + u)) := by
  refine ⟨fun z => hw.1 (z + u), ?_, fun ω hω => ?_⟩
  · exact (Equiv.sum_comp (Equiv.addRight u) w).trans hw.2.1
  · rw [walshR_translate, abs_mul, abs_sgnR, one_mul]; exact hw.2.2 ω hω

lemma hasSign_translate {m : ℕ} {g : Vec m → ZMod 2} {w : Vec m → ℝ}
    (hs : HasSign g w) (u : Vec m) :
    HasSign (fun z => g (z + u)) (fun z => w (z + u)) := fun z => hs (z + u)

lemma inPolytope_comp_linearEquiv {d : ℕ} {K Δ : ℝ} {w : Vec (2 * d) → ℝ}
    (hw : InPolytope d K Δ w) (e : Vec (2 * d) ≃ₗ[ZMod 2] Vec (2 * d)) :
    InPolytope d K Δ (fun z => w (e z)) := by
  refine ⟨fun z => hw.1 (e z), ?_, fun ω hω => ?_⟩
  · exact (Equiv.sum_comp e.toEquiv w).trans hw.2.1
  · rw [walshR_comp_linearEquiv]
    apply hw.2.2
    intro h0
    apply hω
    have := congrArg (linearEquivTranspose e) h0
    simpa using this

lemma hasSign_comp_linearEquiv {m : ℕ} {g : Vec m → ZMod 2} {w : Vec m → ℝ}
    (hs : HasSign g w) (e : Vec m ≃ₗ[ZMod 2] Vec m) :
    HasSign (fun z => g (e z)) (fun z => w (e z)) := fun z => hs (e z)

/-! ### Sharpened One-Sided LP Dual Bound -/

/-- Universal one-sided LP-duality bound: for any `h : Vec m → ℝ` and any `w` with `HasSign g w`,
    `|w| ≤ K`, `∑ w = 0`, and `|walshR w ω| ≤ M` (`ω ≠ 0`):
      `∑ |w| ≤ K * ∑ max 0 (1 - sgnR (g z) * h z) + (M / 2^m) * ∑_{ω ≠ 0} |walshR h ω|`. -/
theorem onesided_dual_l1_bound {m : ℕ} (g : Vec m → ZMod 2) (h w : Vec m → ℝ) (K M : ℝ)
    (_hK : 0 ≤ K) (_hM : 0 ≤ M)
    (hw_bd : ∀ z : Vec m, |w z| ≤ K)
    (hw_zero : ∑ z : Vec m, w z = 0)
    (hw_spec : ∀ ω : Vec m, ω ≠ 0 → |walshR w ω| ≤ M)
    (hwS : HasSign g w) :
    ∑ z : Vec m, |w z| ≤
      K * (∑ z : Vec m, max (0 : ℝ) (1 - sgnR (g z) * h z)) +
        (M / (2 : ℝ) ^ m) * (∑ ω ∈ Finset.univ.erase 0, |walshR h ω|) := by
  have hsplit : ∑ z : Vec m, |w z| =
      (∑ z : Vec m, (1 - sgnR (g z) * h z) * |w z|) + (∑ z : Vec m, h z * w z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have habs := abs_eq_sgnR_mul_of_hasSign hwS z
    have hsq := sgnR_mul_self (g z)
    rw [habs]
    linear_combination (h z * w z) * hsq
  have h1 : ∑ z : Vec m, (1 - sgnR (g z) * h z) * |w z| ≤
      K * ∑ z : Vec m, max (0 : ℝ) (1 - sgnR (g z) * h z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hpos : 0 ≤ |w z| := abs_nonneg _
    have hmax : 1 - sgnR (g z) * h z ≤ max (0 : ℝ) (1 - sgnR (g z) * h z) := le_max_right _ _
    have hmax_nn : 0 ≤ max (0 : ℝ) (1 - sgnR (g z) * h z) := le_max_left _ _
    calc (1 - sgnR (g z) * h z) * |w z|
        ≤ max (0 : ℝ) (1 - sgnR (g z) * h z) * |w z| := mul_le_mul_of_nonneg_right hmax hpos
      _ ≤ max (0 : ℝ) (1 - sgnR (g z) * h z) * K := mul_le_mul_of_nonneg_left (hw_bd z) hmax_nn
      _ = K * max (0 : ℝ) (1 - sgnR (g z) * h z) := mul_comm _ _
  have h2 : ∑ z : Vec m, h z * w z ≤
      (M / (2 : ℝ) ^ m) * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpl := sum_walshR_mul h w
    have hsum0 : ∑ ω : Vec m, walshR h ω * walshR w ω =
        ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω := by
      rw [← Finset.add_sum_erase Finset.univ (fun ω => walshR h ω * walshR w ω) (Finset.mem_univ 0)]
      rw [walshR_zero w, hw_zero, mul_zero, zero_add]
    have hle : ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω ≤
        M * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hω0 : ω ≠ 0 := Finset.ne_of_mem_erase hω
      calc walshR h ω * walshR w ω ≤ |walshR h ω * walshR w ω| := le_abs_self _
        _ = |walshR h ω| * |walshR w ω| := abs_mul _ _
        _ ≤ |walshR h ω| * M := mul_le_mul_of_nonneg_left (hw_spec ω hω0) (abs_nonneg _)
        _ = M * |walshR h ω| := mul_comm _ _
    have hmul : (2 : ℝ) ^ m * ∑ z : Vec m, h z * w z ≤
        M * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  linarith

/-! ### Zero-Mean Piecewise-Quadratic Lemma and Sharp Parabola Corollaries -/

/-- Zero-Mean Piecewise-Quadratic Lemma at `K = 8`:
    If `w : Vec 6 → ℝ` has `|w z| ≤ 8`, `∑ w = 0`, and `∑ |w| ≤ 1376 / 3` (`458 + 2/3`),
    then `∑ (w z)² ≤ 32768 / 9 < 3648`, hence `448 < ∑ (8² - (w z)²)`. -/
theorem zero_mean_l2_from_l1_e9 (w : Vec 6 → ℝ)
    (hw_bd : ∀ z : Vec 6, |w z| ≤ 8)
    (hw_zero : ∑ z : Vec 6, w z = 0)
    (hl1 : ∑ z : Vec 6, |w z| ≤ 1376 / 3) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  let P : Finset (Vec 6) := Finset.univ.filter (fun z => 0 ≤ w z)
  let N : Finset (Vec 6) := Finset.univ.filter (fun z => ¬ (0 ≤ w z))
  have hsum_split : ∀ f : Vec 6 → ℝ, ∑ z : Vec 6, f z = (∑ z ∈ P, f z) + (∑ z ∈ N, f z) :=
    fun f => (Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => 0 ≤ w z) f).symm
  let a : Vec 6 → ℝ := fun z => |w z|
  have ha_bd : ∀ z : Vec 6, 0 ≤ a z ∧ a z ≤ 8 := fun z => ⟨abs_nonneg _, hw_bd z⟩
  have hP_eq : ∑ z ∈ P, w z = ∑ z ∈ P, a z :=
    Finset.sum_congr rfl fun z hz => (abs_of_nonneg (Finset.mem_filter.mp hz).2).symm
  have hN_eq : ∑ z ∈ N, w z = -(∑ z ∈ N, a z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hlt : w z < 0 := lt_of_not_ge (Finset.mem_filter.mp hz).2
    simp only [a, abs_of_neg hlt, neg_neg]
  have hPN_eq : ∑ z ∈ P, a z = ∑ z ∈ N, a z := by
    have h0 := hw_zero
    rw [hsum_split w, hP_eq, hN_eq] at h0; linarith
  have hPN_le : ∑ z ∈ P, a z ≤ 688 / 3 := by
    have h1 := hl1
    change ∑ z : Vec 6, a z ≤ 1376 / 3 at h1
    rw [hsum_split a] at h1; linarith
  have hN_le : ∑ z ∈ N, a z ≤ 688 / 3 := by linarith
  have hpiece : ∀ E : Finset (Vec 6), ∑ z ∈ E, a z ≤ 688 / 3 →
      ∑ z ∈ E, (a z) ^ 2 ≤ 16384 / 9 := by
    intro E hE
    by_cases h224 : ∑ z ∈ E, a z ≤ 224
    · have hlin : ∑ z ∈ E, (a z) ^ 2 ≤ 8 * ∑ z ∈ E, a z := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        nlinarith [(ha_bd z).1, (ha_bd z).2]
      linarith
    · push Not at h224
      set θ : ℝ := (∑ z ∈ E, a z) - 224
      have hθ0 : 0 ≤ θ := by linarith
      have hθ8 : θ ≤ 8 := by linarith
      have hθhi : θ ≤ 16 / 3 := by linarith
      have hsum_eq : ∑ z ∈ E, a z = ((28 : ℕ) : ℝ) * 8 + θ := by push_cast; linarith
      have hpw := sum_sq_le_piecewise E 8 (by norm_num) 28 θ hθ0 hθ8 a
        (fun z _ => ha_bd z) hsum_eq
      push_cast at hpw
      nlinarith
  have hsq_eq : ∑ z : Vec 6, (w z) ^ 2 = (∑ z ∈ P, (a z) ^ 2) + (∑ z ∈ N, (a z) ^ 2) := by
    rw [hsum_split (fun z => (w z) ^ 2)]
    congr 1 <;> exact Finset.sum_congr rfl fun z _ => (sq_abs (w z)).symm
  have hsq_le : ∑ z : Vec 6, (w z) ^ 2 ≤ 32768 / 9 := by
    rw [hsq_eq]; linarith [hpiece P hPN_le, hpiece N hN_le]
  have h64 : ∑ _z : Vec 6, (8 : ℝ) ^ 2 = 4096 := by
    rw [Finset.sum_const, Finset.card_univ, card_vec]; norm_num
  rw [Finset.sum_sub_distrib, h64]
  linarith

/-- Any `L¹` bound `∑ |w| ≤ 52 K + 3 Δ` immediately implies the exact `d = 3` Sharp Parabola
    `∑ w² ≤ 56 K² + (7/8) Δ²` for ALL `K, Δ ≥ 0`! -/
theorem sharp_parabola_from_l1_52_3 (K Δ : ℝ) (hK : 0 ≤ K)
    (w : Vec 6 → ℝ) (hw_bd : ∀ z : Vec 6, |w z| ≤ K)
    (hl1 : ∑ z : Vec 6, |w z| ≤ 52 * K + 3 * Δ) :
    ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2 := by
  have h1 := l2_le_K_mul_l1 w K hw_bd
  have h2 : K * ∑ z : Vec 6, |w z| ≤ K * (52 * K + 3 * Δ) :=
    mul_le_mul_of_nonneg_left hl1 hK
  have hsq : 0 ≤ (2 * K - (3 / 4 : ℝ) * Δ) ^ 2 + (5 / 16 : ℝ) * Δ ^ 2 := by positivity
  nlinarith

/-- Any `L¹` bound `∑ |w| ≤ 50 K + 4 Δ` immediately implies the exact `d = 3` Sharp Parabola
    `∑ w² ≤ 56 K² + (7/8) Δ²` for ALL `K, Δ ≥ 0`! -/
theorem sharp_parabola_from_l1_50_4 (K Δ : ℝ) (hK : 0 ≤ K)
    (w : Vec 6 → ℝ) (hw_bd : ∀ z : Vec 6, |w z| ≤ K)
    (hl1 : ∑ z : Vec 6, |w z| ≤ 50 * K + 4 * Δ) :
    ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2 := by
  have h1 := l2_le_K_mul_l1 w K hw_bd
  have h2 : K * ∑ z : Vec 6, |w z| ≤ K * (50 * K + 4 * Δ) :=
    mul_le_mul_of_nonneg_left hl1 hK
  have hsq : 0 ≤ (6 * K - 2 * Δ) ^ 2 + (5 / 4 : ℝ) * Δ ^ 2 := by positivity
  nlinarith

/-! ### Quadraticity from Mod-8 Divisibility via `W_third_diff_mod_sixteen` -/

/-- If `8 ∣ W f ω` for all `ω : Vec m` (`m ≥ 4`), then `P ω := ((W f ω / 8 : ℤ) : ZMod 2)` is quadratic. -/
lemma isQuadratic_div8_of_eight_dvd_W {m : ℕ} (hm : 4 ≤ m) (f : Vec m → ZMod 2)
    (h8 : ∀ ω : Vec m, (8 : ℤ) ∣ W f ω) :
    IsQuadratic (fun ω : Vec m => ((W f ω / 8 : ℤ) : ZMod 2)) := by
  intro a u₁ u₂ u₃
  have h16 := W_third_diff_mod_sixteen hm f a u₁ u₂ u₃
  have hdiv : ∀ ω : Vec m, 8 * (W f ω / 8) = W f ω := fun ω => Int.mul_ediv_cancel' (h8 ω)
  have hsum_eq :
      (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)) =
      8 * (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) / 8) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
      Finset.sum_congr rfl fun c₃ _ => (hdiv _).symm
  have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) / 8 := by
    rcases h16 with ⟨t, ht⟩
    rw [hsum_eq] at ht
    exact ⟨t, by omega⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
  simpa only [Int.cast_sum] using hz

/-- If `8 ∣ (W f ω - 4)` for all `ω : Vec m` (`m ≥ 4`), then `Q ω := (((W f ω - 4) / 8 : ℤ) : ZMod 2)` is quadratic. -/
lemma isQuadratic_div8_of_mod8_four {m : ℕ} (hm : 4 ≤ m) (f : Vec m → ZMod 2)
    (h8 : ∀ ω : Vec m, (8 : ℤ) ∣ (W f ω - 4)) :
    IsQuadratic (fun ω : Vec m => (((W f ω - 4) / 8 : ℤ) : ZMod 2)) := by
  intro a u₁ u₂ u₃
  have h16 := W_third_diff_mod_sixteen hm f a u₁ u₂ u₃
  have hdiv8 : ∀ ω : Vec m, 8 * ((W f ω - 4) / 8) = W f ω - 4 := fun ω =>
    Int.mul_ediv_cancel' (h8 ω)
  have hsum_eq :
      8 * (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) / 8) =
      (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)) - 32 := by
    simp_rw [Finset.mul_sum, hdiv8, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    ring
  have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      (W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) / 8 := by
    rcases h16 with ⟨t, ht⟩
    rw [ht] at hsum_eq
    exact ⟨t - 2, by omega⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
  simpa only [Int.cast_sum] using hz

/-! ### General Quadratic Walsh Spectrum (Without `Q 0 = 0`) -/

lemma isQuadratic_add_const {m : ℕ} {Q : Vec m → ZMod 2} (hQ : IsQuadratic Q) (c : ZMod 2) :
    IsQuadratic (fun x => Q x + c) := by
  intro a u₁ u₂ u₃
  have h := hQ a u₁ u₂ u₃
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [h, zero_add]
  rcases zmod2_cases c with rfl | rfl <;> decide

/-- Complete Walsh spectrum theorem for ANY quadratic `Q : Vec m → ZMod 2` (with or without `Q 0 = 0`):
    returns half-rank `r` (`2 * r ≤ m`) with:
    1. `∀ ω, W Q ω = 0 ∨ |W Q ω| = 2^(m - r)`,
    2. `∑ ω, |W Q ω| = 2^(m + r)`,
    3. `(univ.filter (fun ω => W Q ω ≠ 0)).card = 2^(2 * r)`,
    4. If `W Q 0 ≠ 0`, then `supp(W Q)` is closed under `+`, contains `0`, and `Q` is constant on
       cosets of its radical `{v : ∀ ω, W Q ω ≠ 0 → dotProduct ω v = 0}`! -/
theorem quadratic_spectral_full {m : ℕ} (Q : Vec m → ZMod 2) (hQ : IsQuadratic Q) :
    ∃ r : ℕ, 2 * r ≤ m ∧
      (∀ ω : Vec m, W Q ω = 0 ∨ |W Q ω| = (2 : ℤ) ^ (m - r)) ∧
      (∑ ω : Vec m, |W Q ω|) = (2 : ℤ) ^ (m + r) ∧
      (Finset.univ.filter (fun ω : Vec m => W Q ω ≠ 0)).card = 2 ^ (2 * r) ∧
      (W Q 0 ≠ 0 →
        (∀ u v : Vec m, W Q u ≠ 0 → W Q v ≠ 0 → W Q (u + v) ≠ 0) ∧
        (∀ x v : Vec m, (∀ ω : Vec m, W Q ω ≠ 0 → dotProduct ω v = 0) → Q (x + v) = Q x)) := by
  let Q₀ : Vec m → ZMod 2 := fun x => Q x + Q 0
  have hQ₀ : IsQuadratic Q₀ := isQuadratic_add_const hQ (Q 0)
  have hQ₀_0 : Q₀ 0 = 0 := by simp [Q₀, zmod2_add_self]
  have hWQ_rel : ∀ ω : Vec m, W Q ω = sgn (Q 0) * W Q₀ ω := fun ω => by
    have h1 : Q = fun x => Q₀ x + Q 0 := funext fun x => by
      simp only [Q₀, add_assoc, zmod2_add_self, add_zero]
    conv_lhs => rw [h1]
    rw [W_add_const]
  rcases quadratic_normal_form m Q₀ hQ₀ hQ₀_0 with ⟨r, hr, e, α, β, γ, hQ₀_eq⟩
  let adj : Vec m →ₗ[ZMod 2] (Vec r × Vec r × Vec (m - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec m) (x y : Vec r) (z : Vec (m - 2 * r)),
      dotProduct ω (e (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have h1 : dotProduct ω (e (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (m - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro ω hω
      ext i
      have hdot : dotProduct ω (Pi.single i 1) = 0 := by
        rcases e.surjective (Pi.single i 1) with ⟨⟨x, y, z⟩, hxyz⟩
        rw [← hxyz, hadj_dot, hω]; simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]
      rw [← pow_add, ← pow_add]; congr 1; omega
  have hWQ₀_eval : ∀ ω : Vec m,
      |W Q₀ ω| = if (adj ω).2.2 = γ then (2 : ℤ) ^ (m - r) else 0 := by
    intro ω
    have hW : W Q₀ ω =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (m - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp only [W, walsh]
      rw [← Equiv.sum_comp e.toEquiv, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      change sgn (Q₀ (e (x, y, z))) * sgn (dotProduct ω (e (x, y, z))) = _
      rw [hQ₀_eq, hadj_dot, ← sgn_add, ← sgn_add]
      congr 1; simp only [add_dotProduct]; ring
    rw [hW, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
    have hiff : (γ + (adj ω).2.2 = 0) ↔ ((adj ω).2.2 = γ) := by
      constructor
      · intro h
        have := congrArg (γ + ·) h
        simpa [← add_assoc, vec_add_self] using this
      · intro h; rw [h, vec_add_self]
    by_cases hγ : (adj ω).2.2 = γ
    · rw [if_pos (hiff.mpr hγ), if_pos hγ]
      rw [abs_mul, abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        ← pow_add]
      congr 1; omega
    · rw [if_neg (mt hiff.mp hγ), if_neg hγ]; simp
  have hWQ_abs : ∀ ω : Vec m, |W Q ω| = if (adj ω).2.2 = γ then (2 : ℤ) ^ (m - r) else 0 := fun ω => by
    rw [hWQ_rel, abs_mul, abs_sgn, one_mul, hWQ₀_eval]
  have hne_iff : ∀ ω : Vec m, W Q ω ≠ 0 ↔ (adj ω).2.2 = γ := fun ω => by
    constructor
    · intro hne
      by_contra h
      have h0 := hWQ_abs ω
      rw [if_neg h, abs_eq_zero] at h0
      exact hne h0
    · intro h heq
      have h0 := hWQ_abs ω
      rw [heq, abs_zero, if_pos h] at h0
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - r) := by positivity
      linarith
  have hcard : (Finset.univ.filter (fun ω : Vec m => W Q ω ≠ 0)).card = 2 ^ (2 * r) := by
    let eAdj := Equiv.ofBijective adj hadj_bij
    have h1 : (Finset.univ.filter (fun ω : Vec m => W Q ω ≠ 0)).card =
        (Finset.univ.filter (fun p : Vec r × Vec r × Vec (m - 2 * r) => p.2.2 = γ)).card := by
      refine Finset.card_bij (fun ω _ => adj ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact (hne_iff ω).mp hω
      · intro ω₁ _ ω₂ _ h; exact hadj_bij.1 h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hadj_bij.2 p with ⟨ω, rfl⟩
        exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hne_iff ω).mpr hp⟩, rfl⟩
    rw [h1]
    have h2 : Finset.univ.filter (fun p : Vec r × Vec r × Vec (m - 2 * r) => p.2.2 = γ) =
        (Finset.univ : Finset (Vec r)) ×ˢ ((Finset.univ : Finset (Vec r)) ×ˢ {γ}) := by
      ext ⟨x, y, z⟩; simp [eq_comm]
    rw [h2, Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_univ,
      card_vec, mul_one, ← pow_add, two_mul]
  refine ⟨r, hr, ?_, ?_, hcard, ?_⟩
  · intro ω
    have h := hWQ_abs ω
    split_ifs at h
    · right; exact h
    · left; exact abs_eq_zero.mp h
  · have hsum : ∑ ω : Vec m, |W Q ω| =
        ∑ ω ∈ Finset.univ.filter (fun ω : Vec m => W Q ω ≠ 0), (2 : ℤ) ^ (m - r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Vec m => W Q ω ≠ 0)]
      have h0 : ∑ ω ∈ Finset.univ.filter (fun ω : Vec m => ¬W Q ω ≠ 0), |W Q ω| = 0 :=
        Finset.sum_eq_zero fun ω hω => by
          have : W Q ω = 0 := not_not.mp (Finset.mem_filter.mp hω).2
          simp [this]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [hWQ_abs, if_pos ((hne_iff ω).mp (Finset.mem_filter.mp hω).2)]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr 1; omega
  · intro hW0
    have hγ0 : γ = 0 := by
      have h := (hne_iff 0).mp hW0
      rw [map_zero] at h; exact h.symm
    refine ⟨fun u v hu hv => ?_, fun x v hv => ?_⟩
    · rw [hne_iff, map_add]
      have hu' := (hne_iff u).mp hu
      have hv' := (hne_iff v).mp hv
      simp [hu', hv', hγ0]
    · -- Express `v = e (vx, vy, vz)` and `x = e (xx, xy, xz)`!
      rcases e.surjective v with ⟨⟨vx, vy, vz⟩, hv_eq⟩
      rcases e.surjective x with ⟨⟨xx, xy, xz⟩, hx_eq⟩
      -- Show `vx = 0` and `vy = 0` by testing `ω = adj⁻¹ (Pi.single i 1, 0, 0)` and `(0, Pi.single i 1, 0)`!
      have hvx : vx = 0 := by
        ext i
        rcases hadj_bij.2 (Pi.single i 1, 0, 0) with ⟨ω, hω⟩
        have hω_ne : W Q ω ≠ 0 := (hne_iff ω).mpr (by rw [hω, hγ0])
        have hdot := hv ω hω_ne
        rw [← hv_eq, hadj_dot, hω] at hdot
        simpa [dotProduct_single] using hdot
      have hvy : vy = 0 := by
        ext i
        rcases hadj_bij.2 (0, Pi.single i 1, 0) with ⟨ω, hω⟩
        have hω_ne : W Q ω ≠ 0 := (hne_iff ω).mpr (by rw [hω, hγ0])
        have hdot := hv ω hω_ne
        rw [← hv_eq, hadj_dot, hω] at hdot
        simpa [dotProduct_single] using hdot
      have hQ_eq : ∀ p : Vec r × Vec r × Vec (m - 2 * r),
          Q (e p) = dotProduct p.1 p.2.1 + dotProduct α p.1 + dotProduct β p.2.1 + Q 0 := fun ⟨a, b, c⟩ => by
        have h1 : Q (e (a, b, c)) = Q₀ (e (a, b, c)) + Q 0 := by
          simp only [Q₀, add_assoc, zmod2_add_self, add_zero]
        rw [h1, hQ₀_eq, hγ0, zero_dotProduct, add_zero]
      rw [← hx_eq, ← hv_eq, hvx, hvy, ← map_add]
      have hpair : (xx, xy, xz) + ((0 : Vec r), (0 : Vec r), vz) = (xx, xy, xz + vz) := by
        ext <;> simp
      rw [hpair, hQ_eq, hQ_eq]

end E9Elimination
