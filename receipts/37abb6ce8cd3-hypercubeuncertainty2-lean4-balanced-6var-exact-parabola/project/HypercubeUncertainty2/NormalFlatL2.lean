import HypercubeUncertainty2.Uncertainty
import HypercubeUncertainty2.Balanced6Var

/-!
# Universal Normal-Flat `L²` Parseval Uncertainty & Complete All-`Δ` Balanced 6-Variable Parabola

Machine-verified proofs of Theorems 1 and 2 (and their Corollaries) of Paper 7:
- **Theorem 2a (`normal_flat_parseval_l2`)**: For every `d ≥ 1`, every normal bent `B` vanishing
  on an affine `d`-flat `F = x₀ + im(L)`, every `K, Δ ≥ 0`, and every `w ∈ 𝒫_d(K, Δ)` that is
  sign-compatible with `B` outside `F` (with NO sign constraint on `F`),
    `∑_{z ∈ F} (w z)² ≤ (1 - 2^{-d}) Δ² + (2 Δ / 2^d) R + (2 / 2^d) R²`,
  where `R := ∑_{z ∉ F} (K - (-1)^{B z} w z)`.
- **Theorem 2b (`normal_flat_exact_parabola_l2`)**: Combining `normal_flat_parseval_l2` with the
  exact normal-flat `A_F` bound proves the exact sharp Conjecture 1 parabola
    `∑_z (w z)² ≤ (2^{2d} - 2^d) K² + (1 - 2^{-d}) Δ²`
  whenever `γ := |1 - 2|S|/2^d| + M_F(S)/2^d < 1` and
  `(1 - 2^{-d}) Δ² + (1 - γ) (2^d / 2) K² ≥ ((1 - 2^{-d}) M_F(S) + (1 - γ)) K Δ`.
- **Corollary 2a (`bent_on_flat_exact_parabola_all_delta`)**: For every even `d = 2k ≥ 6` and
  every bent `S ⊆ F`, the exact parabola holds for **all** `K ≥ 0` and **all** `Δ ≥ 0`,
  matching Theorem 1b's wide-parabola witness to exact equality across `0 ≤ Δ ≤ (2^{2k}/(2^k+1)) K`.
- **Corollary 2b (`bent_on_flat_d4_exact_parabola`)**: For `d = 4` and bent `S ⊆ F`, the exact
  parabola holds across `0 ≤ Δ ≤ (4/3) K` (covering the full Conjecture 1 range `0 ≤ Δ ≤ (16/15) K`).
- **Theorem 1a (`rank2_bal6_normal_flat_rigidity`)**: Every normalized balanced 6-variable
  function with `‖W‖_∞ ≤ 12` and rank-2 mod-16 quadratic `Q` has `m₁₂ = 16`, `wt Q = 24`,
  and agrees outside the linear 3-flat `E₈ = supp(W Q) × 𝔽₂` with a normal bent function
  `B₀ ∈ Bent₆` vanishing on `E₈`.
- **Theorem 1 (`balanced_6var_exact_parabola`)**: For **every** balanced `g : Vec 6 → ZMod 2`,
  **every** `K ≥ 0`, **every** `Δ ≥ 0` (no upper bound on `Δ`), and every `w ∈ 𝒫_3(K, Δ)`
  sign-compatible with `g`:
    `∑ z, (w z)² ≤ 56 * K² + (7 / 8) * Δ²`.
- **Corollary 1a (`e9_all_balanced_elimination`)**: Unconditionally eliminates ALL balanced
  sign patterns for `E₉` (`K = 8`, `Δ = 8`, `2n = 12`): `∑ (8² - w²) ≥ 456 > 448`.
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-! ### Helper: Coset Cardinality and Signed Sum for Affine `d`-Flats -/

private lemma card_coset_linAdjoint {d : ℕ} (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hL : Function.Injective L) (v₀ : Vec d) :
    (Finset.univ.filter (fun ω : Vec (2 * d) => linAdjoint L ω = v₀)).card = 2 ^ d := by
  set C := Finset.univ.filter (fun ω : Vec (2 * d) => linAdjoint L ω = v₀)
  have hlhs : ∑ ω : Vec (2 * d), ∑ v : Vec d, sgn (dotProduct (linAdjoint L ω + v₀) v) =
      (2 : ℤ) ^ d * (C.card : ℤ) := by
    have hinner : ∀ ω : Vec (2 * d),
        (∑ v : Vec d, sgn (dotProduct (linAdjoint L ω + v₀) v)) =
          if ω ∈ C then (2 : ℤ) ^ d else 0 := by
      intro ω
      rw [sum_sgn_dotProduct_right]
      have hiff : (linAdjoint L ω + v₀ = 0) ↔ (ω ∈ C) := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have : linAdjoint L ω + v₀ + v₀ = 0 + v₀ := congrArg (· + v₀) h
          simpa [add_assoc, vec_add_self] using this
        · intro h; rw [h, vec_add_self]
      by_cases hmem : ω ∈ C
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem]
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hCeq : Finset.univ.filter (fun ω : Vec (2 * d) => ω ∈ C) = C := by ext ω; simp
    rw [hCeq]; ring
  have hrhs : ∑ ω : Vec (2 * d), ∑ v : Vec d, sgn (dotProduct (linAdjoint L ω + v₀) v) =
      (2 : ℤ) ^ (2 * d) := by
    rw [Finset.sum_comm]
    have hterm : ∀ v : Vec d,
        (∑ ω : Vec (2 * d), sgn (dotProduct (linAdjoint L ω + v₀) v)) =
          sgn (dotProduct v₀ v) * (if L v = 0 then (2 : ℤ) ^ (2 * d) else 0) := by
      intro v
      have h1 : ∀ ω : Vec (2 * d),
          sgn (dotProduct (linAdjoint L ω + v₀) v) =
            sgn (dotProduct v₀ v) * sgn (dotProduct ω (L v)) := by
        intro ω
        rw [add_dotProduct, dotProduct_linAdjoint, sgn_add]; ring
      simp_rw [h1, ← Finset.mul_sum, sum_sgn_dotProduct]
    simp_rw [hterm]
    have hinj : ∀ v : Vec d, (L v = 0) ↔ (v = 0) := fun v => by
      constructor
      · intro h; exact hL (by rw [h, map_zero])
      · intro h; rw [h, map_zero]
    simp_rw [hinj, mul_ite, mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, dotProduct_zero, sgn_zero, one_mul]
  have h2d_eq : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by
    rw [← pow_add, two_mul]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  have hcard : (C.card : ℤ) = (2 : ℤ) ^ d := by nlinarith
  exact_mod_cast hcard

private lemma normalFlat_coset_signed_sum_zero {d : ℕ} {B : Vec (2 * d) → ZMod 2}
    {x₀ : Vec (2 * d)} {L : Vec d →ₗ[ZMod 2] Vec (2 * d)}
    (hF : IsNormalFlat d B x₀ L) (v₀ : Vec d) (hv₀ : v₀ ≠ 0) :
    ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v₀),
      sgn (dotProduct ω x₀) * W B ω = 0 := by
  rcases hF with ⟨_, _, hvan⟩
  set C := Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v₀)
  have hsum_C : (2 : ℤ) ^ d * ∑ u ∈ C, sgn (dotProduct u x₀) * W B u = 0 := by
    have hfilt : ∀ u : Vec (2 * d),
        (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) =
          if u ∈ C then (2 : ℤ) ^ d else 0 := by
      intro u
      rw [sum_sgn_dotProduct_right]
      have hiff : (linAdjoint L u + v₀ = 0) ↔ (u ∈ C) := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have : linAdjoint L u + v₀ + v₀ = 0 + v₀ := congrArg (· + v₀) h
          simpa [add_assoc, vec_add_self] using this
        · intro h; rw [h, vec_add_self]
      by_cases hmem : u ∈ C
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem]
    have h1 : (2 : ℤ) ^ d * ∑ u ∈ C, sgn (dotProduct u x₀) * W B u =
        ∑ u : Vec (2 * d), (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) *
          (sgn (dotProduct u x₀) * W B u) := by
      simp_rw [hfilt, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        ← Finset.mul_sum]
      have hCeq : Finset.univ.filter (fun u : Vec (2 * d) => u ∈ C) = C := by ext u; simp
      rw [hCeq]
    rw [h1]
    have h2 : ∑ u : Vec (2 * d), (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) *
          (sgn (dotProduct u x₀) * W B u) =
        ∑ v : Vec d, sgn (dotProduct v₀ v) * walsh (walsh (fun z => sgn (B z))) (x₀ + L v) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      change ∑ u : Vec (2 * d), sgn (dotProduct (linAdjoint L u + v₀) v) * (sgn (dotProduct u x₀) * W B u) =
        sgn (dotProduct v₀ v) * ∑ u : Vec (2 * d), W B u * sgn (dotProduct (x₀ + L v) u)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [add_dotProduct, dotProduct_linAdjoint, dotProduct_comm_vec (x₀ + L v) u,
        dotProduct_add, sgn_add, sgn_add]
      ring
    rw [h2]
    simp_rw [walsh_walsh, hvan, sgn_zero, mul_one, ← Finset.sum_mul, sum_sgn_dotProduct_right,
      if_neg hv₀, zero_mul]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  nlinarith

private lemma coset_poisson_zero {d : ℕ} {x₀ : Vec (2 * d)}
    {L : Vec d →ₗ[ZMod 2] Vec (2 * d)} (e : Vec (2 * d) → ℝ)
    (he0 : ∀ v : Vec d, e (x₀ + L v) = 0) (v₀ : Vec d) :
    ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v₀),
      sgnR (dotProduct ω x₀) * walshR e ω = 0 := by
  set C := Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v₀)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  suffices hmul : (2 : ℝ) ^ d * ∑ ω ∈ C, sgnR (dotProduct ω x₀) * walshR e ω = 0 by
    nlinarith
  have hfilt : ∀ u : Vec (2 * d),
      (∑ v : Vec d, sgnR (dotProduct (linAdjoint L u + v₀) v)) =
        if u ∈ C then (2 : ℝ) ^ d else 0 := by
    intro u
    rw [sum_sgnR_dotProduct_right]
    have hiff : (linAdjoint L u + v₀ = 0) ↔ (u ∈ C) := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have : linAdjoint L u + v₀ + v₀ = 0 + v₀ := congrArg (· + v₀) h
        simpa [add_assoc, vec_add_self] using this
      · intro h; rw [h, vec_add_self]
    by_cases hmem : u ∈ C
    · rw [if_pos (hiff.mpr hmem), if_pos hmem]
    · rw [if_neg (mt hiff.mp hmem), if_neg hmem]
  have h1 : (2 : ℝ) ^ d * ∑ u ∈ C, sgnR (dotProduct u x₀) * walshR e u =
      ∑ u : Vec (2 * d), (∑ v : Vec d, sgnR (dotProduct (linAdjoint L u + v₀) v)) *
        (sgnR (dotProduct u x₀) * walshR e u) := by
    simp_rw [hfilt, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum]
    have hCeq : Finset.univ.filter (fun u : Vec (2 * d) => u ∈ C) = C := by ext u; simp
    rw [hCeq]
  rw [h1]
  have h2 : ∑ u : Vec (2 * d), (∑ v : Vec d, sgnR (dotProduct (linAdjoint L u + v₀) v)) *
        (sgnR (dotProduct u x₀) * walshR e u) =
      ∑ v : Vec d, sgnR (dotProduct v₀ v) * walshR (walshR e) (x₀ + L v) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ∑ u : Vec (2 * d), sgnR (dotProduct (linAdjoint L u + v₀) v) * (sgnR (dotProduct u x₀) * walshR e u) =
      sgnR (dotProduct v₀ v) * ∑ u : Vec (2 * d), walshR e u * sgnR (dotProduct (x₀ + L v) u)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [add_dotProduct, dotProduct_linAdjoint, dotProduct_comm_vec (x₀ + L v) u,
      dotProduct_add, sgnR_add, sgnR_add]
    ring
  rw [h2]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [walshR_walshR, he0 v, mul_zero, mul_zero]

/-! ### Theorem 2a: Universal Normal-Flat `L²` Parseval Inequality (All `d ≥ 1`) -/

/-- **Theorem 2a (Universal Normal-Flat `L²` Parseval Inequality)**:
    For every `d ≥ 1`, every normal bent function `B` on `𝔽₂^{2d}` vanishing on the affine
    `d`-flat `F = x₀ + im(L)`, every `K, Δ ≥ 0`, and every `w ∈ 𝒫_d(K, Δ)` sign-compatible
    with `B` **outside** `F` (with NO sign restriction on `F`), letting
    `R := ∑_{z ∉ F} (K - (-1)^{B z} w z) ≥ 0`:
    1. `∑_{v : Vec d} (w (x₀ + L v))² ≤ (1 - 1 / 2^d) * Δ² + (2 * Δ / 2^d) * R + (2 / 2^d) * R²`,
    2. `∑_{z : Vec (2*d)} (w z)² ≤ (2^{2d} - 2^d) * K² + (1 - 1 / 2^d) * Δ² - R * (K - 2 * Δ / 2^d - 2 * R / 2^d)`. -/
theorem normal_flat_parseval_l2 {d : ℕ} (_hd : 1 ≤ d)
    (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d)) (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hF : IsNormalFlat d B x₀ L)
    (K Δ : ℝ) (_hK : 0 ≤ K) (_hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K Δ w)
    (hwOut : ∀ z : Vec (2 * d), (∀ v : Vec d, z ≠ x₀ + L v) → 0 ≤ sgnR (B z) * w z) :
    let F_set : Finset (Vec (2 * d)) := Finset.univ.image (fun v : Vec d => x₀ + L v)
    let R : ℝ := ∑ z ∈ Finset.univ \ F_set, (K - sgnR (B z) * w z)
    0 ≤ R ∧
    (∑ v : Vec d, (w (x₀ + L v)) ^ 2 ≤
      (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 + (2 * Δ / (2 : ℝ) ^ d) * R + (2 / (2 : ℝ) ^ d) * R ^ 2) ∧
    (∑ z : Vec (2 * d), (w z) ^ 2 ≤
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 + (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 -
        R * (K - 2 * Δ / (2 : ℝ) ^ d - 2 * R / (2 : ℝ) ^ d)) := by
  classical
  set fMap : Vec d → Vec (2 * d) := fun v => x₀ + L v
  have hfMap_inj : Function.Injective fMap := fun v₁ v₂ h => by
    have h1 : L v₁ = L v₂ := add_left_cancel h
    exact hF.2.1 h1
  set F_set : Finset (Vec (2 * d)) := Finset.univ.image fMap
  have hF_card : F_set.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ hfMap_inj, Finset.card_univ, card_vec]
  set r : Vec (2 * d) → ℝ := fun z => K - sgnR (B z) * w z
  set R : ℝ := ∑ z ∈ Finset.univ \ F_set, r z
  have hr_bounds : ∀ z ∈ Finset.univ \ F_set, 0 ≤ r z ∧ r z ≤ K := by
    intro z hz
    have hnotF : ∀ v : Vec d, z ≠ x₀ + L v := by
      intro v hv
      have hmem : z ∈ F_set := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv.symm⟩
      exact (Finset.mem_sdiff.mp hz).2 hmem
    have hnn := hwOut z hnotF
    have hle : sgnR (B z) * w z ≤ K := by
      calc sgnR (B z) * w z ≤ |sgnR (B z) * w z| := le_abs_self _
        _ = |w z| := by rw [abs_mul, abs_sgnR, one_mul]
        _ ≤ K := hwP.1 z
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun z hz => (hr_bounds z hz).1
  set e : Vec (2 * d) → ℝ := fun z => if z ∈ F_set then 0 else sgnR (B z) * r z
  have he_F : ∀ v : Vec d, e (x₀ + L v) = 0 := fun v => by
    have hmem : x₀ + L v ∈ F_set := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    simp [e, hmem]
  set uF : Vec d → ℝ := fun v => w (x₀ + L v)
  -- Express `w z = K * sgnR (B z) + (if z ∈ F_set then w z - K else 0) - e z`!
  have hw_decomp : ∀ z : Vec (2 * d),
      w z = K * sgnR (B z) + (if z ∈ F_set then w z - K else 0) - e z := by
    intro z
    by_cases hz : z ∈ F_set
    · rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
      simp only [e, fMap, if_pos hz, hF.2.2 v, sgnR_zero]; ring
    · simp only [e, r, if_neg hz, add_zero]
      have hsq := sgnR_mul_self (B z)
      linear_combination -w z * hsq
  -- Exact Walsh transform of `w`:
  have hwalsh_w : ∀ ω : Vec (2 * d),
      walshR w ω = K * (W B ω : ℝ) +
        sgnR (dotProduct ω x₀) * (walshR uF (linAdjoint L ω) -
          K * (if linAdjoint L ω = 0 then (2 : ℝ) ^ d else 0)) - walshR e ω := by
    intro ω
    have h1 : walshR w ω =
        K * walshR (fun z => sgnR (B z)) ω +
        walshR (fun z => if z ∈ F_set then w z - K else 0) ω - walshR e ω := by
      simp only [walshR]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      conv_lhs => rw [hw_decomp z]
      ring
    have h2 : walshR (fun z => sgnR (B z)) ω = (W B ω : ℝ) := walshR_sgn B ω
    have h3 : walshR (fun z => if z ∈ F_set then w z - K else 0) ω =
        sgnR (dotProduct ω x₀) * (walshR uF (linAdjoint L ω) -
          K * (if linAdjoint L ω = 0 then (2 : ℝ) ^ d else 0)) := by
      simp only [walshR, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)]
      have hpt : ∀ v : Vec d,
          (w (fMap v) - K) * sgnR (dotProduct ω (fMap v)) =
            sgnR (dotProduct ω x₀) *
              (uF v * sgnR (dotProduct (linAdjoint L ω) v) -
                K * sgnR (dotProduct (linAdjoint L ω) v)) := fun v => by
        simp only [fMap, uF]
        rw [dotProduct_add, dotProduct_linAdjoint, sgnR_add]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_sgnR_dotProduct_right]
    rw [h1, h2, h3]
  -- At `ω = 0`: `walshR uF 0 = walshR e 0`, hence `|walshR uF 0| ≤ R`!
  have huF0_eq : walshR uF 0 = walshR e 0 := by
    have h0 := hwalsh_w 0
    have hW0 : (W B 0 : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast normalFlat_W_zero hF
    rw [walshR_zero, hwP.2.1, hW0, map_zero, if_pos rfl, zero_dotProduct, sgnR_zero, one_mul] at h0
    linarith
  have huF0_abs : |walshR uF 0| ≤ R := by
    rw [huF0_eq, walshR_zero]
    calc |∑ z : Vec (2 * d), e z| ≤ ∑ z : Vec (2 * d), |e z| := Finset.abs_sum_le_sum_abs _ _
      _ = R := by
          have hpt : ∀ z : Vec (2 * d), |e z| = if z ∈ F_set then 0 else r z := fun z => by
            by_cases hz : z ∈ F_set
            · simp [e, hz]
            · have hz' : z ∈ Finset.univ \ F_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
              simp only [e, if_neg hz, abs_mul, abs_sgnR, one_mul, abs_of_nonneg (hr_bounds z hz').1]
          simp_rw [hpt]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
          congr 1; ext z; simp
  -- Define `σB ω := (W B ω : ℝ) / 2^d ∈ {±1}` and `μ v := (1 / 2^d) * ∑_{Lᵀ ω = v} σB ω * walshR e ω`!
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  set σB : Vec (2 * d) → ℝ := fun ω => (W B ω : ℝ) / (2 : ℝ) ^ d
  have hσB_sq : ∀ ω : Vec (2 * d), σB ω * σB ω = 1 := fun ω => by
    have hbent : |(W B ω : ℝ)| = (2 : ℝ) ^ d := by exact_mod_cast hF.1 ω
    have hsq : (W B ω : ℝ) ^ 2 = ((2 : ℝ) ^ d) ^ 2 := by rw [← sq_abs, hbent]
    simp only [σB]; field_simp; linarith
  set μ : Vec d → ℝ := fun v =>
    (1 / (2 : ℝ) ^ d) *
      ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v),
        σB ω * walshR e ω
  -- Step 1: For every `v ≠ 0`, `|walshR uF v| ≤ Δ + μ v`!
  have huFv_bd : ∀ v : Vec d, v ≠ 0 → |walshR uF v| ≤ Δ + μ v := by
    intro v hv
    set C := Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v)
    have hC_card : (C.card : ℝ) = (2 : ℝ) ^ d := by
      exact_mod_cast card_coset_linAdjoint L hF.2.1 v
    set τ : Vec (2 * d) → ℝ := fun ω => sgnR (dotProduct ω x₀) * σB ω
    have hτ_sq : ∀ ω : Vec (2 * d), τ ω * τ ω = 1 := fun ω => by
      simp only [τ]
      calc sgnR (dotProduct ω x₀) * σB ω * (sgnR (dotProduct ω x₀) * σB ω)
          = (sgnR (dotProduct ω x₀) * sgnR (dotProduct ω x₀)) * (σB ω * σB ω) := by ring
        _ = 1 := by rw [sgnR_mul_self, hσB_sq, one_mul]
    have hτ_abs : ∀ ω : Vec (2 * d), |τ ω| = 1 := fun ω => by
      have h1 : (τ ω) ^ 2 = 1 := by rw [sq]; exact hτ_sq ω
      have h2 : |τ ω| ^ 2 = 1 ^ 2 := by rw [sq_abs, h1]; norm_num
      nlinarith [abs_nonneg (τ ω)]
    have hτ_sum : ∑ ω ∈ C, τ ω = 0 := by
      have hz := normalFlat_coset_signed_sum_zero hF v hv
      have hR : (∑ ω ∈ C, sgnR (dotProduct ω x₀) * (W B ω : ℝ)) = 0 := by
        have hcast : ((∑ ω ∈ C, sgn (dotProduct ω x₀) * W B ω : ℤ) : ℝ) = 0 := by
          exact_mod_cast hz
        simpa [sgnR] using hcast
      have hrew : ∑ ω ∈ C, τ ω = (1 / (2 : ℝ) ^ d) * ∑ ω ∈ C, sgnR (dotProduct ω x₀) * (W B ω : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by simp only [τ, σB]; ring
      rw [hrew, hR, mul_zero]
    have hpois : ∑ ω ∈ C, sgnR (dotProduct ω x₀) * walshR e ω = 0 := coset_poisson_zero e he_F v
    have hprod_e : ∀ ω : Vec (2 * d), τ ω * (sgnR (dotProduct ω x₀) * walshR e ω) = σB ω * walshR e ω := fun ω => by
      simp only [τ]
      calc sgnR (dotProduct ω x₀) * σB ω * (sgnR (dotProduct ω x₀) * walshR e ω)
          = (sgnR (dotProduct ω x₀) * sgnR (dotProduct ω x₀)) * (σB ω * walshR e ω) := by ring
        _ = σB ω * walshR e ω := by rw [sgnR_mul_self, one_mul]
    have hω_eval : ∀ ω ∈ C, sgnR (dotProduct ω x₀) * walshR w ω =
        (2 : ℝ) ^ d * K * τ ω + walshR uF v - sgnR (dotProduct ω x₀) * walshR e ω := by
      intro ω hω
      have hLv : linAdjoint L ω = v := (Finset.mem_filter.mp hω).2
      have hwω := hwalsh_w ω
      rw [hLv, if_neg hv, mul_zero, sub_zero] at hwω
      rw [hwω]
      have hsqx := sgnR_mul_self (dotProduct ω x₀)
      have hW_eq : (W B ω : ℝ) = (2 : ℝ) ^ d * σB ω := by simp only [σB]; field_simp
      rw [hW_eq]
      simp only [τ]
      linear_combination (walshR uF v) * hsqx
    have hω_bd : ∀ ω ∈ C, |sgnR (dotProduct ω x₀) * walshR w ω| ≤ (2 : ℝ) ^ d * K + Δ := by
      intro ω hω
      have hLv : linAdjoint L ω = v := (Finset.mem_filter.mp hω).2
      have hne : ω ≠ 0 := by intro h0; rw [h0, map_zero] at hLv; exact hv hLv.symm
      rw [abs_mul, abs_sgnR, one_mul]
      exact hwP.2.2 ω hne
    -- Upper bound on `walshR uF v` via `(1 + τ ω) ≥ 0`:
    have hub_pos : (2 : ℝ) ^ d * walshR uF v ≤ (2 : ℝ) ^ d * Δ + ∑ ω ∈ C, σB ω * walshR e ω := by
      have hpt : ∀ ω ∈ C,
          (1 + τ ω) * walshR uF v ≤
            (1 + τ ω) * Δ + (1 + τ ω) * (sgnR (dotProduct ω x₀) * walshR e ω) := by
        intro ω hω
        have hnn : 0 ≤ 1 + τ ω := by linarith [(abs_le.mp (le_of_eq (hτ_abs ω))).1]
        have hle := (abs_le.mp (hω_bd ω hω)).2
        rw [hω_eval ω hω] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hnn
        have hτ1 : (1 + τ ω) * τ ω = 1 + τ ω := by linear_combination hτ_sq ω
        have hcancel : (1 + τ ω) * ((2 : ℝ) ^ d * K * τ ω) = (1 + τ ω) * ((2 : ℝ) ^ d * K) := by
          linear_combination (2 : ℝ) ^ d * K * hτ1
        linarith
      have hsum := Finset.sum_le_sum hpt
      have hlhs : ∑ ω ∈ C, (1 + τ ω) * walshR uF v = (2 : ℝ) ^ d * walshR uF v := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hC_card, hτ_sum, add_zero]
      have hrhs : ∑ ω ∈ C, ((1 + τ ω) * Δ + (1 + τ ω) * (sgnR (dotProduct ω x₀) * walshR e ω)) =
          (2 : ℝ) ^ d * Δ + ∑ ω ∈ C, σB ω * walshR e ω := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one, hC_card, hτ_sum, add_zero]
        congr 1
        have hsplit : ∀ ω ∈ C, (1 + τ ω) * (sgnR (dotProduct ω x₀) * walshR e ω) =
            sgnR (dotProduct ω x₀) * walshR e ω + σB ω * walshR e ω := fun ω _ => by
          rw [add_mul, one_mul, hprod_e ω]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hpois, zero_add]
      linarith
    -- Upper bound on `-walshR uF v` via `(1 - τ ω) ≥ 0`:
    have hub_neg : (2 : ℝ) ^ d * (-walshR uF v) ≤ (2 : ℝ) ^ d * Δ + ∑ ω ∈ C, σB ω * walshR e ω := by
      have hpt : ∀ ω ∈ C,
          (1 - τ ω) * (-walshR uF v) ≤
            (1 - τ ω) * Δ - (1 - τ ω) * (sgnR (dotProduct ω x₀) * walshR e ω) := by
        intro ω hω
        have hnn : 0 ≤ 1 - τ ω := by linarith [(abs_le.mp (le_of_eq (hτ_abs ω))).2]
        have hle := (abs_le.mp (hω_bd ω hω)).1
        rw [hω_eval ω hω] at hle
        have hle' : -((2 : ℝ) ^ d * K * τ ω + walshR uF v - sgnR (dotProduct ω x₀) * walshR e ω) ≤
            (2 : ℝ) ^ d * K + Δ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle' hnn
        have hτ2 : (1 - τ ω) * (-τ ω) = 1 - τ ω := by linear_combination hτ_sq ω
        have hcancel : (1 - τ ω) * (-((2 : ℝ) ^ d * K * τ ω)) = (1 - τ ω) * ((2 : ℝ) ^ d * K) := by
          linear_combination (2 : ℝ) ^ d * K * hτ2
        linarith
      have hsum := Finset.sum_le_sum hpt
      have hlhs : ∑ ω ∈ C, (1 - τ ω) * (-walshR uF v) = (2 : ℝ) ^ d * (-walshR uF v) := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hC_card, hτ_sum, sub_zero]
      have hrhs : ∑ ω ∈ C, ((1 - τ ω) * Δ - (1 - τ ω) * (sgnR (dotProduct ω x₀) * walshR e ω)) =
          (2 : ℝ) ^ d * Δ + ∑ ω ∈ C, σB ω * walshR e ω := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one, hC_card, hτ_sum, sub_zero]
        have hsplit : ∀ ω ∈ C, (1 - τ ω) * (sgnR (dotProduct ω x₀) * walshR e ω) =
            sgnR (dotProduct ω x₀) * walshR e ω - σB ω * walshR e ω := fun ω _ => by
          rw [sub_mul, one_mul, hprod_e ω]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hpois, zero_sub, sub_neg_eq_add]
      linarith
    have hμ_mul : (2 : ℝ) ^ d * μ v = ∑ ω ∈ C, σB ω * walshR e ω := by
      simp only [μ, C]; field_simp
    rw [abs_le]
    constructor <;> nlinarith
  -- Step 2: `μ 0 = 0`, `∑ v, μ v = R`, and `∑ v, (μ v)^2 ≤ R^2`!
  have hμ0 : μ 0 = 0 := by
    simp only [μ]
    have hrew : ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = 0),
        σB ω * walshR e ω =
      ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = 0),
        sgnR (dotProduct ω x₀) * walshR e ω := by
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hker : linAdjoint L ω = 0 := (Finset.mem_filter.mp hω).2
      have hW := normalFlat_W_eq hF ω hker
      have hWR : (W B ω : ℝ) = sgnR (dotProduct ω x₀) * (2 : ℝ) ^ d := by
        have : ((W B ω : ℤ) : ℝ) = ((sgn (dotProduct ω x₀) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
          exact_mod_cast hW
        simpa [sgnR] using this
      simp only [σB, hWR]; field_simp
    rw [hrew, coset_poisson_zero e he_F 0, mul_zero]
  have hμ_sum : ∑ v : Vec d, μ v = R := by
    have hfib : ∑ v : Vec d, ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v),
        σB ω * walshR e ω = ∑ ω : Vec (2 * d), σB ω * walshR e ω :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have h1 : ∑ v : Vec d, μ v = (1 / (2 : ℝ) ^ d) * ∑ ω : Vec (2 * d), σB ω * walshR e ω := by
      simp only [μ, ← Finset.mul_sum, hfib]
    have h2 : ∑ ω : Vec (2 * d), σB ω * walshR e ω =
        (1 / (2 : ℝ) ^ d) * ∑ ω : Vec (2 * d), walshR (fun z => sgnR (B z)) ω * walshR e ω := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
      rw [walshR_sgn]; simp only [σB]; ring
    rw [h1, h2, sum_walshR_mul]
    have hpow : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← pow_add, two_mul]
    have hsum_e : ∑ z : Vec (2 * d), sgnR (B z) * e z = R := by
      have hpt : ∀ z : Vec (2 * d), sgnR (B z) * e z = if z ∈ F_set then 0 else r z := fun z => by
        by_cases hz : z ∈ F_set
        · simp [e, hz]
        · simp only [e, if_neg hz, ← mul_assoc, sgnR_mul_self, one_mul]
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1; ext z; simp
    rw [hsum_e, hpow]; field_simp
  have hμ_sq_sum : ∑ v : Vec d, (μ v) ^ 2 ≤ R ^ 2 := by
    have hwalsh_μ : ∀ y : Vec d, walshR μ y = ∑ z : Vec (2 * d), e z * sgnR (B (z + L y)) := by
      intro y
      have h1 : walshR μ y =
          (1 / (2 : ℝ) ^ d) *
            ∑ v : Vec d, ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v),
              σB ω * walshR e ω * sgnR (dotProduct (linAdjoint L ω) y) := by
        change ∑ v : Vec d, μ v * sgnR (dotProduct y v) = _
        simp only [μ, mul_assoc, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hLv : linAdjoint L ω = v := (Finset.mem_filter.mp hω).2
        rw [hLv, dotProduct_comm_vec y v, mul_assoc]
      rw [h1]
      have hfib : ∑ v : Vec d, ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v),
          σB ω * walshR e ω * sgnR (dotProduct (linAdjoint L ω) y) =
        ∑ ω : Vec (2 * d), σB ω * walshR e ω * sgnR (dotProduct (linAdjoint L ω) y) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hfib]
      have h2 : ∑ ω : Vec (2 * d), σB ω * walshR e ω * sgnR (dotProduct (linAdjoint L ω) y) =
          (1 / (2 : ℝ) ^ d) *
            ∑ z : Vec (2 * d), e z * walshR (walshR (fun t => sgnR (B t))) (z + L y) := by
        have hexp : ∀ ω : Vec (2 * d),
            σB ω * walshR e ω * sgnR (dotProduct (linAdjoint L ω) y) =
            (1 / (2 : ℝ) ^ d) * ∑ z : Vec (2 * d),
              e z * (walshR (fun t => sgnR (B t)) ω * sgnR (dotProduct (z + L y) ω)) := by
          intro ω
          rw [walshR_sgn]
          change σB ω * (∑ z : Vec (2 * d), e z * sgnR (dotProduct ω z)) * sgnR (dotProduct (linAdjoint L ω) y) = _
          simp only [σB, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [dotProduct_linAdjoint, dotProduct_comm_vec (z + L y) ω, dotProduct_add, sgnR_add]
          ring
        simp_rw [hexp, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        change ∑ ω : Vec (2 * d), e z * (walshR (fun t => sgnR (B t)) ω * sgnR (dotProduct (z + L y) ω)) =
          e z * ∑ ω : Vec (2 * d), walshR (fun t => sgnR (B t)) ω * sgnR (dotProduct (z + L y) ω)
        rw [Finset.mul_sum]
      rw [h2]
      simp_rw [walshR_walshR]
      have hpow : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← pow_add, two_mul]
      simp only [hpow]
      have hpull : ∑ z : Vec (2 * d), e z * ((2 : ℝ) ^ d * (2 : ℝ) ^ d * sgnR (B (z + L y))) =
          ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * ∑ z : Vec (2 * d), e z * sgnR (B (z + L y)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull]; field_simp
    have hbd_y : ∀ y : Vec d, (walshR μ y) ^ 2 ≤ R ^ 2 := by
      intro y
      have habs : |walshR μ y| ≤ R := by
        rw [hwalsh_μ y]
        calc |∑ z : Vec (2 * d), e z * sgnR (B (z + L y))|
            ≤ ∑ z : Vec (2 * d), |e z * sgnR (B (z + L y))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z : Vec (2 * d), |e z| := by
              refine Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_sgnR, mul_one]
          _ = R := by
              have hpt : ∀ z : Vec (2 * d), |e z| = if z ∈ F_set then 0 else r z := fun z => by
                by_cases hz : z ∈ F_set
                · simp [e, hz]
                · have hz' : z ∈ Finset.univ \ F_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
                  simp only [e, if_neg hz, abs_mul, abs_sgnR, one_mul, abs_of_nonneg (hr_bounds z hz').1]
              simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, zero_add]
              congr 1; ext z; simp
      rw [← sq_abs (walshR μ y)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hP := parsevalR μ
    have hsum_bd : ∑ y : Vec d, (walshR μ y) ^ 2 ≤ (2 : ℝ) ^ d * R ^ 2 := by
      calc ∑ y : Vec d, (walshR μ y) ^ 2 ≤ ∑ _y : Vec d, R ^ 2 := Finset.sum_le_sum fun y _ => hbd_y y
        _ = (2 : ℝ) ^ d * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  -- Step 3: Parseval on `uF` yields the flat `L²` bound!
  have hflat_l2 : ∑ v : Vec d, (uF v) ^ 2 ≤
      (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 + (2 * Δ / (2 : ℝ) ^ d) * R + (2 / (2 : ℝ) ^ d) * R ^ 2 := by
    have hPuF := parsevalR uF
    have hsplit : ∑ v : Vec d, (walshR uF v) ^ 2 =
        (walshR uF 0) ^ 2 + ∑ v ∈ Finset.univ.erase (0 : Vec d), (walshR uF v) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vec d))).symm
    have h0sq : (walshR uF 0) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (walshR uF 0)]; exact pow_le_pow_left₀ (abs_nonneg _) huF0_abs 2
    have hnz_sq : ∑ v ∈ Finset.univ.erase (0 : Vec d), (walshR uF v) ^ 2 ≤
        ((2 : ℝ) ^ d - 1) * Δ ^ 2 + 2 * Δ * R + R ^ 2 := by
      have hpt : ∀ v ∈ Finset.univ.erase (0 : Vec d), (walshR uF v) ^ 2 ≤ (Δ + μ v) ^ 2 := by
        intro v hv
        have hne : v ≠ 0 := (Finset.mem_erase.mp hv).1
        rw [← sq_abs (walshR uF v)]
        exact pow_le_pow_left₀ (abs_nonneg _) (huFv_bd v hne) 2
      have h1 := Finset.sum_le_sum hpt
      have hexp : ∑ v ∈ Finset.univ.erase (0 : Vec d), (Δ + μ v) ^ 2 =
          ((Finset.univ.erase (0 : Vec d)).card : ℝ) * Δ ^ 2 +
            2 * Δ * ∑ v ∈ Finset.univ.erase (0 : Vec d), μ v +
            ∑ v ∈ Finset.univ.erase (0 : Vec d), (μ v) ^ 2 := by
        have hrew : ∀ v : Vec d, (Δ + μ v) ^ 2 = Δ ^ 2 + 2 * Δ * μ v + (μ v) ^ 2 := fun v => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hcard_er : ((Finset.univ.erase (0 : Vec d)).card : ℝ) = (2 : ℝ) ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
        have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        rw [Nat.cast_sub hge1]; push_cast; ring
      have hμ_er : ∑ v ∈ Finset.univ.erase (0 : Vec d), μ v = R := by
        have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ (0 : Vec d))
        rw [hμ0, zero_add] at this; linarith
      have hμ2_er : ∑ v ∈ Finset.univ.erase (0 : Vec d), (μ v) ^ 2 ≤ R ^ 2 := by
        have := Finset.add_sum_erase Finset.univ (fun v => (μ v) ^ 2) (Finset.mem_univ (0 : Vec d))
        rw [hμ0] at this; linarith
      rw [hexp, hcard_er, hμ_er] at h1
      linarith
    have hmul : (2 : ℝ) ^ d * ∑ v : Vec d, (uF v) ^ 2 ≤
        ((2 : ℝ) ^ d - 1) * Δ ^ 2 + 2 * Δ * R + 2 * R ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt h2d_pos)
    have hrew : (((2 : ℝ) ^ d - 1) * Δ ^ 2 + 2 * Δ * R + 2 * R ^ 2) / (2 : ℝ) ^ d =
        (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 + (2 * Δ / (2 : ℝ) ^ d) * R + (2 / (2 : ℝ) ^ d) * R ^ 2 := by
      field_simp
    have hlhs' : ((2 : ℝ) ^ d * ∑ v : Vec d, (uF v) ^ 2) / (2 : ℝ) ^ d = ∑ v : Vec d, (uF v) ^ 2 := by
      field_simp
    rw [hlhs', hrew] at hdiv
    exact hdiv
  -- Step 4: Combine with `∑_{z ∉ F} (w z)^2 ≤ (2^{2d} - 2^d) K^2 - K * R`!
  have hout_l2 : ∑ z ∈ Finset.univ \ F_set, (w z) ^ 2 ≤
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 - K * R := by
    have hpt : ∀ z ∈ Finset.univ \ F_set, (w z) ^ 2 ≤ K ^ 2 - K * r z := by
      intro z hz
      have h1 := hr_bounds z hz
      have hsq : (w z) ^ 2 = (K - r z) ^ 2 := by
        have h2 : sgnR (B z) * w z = K - r z := by simp only [r]; ring
        have h3 : (sgnR (B z) * w z) ^ 2 = (w z) ^ 2 := by
          rw [mul_pow, sq, sgnR_mul_self, one_mul]
        rw [← h3, h2]
      rw [hsq]; nlinarith [h1.1, h1.2]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hcard_out : ((Finset.univ \ F_set).card : ℝ) = (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_vec, hF_card]
      have hle : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hcard_out] at hsum
    exact hsum
  have htot_split : ∑ z : Vec (2 * d), (w z) ^ 2 =
      (∑ v : Vec d, (uF v) ^ 2) + ∑ z ∈ Finset.univ \ F_set, (w z) ^ 2 := by
    have h1 := (Finset.sum_sdiff (Finset.subset_univ F_set) (f := fun z => (w z) ^ 2)).symm
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)] at h1
    linarith
  refine ⟨hR_nn, hflat_l2, ?_⟩
  rw [htot_split]
  have halg :
      ((1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 + (2 * Δ / (2 : ℝ) ^ d) * R + (2 / (2 : ℝ) ^ d) * R ^ 2) +
      (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 - K * R) =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 + (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 -
        R * (K - 2 * Δ / (2 : ℝ) ^ d - 2 * R / (2 : ℝ) ^ d) := by ring
  linarith

/-! ### Theorem 2b: All-`Δ` Exact Parabola for Normal-Flat Modifications -/

/-- Exact normal-flat `A_F` linear inequality extracted from Theorem 3's dual `H`:
    for `g = B ⊕ 1_{x₀ + L(S)}` with `μ₀ = 1 - 2|S|/2^d`, `β = M_F(S)/2^d`, and `γ = |μ₀| + β`,
    every `w ∈ 𝒫_d(K, Δ)` sign-compatible with `g` satisfies
    `∑_{v : Vec d} |w (x₀ + L v)| ≤ (1 - 1 / 2^d) * M_F(S) * Δ + γ * R`. -/
lemma normal_flat_AF_linear_bound {d : ℕ} (hd : 1 ≤ d)
    (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d)) (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hF : IsNormalFlat d B x₀ L)
    (S : Finset (Vec d)) (M : ℕ)
    (hM : ∀ v : Vec d, v ≠ 0 → |W (flatInd S) v| ≤ (M : ℤ))
    (K Δ : ℝ) (_hK : 0 ≤ K) (_hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K Δ w)
    (hwS : HasSign (fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0) w) :
    let F_set : Finset (Vec (2 * d)) := Finset.univ.image (fun v : Vec d => x₀ + L v)
    let R : ℝ := ∑ z ∈ Finset.univ \ F_set, (K - sgnR (B z) * w z)
    let γ : ℝ := |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ d + (M : ℝ) / (2 : ℝ) ^ d
    ∑ v : Vec d, |w (x₀ + L v)| ≤ (1 - 1 / (2 : ℝ) ^ d) * (M : ℝ) * Δ + γ * R := by
  classical
  set fMap : Vec d → Vec (2 * d) := fun v => x₀ + L v
  have hfMap_inj : Function.Injective fMap := fun v₁ v₂ h => hF.2.1 (add_left_cancel h)
  set F_set : Finset (Vec (2 * d)) := Finset.univ.image fMap
  set g : Vec (2 * d) → ZMod 2 := fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0
  set μ₀ : ℝ := (W (flatInd S) 0 : ℝ) / (2 : ℝ) ^ d
  set β : ℝ := (M : ℝ) / (2 : ℝ) ^ d
  set γ : ℝ := |μ₀| + β
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2_2d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
  have hpow_mul : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← pow_add, two_mul]
  -- Define the exact same dual `H` as in `universal_normal_flat_l1`:
  set H : Vec (2 * d) → ℝ := fun z =>
    if z ∈ F_set then sgnR (g z) else μ₀ + β * sgnR (B z)
  -- Step 1: Evaluate `∑ z, H z * w z` directly!
  set R : ℝ := ∑ z ∈ Finset.univ \ F_set, (K - sgnR (B z) * w z)
  have hHw_lb :
      (∑ v : Vec d, |w (x₀ + L v)|) + β * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K - γ * R ≤
        ∑ z : Vec (2 * d), H z * w z := by
    have hsplit : ∑ z : Vec (2 * d), H z * w z =
        (∑ z ∈ F_set, H z * w z) + ∑ z ∈ Finset.univ \ F_set, H z * w z := by
      rw [← Finset.sum_sdiff (Finset.subset_univ F_set)]
      ring
    have hF_part : ∑ z ∈ F_set, H z * w z = ∑ v : Vec d, |w (x₀ + L v)| := by
      have h1 : ∑ z ∈ F_set, H z * w z = ∑ z ∈ F_set, |w z| := by
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [H, if_pos hz]
        exact (abs_eq_sgnR_mul_of_hasSign hwS z).symm
      rw [h1, Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)]
    -- Outside `F_set`, `g z = B z`, so `r z = K - sgnR (B z) * w z ∈ [0, K]` and `w z = (K - r z) * sgnR (B z)`!
    have hg_out : ∀ z ∈ Finset.univ \ F_set, g z = B z := by
      intro z hz
      have hnot : ¬ ∃ v ∈ S, x₀ + L v = z := by
        rintro ⟨v, _, rfl⟩
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      simp [g, hnot]
    have hr_nn : ∀ z ∈ Finset.univ \ F_set, 0 ≤ K - sgnR (B z) * w z := by
      intro z hz
      have : sgnR (B z) * w z ≤ K := by
        calc sgnR (B z) * w z ≤ |sgnR (B z) * w z| := le_abs_self _
          _ = |w z| := by rw [abs_mul, abs_sgnR, one_mul]
          _ ≤ K := hwP.1 z
      linarith
    have hout_pt : ∀ z ∈ Finset.univ \ F_set,
        H z * w z ≥ β * K + μ₀ * K * sgnR (B z) - γ * (K - sgnR (B z) * w z) := by
      intro z hz
      have hnotF : z ∉ F_set := (Finset.mem_sdiff.mp hz).2
      have hsq := sgnR_mul_self (B z)
      have hrew : H z * w z =
          β * K + μ₀ * K * sgnR (B z) - (β + μ₀ * sgnR (B z)) * (K - sgnR (B z) * w z) := by
        simp only [H, if_neg hnotF]
        linear_combination -(μ₀ * w z) * hsq
      rw [hrew]
      have hcoef : β + μ₀ * sgnR (B z) ≤ γ := by
        have h1 : μ₀ * sgnR (B z) ≤ |μ₀| := by
          calc μ₀ * sgnR (B z) ≤ |μ₀ * sgnR (B z)| := le_abs_self _
            _ = |μ₀| := by rw [abs_mul, abs_sgnR, mul_one]
        simp only [γ]; linarith
      have hprod := mul_le_mul_of_nonneg_right hcoef (hr_nn z hz)
      linarith
    have hout_sum := Finset.sum_le_sum hout_pt
    have hsum_sgnB_out : ∑ z ∈ Finset.univ \ F_set, sgnR (B z) = 0 := by
      have htot : ∑ z : Vec (2 * d), sgnR (B z) = (2 : ℝ) ^ d := by
        have := walshR_sgn B 0
        rw [walshR_zero] at this
        have hW0 : (W B 0 : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast normalFlat_W_zero hF
        linarith
      have hFsum : ∑ z ∈ F_set, sgnR (B z) = (2 : ℝ) ^ d := by
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)]
        simp only [fMap, hF.2.2, sgnR_zero, Finset.sum_const, Finset.card_univ, card_vec,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ F_set) (f := fun z => sgnR (B z))
      linarith
    have hcard_out : ((Finset.univ \ F_set).card : ℝ) = (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d := by
      have hFc : F_set.card = 2 ^ d := by
        rw [Finset.card_image_of_injective _ hfMap_inj, Finset.card_univ, card_vec]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_vec, hFc]
      have hle : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_sub hle]; push_cast; ring
    have hrhs_simp : ∑ z ∈ Finset.univ \ F_set,
        (β * K + μ₀ * K * sgnR (B z) - γ * (K - sgnR (B z) * w z)) =
        β * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K - γ * R := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, hcard_out, hsum_sgnB_out, mul_zero, add_zero]
      simp only [R]; ring
    rw [hsplit, hF_part]; linarith
  -- Step 2: Upper bound `∑ z, H z * w z` via Plancherel + exact `∑_{ω ≠ 0} |walshR H ω| = (2^{2d} - 2^d) * M`!
  -- Compute `walshR H ω` for `ω ≠ 0`:
  set indF : Vec (2 * d) → ℝ := fun z => if z ∈ F_set then sgnR (g z) else 0
  have hH_decomp : ∀ z : Vec (2 * d),
      H z = (μ₀ + β * sgnR (B z)) + indF z - (μ₀ + β) * (if z ∈ F_set then 1 else 0) := by
    intro z
    by_cases hz : z ∈ F_set
    · rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
      simp only [H, indF, fMap, if_pos hz, hF.2.2 v, sgnR_zero]; ring
    · simp only [H, indF, if_neg hz]; ring
  have hwalsh_indF : ∀ ω : Vec (2 * d),
      walshR indF ω = sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ) := by
    intro ω
    simp only [walshR, indF, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)]
    have hpt : ∀ v : Vec d,
        sgnR (g (fMap v)) * sgnR (dotProduct ω (fMap v)) =
          sgnR (dotProduct ω x₀) * (sgnR (flatInd S v) * sgnR (dotProduct (linAdjoint L ω) v)) := fun v => by
      have hg_v : g (fMap v) = flatInd S v := by
        have hiff : (∃ u ∈ S, x₀ + L u = x₀ + L v) ↔ v ∈ S := by
          constructor
          · rintro ⟨u, hu, heq⟩; rw [← hfMap_inj heq]; exact hu
          · intro hv; exact ⟨v, hv, rfl⟩
        simp only [g, fMap, hF.2.2 v, zero_add, flatInd]
        by_cases hv : v ∈ S
        · rw [if_pos (hiff.mpr hv), if_pos hv]
        · rw [if_neg (mt hiff.mp hv), if_neg hv]
      rw [hg_v]; simp only [fMap]
      rw [dotProduct_add, dotProduct_linAdjoint, sgnR_add]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [show (∑ v : Vec d, sgnR (flatInd S v) * sgnR (dotProduct (linAdjoint L ω) v)) =
      walshR (fun v => sgnR (flatInd S v)) (linAdjoint L ω) from rfl, walshR_sgn]
  have hwalsh_1F : ∀ ω : Vec (2 * d),
      walshR (fun z => if z ∈ F_set then (1 : ℝ) else 0) ω =
        sgnR (dotProduct ω x₀) * (if linAdjoint L ω = 0 then (2 : ℝ) ^ d else 0) := by
    intro ω
    simp only [walshR, ite_mul, zero_mul, one_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)]
    have hpt : ∀ v : Vec d,
        sgnR (dotProduct ω (fMap v)) =
          sgnR (dotProduct ω x₀) * sgnR (dotProduct (linAdjoint L ω) v) := fun v => by
      simp only [fMap]; rw [dotProduct_add, dotProduct_linAdjoint, sgnR_add]
    simp_rw [hpt, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
  have hwalsh_H : ∀ ω : Vec (2 * d), ω ≠ 0 →
      walshR H ω = β * (W B ω : ℝ) + walshR indF ω -
        (μ₀ + β) * sgnR (dotProduct ω x₀) * (if linAdjoint L ω = 0 then (2 : ℝ) ^ d else 0) := by
    intro ω hω
    have h1 : walshR H ω =
        μ₀ * walshR (fun _ => (1 : ℝ)) ω + β * walshR (fun z => sgnR (B z)) ω +
        walshR indF ω - (μ₀ + β) * walshR (fun z => if z ∈ F_set then (1 : ℝ) else 0) ω := by
      simp only [walshR]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hH_decomp z]; ring
    have hconst : walshR (fun _ => (1 : ℝ)) ω = 0 := by
      simp only [walshR, one_mul, sum_sgnR_dotProduct_right, if_neg hω]
    rw [h1, hconst, mul_zero, zero_add, walshR_sgn, hwalsh_1F]; ring
  set σB : Vec (2 * d) → ℝ := fun ω => (W B ω : ℝ) / (2 : ℝ) ^ d
  have hσB_abs : ∀ ω : Vec (2 * d), |σB ω| = 1 := fun ω => by
    have hbent : |(W B ω : ℝ)| = (2 : ℝ) ^ d := by exact_mod_cast hF.1 ω
    simp only [σB, abs_div, hbent, abs_of_pos h2d_pos, div_self (ne_of_gt h2d_pos)]
  have hσB_sq : ∀ ω : Vec (2 * d), σB ω * σB ω = 1 := fun ω => by
    have := hσB_abs ω
    have hsq : |σB ω| ^ 2 = 1 ^ 2 := by rw [this]
    rw [sq_abs] at hsq; linarith
  have hwalsh_H_abs : ∀ ω : Vec (2 * d), ω ≠ 0 →
      |walshR H ω| = if linAdjoint L ω = 0 then 0 else (M : ℝ) + σB ω * walshR indF ω := by
    intro ω hω
    rw [hwalsh_H ω hω]
    by_cases hker : linAdjoint L ω = 0
    · rw [if_pos hker, if_pos hker, hwalsh_indF, hker]
      have hW := normalFlat_W_eq hF ω hker
      have hWR : (W B ω : ℝ) = sgnR (dotProduct ω x₀) * (2 : ℝ) ^ d := by
        have : ((W B ω : ℤ) : ℝ) = ((sgn (dotProduct ω x₀) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
          exact_mod_cast hW
        simpa [sgnR] using this
      rw [hWR]
      have hz : β * (sgnR (dotProduct ω x₀) * (2 : ℝ) ^ d) +
          sgnR (dotProduct ω x₀) * (W (flatInd S) 0 : ℝ) -
          (μ₀ + β) * sgnR (dotProduct ω x₀) * (2 : ℝ) ^ d = 0 := by
        simp only [μ₀, β]; field_simp; ring
      rw [hz, abs_zero]
    · rw [if_neg hker, if_neg hker, mul_zero, sub_zero]
      have hfac : β * (W B ω : ℝ) + walshR indF ω = σB ω * ((M : ℝ) + σB ω * walshR indF ω) := by
        have hW_eq : (W B ω : ℝ) = (2 : ℝ) ^ d * σB ω := by simp only [σB]; field_simp
        rw [mul_add, ← mul_assoc, hσB_sq, one_mul, hW_eq]
        simp only [β]; field_simp
      rw [hfac, abs_mul, hσB_abs, one_mul]
      have hnn : 0 ≤ (M : ℝ) + σB ω * walshR indF ω := by
        have habs : |σB ω * walshR indF ω| ≤ (M : ℝ) := by
          rw [abs_mul, hσB_abs, one_mul, hwalsh_indF, abs_mul, abs_sgnR, one_mul]
          exact_mod_cast hM (linAdjoint L ω) hker
        linarith [(abs_le.mp habs).1]
      exact abs_of_nonneg hnn
  -- Sum `|walshR H ω|` over `ω ≠ 0`: cross-term vanishes identically!
  have hcross_zero :
      ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u ≠ 0),
        σB ω * walshR indF ω = 0 := by
    have htot : ∑ ω : Vec (2 * d), σB ω * walshR indF ω = (2 : ℝ) ^ d * (W (flatInd S) 0 : ℝ) := by
      have h1 : ∑ ω : Vec (2 * d), σB ω * walshR indF ω =
          (1 / (2 : ℝ) ^ d) * ∑ ω : Vec (2 * d), walshR (fun z => sgnR (B z)) ω * walshR indF ω := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
        rw [walshR_sgn]; simp only [σB]; ring
      rw [h1, sum_walshR_mul, hpow_mul]
      have hsp : ∑ z : Vec (2 * d), sgnR (B z) * indF z = (W (flatInd S) 0 : ℝ) := by
        have h0 := hwalsh_indF 0
        rw [walshR_zero, zero_dotProduct, sgnR_zero, one_mul, map_zero] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ F_set
        · rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
          simp only [indF, fMap, if_pos hz, hF.2.2 v, sgnR_zero, one_mul]
        · simp [indF, hz]
      rw [hsp]; field_simp
    have hker_sum : ∑ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = 0),
        σB ω * walshR indF ω = (2 : ℝ) ^ d * (W (flatInd S) 0 : ℝ) := by
      have hpt : ∀ ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = 0),
          σB ω * walshR indF ω = (W (flatInd S) 0 : ℝ) := by
        intro ω hω
        have hker : linAdjoint L ω = 0 := (Finset.mem_filter.mp hω).2
        have hW := normalFlat_W_eq hF ω hker
        have hWR : (W B ω : ℝ) = sgnR (dotProduct ω x₀) * (2 : ℝ) ^ d := by
          have : ((W B ω : ℤ) : ℝ) = ((sgn (dotProduct ω x₀) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
            exact_mod_cast hW
          simpa [sgnR] using this
        rw [hwalsh_indF, hker]
        have hσeq : σB ω = sgnR (dotProduct ω x₀) := by simp only [σB, hWR]; field_simp
        rw [hσeq, ← mul_assoc, sgnR_mul_self, one_mul]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_ker_linAdjoint L hF.2.1, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Vec (2 * d) => linAdjoint L u = 0) (fun ω => σB ω * walshR indF ω)
    linarith
  have hsum_H_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR H ω| =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (M : ℝ) := by
    have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
        |walshR H ω| = if linAdjoint L ω ≠ 0 then (M : ℝ) + σB ω * walshR indF ω else 0 := by
      intro ω hω
      rw [hwalsh_H_abs ω (Finset.mem_erase.mp hω).1]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hpt]
    have hadd0 : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
        (if linAdjoint L ω ≠ 0 then (M : ℝ) + σB ω * walshR indF ω else 0) =
      ∑ ω : Vec (2 * d), (if linAdjoint L ω ≠ 0 then (M : ℝ) + σB ω * walshR indF ω else 0) := by
      have h0 : (if linAdjoint L (0 : Vec (2 * d)) ≠ 0 then (M : ℝ) + σB 0 * walshR indF 0 else 0) = 0 := by
        simp [map_zero]
      have := Finset.add_sum_erase Finset.univ
        (fun ω : Vec (2 * d) => if linAdjoint L ω ≠ 0 then (M : ℝ) + σB ω * walshR indF ω else 0)
        (Finset.mem_univ (0 : Vec (2 * d)))
      linarith
    rw [hadd0, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
      hcross_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_nz : ((Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u ≠ 0)).card : ℝ) =
        (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec (2 * d)))
        (fun u : Vec (2 * d) => linAdjoint L u = 0) (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, card_ker_linAdjoint L hF.2.1, Finset.card_univ, card_vec,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hpart
      linarith
    rw [hcard_nz]
  -- Step 3: Apply Plancherel to `∑ z, H z * w z`!
  have hHw_ub : ∑ z : Vec (2 * d), H z * w z ≤
      β * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K + (1 - 1 / (2 : ℝ) ^ d) * (M : ℝ) * Δ := by
    have hpl : (2 : ℝ) ^ (2 * d) * ∑ z : Vec (2 * d), H z * w z =
        ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), walshR H ω * walshR w ω := by
      rw [← sum_walshR_mul]
      have h0 : walshR H 0 * walshR w 0 = 0 := by rw [walshR_zero w, hwP.2.1, mul_zero]
      have := Finset.add_sum_erase Finset.univ (fun ω => walshR H ω * walshR w ω) (Finset.mem_univ 0)
      linarith
    have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), walshR H ω * walshR w ω ≤
        ((2 : ℝ) ^ d * K + Δ) * ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR H ω| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      calc walshR H ω * walshR w ω ≤ |walshR H ω * walshR w ω| := le_abs_self _
        _ = |walshR H ω| * |walshR w ω| := abs_mul _ _
        _ ≤ |walshR H ω| * ((2 : ℝ) ^ d * K + Δ) :=
            mul_le_mul_of_nonneg_left (hwP.2.2 ω (Finset.mem_erase.mp hω).1) (abs_nonneg _)
        _ = ((2 : ℝ) ^ d * K + Δ) * |walshR H ω| := mul_comm _ _
    rw [hsum_H_abs] at hle
    have hmul : (2 : ℝ) ^ (2 * d) * ∑ z : Vec (2 * d), H z * w z ≤
        ((2 : ℝ) ^ d * K + Δ) * (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (M : ℝ)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt h2_2d_pos)
    have hlhs : ((2 : ℝ) ^ (2 * d) * ∑ z : Vec (2 * d), H z * w z) / (2 : ℝ) ^ (2 * d) =
        ∑ z : Vec (2 * d), H z * w z := by field_simp
    have hrhs : (((2 : ℝ) ^ d * K + Δ) * (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (M : ℝ))) / (2 : ℝ) ^ (2 * d) =
        β * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K + (1 - 1 / (2 : ℝ) ^ d) * (M : ℝ) * Δ := by
      simp only [β, hpow_mul]; field_simp
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hγ_eq : γ = |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ d + (M : ℝ) / (2 : ℝ) ^ d := by
    simp only [γ, μ₀, β, abs_div, abs_of_pos h2d_pos]
  rw [← hγ_eq]
  linarith

/-- **Theorem 2b (All-`Δ` Exact Sharp Parabola for Normal-Flat Modifications)**:
    Combining `normal_flat_parseval_l2` with `normal_flat_AF_linear_bound` proves the
    exact Conjecture 1 parabola `∑ w² ≤ (2^{2d} - 2^d) K² + (1 - 2^{-d}) Δ²` whenever
    `γ := |W (flatInd S) 0|/2^d + M/2^d < 1` and
    `((1 - 1/2^d) * M + (1 - γ)) * K * Δ ≤ (1 - 1/2^d) * Δ² + (1 - γ) * (2^d / 2) * K²`. -/
theorem normal_flat_exact_parabola_l2 {d : ℕ} (hd : 1 ≤ d)
    (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d)) (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hF : IsNormalFlat d B x₀ L)
    (S : Finset (Vec d)) (M : ℕ)
    (hM : ∀ v : Vec d, v ≠ 0 → |W (flatInd S) v| ≤ (M : ℤ))
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (hγ_lt : |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ d + (M : ℝ) / (2 : ℝ) ^ d < 1)
    (hquad : ((1 - 1 / (2 : ℝ) ^ d) * (M : ℝ) +
        (1 - (|(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ d + (M : ℝ) / (2 : ℝ) ^ d))) * K * Δ ≤
      (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 +
        (1 - (|(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ d + (M : ℝ) / (2 : ℝ) ^ d)) *
          ((2 : ℝ) ^ d / 2) * K ^ 2)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K Δ w)
    (hwS : HasSign (fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0) w) :
    ∑ z : Vec (2 * d), (w z) ^ 2 ≤
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 + (1 - 1 / (2 : ℝ) ^ d) * Δ ^ 2 := by
  classical
  set fMap : Vec d → Vec (2 * d) := fun v => x₀ + L v
  have hfMap_inj : Function.Injective fMap := fun v₁ v₂ h => hF.2.1 (add_left_cancel h)
  set F_set : Finset (Vec (2 * d)) := Finset.univ.image fMap
  set R : ℝ := ∑ z ∈ Finset.univ \ F_set, (K - sgnR (B z) * w z)
  set γ : ℝ := |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ d + (M : ℝ) / (2 : ℝ) ^ d
  have hwOut : ∀ z : Vec (2 * d), (∀ v : Vec d, z ≠ x₀ + L v) → 0 ≤ sgnR (B z) * w z := by
    intro z hz
    have hnot : ¬ ∃ v ∈ S, x₀ + L v = z := by rintro ⟨v, _, hv⟩; exact hz v hv.symm
    have h := hwS z
    simpa [hnot] using h
  rcases normal_flat_parseval_l2 hd B x₀ L hF K Δ hK hΔ w hwP hwOut with ⟨hR_nn, _, hparseval⟩
  have hAF := normal_flat_AF_linear_bound hd B x₀ L hF S M hM K Δ hK hΔ w hwP hwS
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  by_cases hR_le : R ≤ ((2 : ℝ) ^ d / 2) * K - Δ
  · -- Branch A (`0 ≤ R ≤ (2^d/2) K - Δ`): Parseval bound immediately beats the exact parabola!
    have hfac : 0 ≤ K - 2 * Δ / (2 : ℝ) ^ d - 2 * R / (2 : ℝ) ^ d := by
      have h1 : 2 * R + 2 * Δ ≤ (2 : ℝ) ^ d * K := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt h2d_pos)
      have hl : (2 * R + 2 * Δ) / (2 : ℝ) ^ d = 2 * R / (2 : ℝ) ^ d + 2 * Δ / (2 : ℝ) ^ d := by ring
      have hr : (2 : ℝ) ^ d * K / (2 : ℝ) ^ d = K := by field_simp
      linarith
    have hprod : 0 ≤ R * (K - 2 * Δ / (2 : ℝ) ^ d - 2 * R / (2 : ℝ) ^ d) :=
      mul_nonneg hR_nn hfac
    linarith
  · -- Branch B (`R > (2^d/2) K - Δ`): `L¹` bound on `F` + `∑_{z ∉ F} w^2 ≤ (2^{2d}-2^d)K^2 - K*R`!
    push Not at hR_le
    -- Re-derive `∑_{z ∉ F} w^2 ≤ (2^{2d}-2^d)K^2 - K*R` and `∑_{v} (w(x₀+Lv))^2 ≤ K * ∑_{v} |w(x₀+Lv)|`!
    have hF_l2 : ∑ v : Vec d, (w (x₀ + L v)) ^ 2 ≤ K * ∑ v : Vec d, |w (x₀ + L v)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← sq_abs (w (x₀ + L v)), sq]
      exact mul_le_mul_of_nonneg_right (hwP.1 _) (abs_nonneg _)
    have hout_l2 : ∑ z ∈ Finset.univ \ F_set, (w z) ^ 2 ≤
        ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 - K * R := by
      have hpt : ∀ z ∈ Finset.univ \ F_set, (w z) ^ 2 ≤ K ^ 2 - K * (K - sgnR (B z) * w z) := by
        intro z hz
        have hnotF : ∀ v : Vec d, z ≠ x₀ + L v := fun v hv =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv.symm⟩)
        have hnn := hwOut z hnotF
        have hle : sgnR (B z) * w z ≤ K := by
          calc sgnR (B z) * w z ≤ |sgnR (B z) * w z| := le_abs_self _
            _ = |w z| := by rw [abs_mul, abs_sgnR, one_mul]
            _ ≤ K := hwP.1 z
        have hsq : (w z) ^ 2 = (sgnR (B z) * w z) ^ 2 := by
          rw [mul_pow, sgnR_sq, one_mul]
        rw [hsq]; nlinarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
      have hcard_out : ((Finset.univ \ F_set).card : ℝ) = (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d := by
        have hFc : F_set.card = 2 ^ d := by
          rw [Finset.card_image_of_injective _ hfMap_inj, Finset.card_univ, card_vec]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_vec, hFc]
        have hle : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hcard_out] at hsum; exact hsum
    have htot_split : ∑ z : Vec (2 * d), (w z) ^ 2 =
        (∑ v : Vec d, (w (x₀ + L v)) ^ 2) + ∑ z ∈ Finset.univ \ F_set, (w z) ^ 2 := by
      have h1 := (Finset.sum_sdiff (Finset.subset_univ F_set) (f := fun z => (w z) ^ 2)).symm
      rw [Finset.sum_image (fun v₁ _ v₂ _ h => hfMap_inj h)] at h1
      linarith
    have hmulAF : K * ∑ v : Vec d, |w (x₀ + L v)| ≤
        K * ((1 - 1 / (2 : ℝ) ^ d) * (M : ℝ) * Δ + γ * R) :=
      mul_le_mul_of_nonneg_left hAF hK
    have hcomb : ∑ z : Vec (2 * d), (w z) ^ 2 ≤
        ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 +
          (1 - 1 / (2 : ℝ) ^ d) * (M : ℝ) * K * Δ - (1 - γ) * K * R := by
      linarith
    have hR_sub : (1 - γ) * K * (((2 : ℝ) ^ d / 2) * K - Δ) ≤ (1 - γ) * K * R :=
      mul_le_mul_of_nonneg_left (le_of_lt hR_le) (mul_nonneg (by linarith) hK)
    linarith

/-- **Corollary 2a (Matching Wide-Parabola Upper Bound for All Even `d = 2k ≥ 6`, ALL `Δ ≥ 0`)**:
    For every `k ≥ 3` (`d = 2*k ≥ 6`), every normal bent `B` on `𝔽₂^{4k}` vanishing on `F`,
    every bent `h` on `𝔽₂^{2k}` (`S = h⁻¹(1)`), **every** `K ≥ 0`, and **every** `Δ ≥ 0`:
      `∑ w² ≤ (2^{4k} - 2^{2k}) K² + (1 - 2^{-2k}) Δ²`.
    Together with `wide_parabola_witness` (Theorem 1b), this proves **exact equality** across
    the entire exponentially wide regime `0 ≤ Δ ≤ (2^{2k} / (2^k + 1)) K`. -/
theorem bent_on_flat_exact_parabola_all_delta {k : ℕ} (hk : 3 ≤ k)
    (B : Vec (2 * (2 * k)) → ZMod 2) (x₀ : Vec (2 * (2 * k)))
    (L : Vec (2 * k) →ₗ[ZMod 2] Vec (2 * (2 * k)))
    (hF : IsNormalFlat (2 * k) B x₀ L)
    (h : Vec (2 * k) → ZMod 2) (hh : IsBent h)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec (2 * (2 * k)) → ℝ) (hwP : InPolytope (2 * k) K Δ w)
    (hwS : HasSign (fun z => B z + if ∃ v ∈ Finset.univ.filter (fun u => h u = 1),
      x₀ + L v = z then 1 else 0) w) :
    ∑ z : Vec (2 * (2 * k)), (w z) ^ 2 ≤
      ((2 : ℝ) ^ (2 * (2 * k)) - (2 : ℝ) ^ (2 * k)) * K ^ 2 +
        (1 - 1 / (2 : ℝ) ^ (2 * k)) * Δ ^ 2 := by
  set S : Finset (Vec (2 * k)) := Finset.univ.filter (fun u => h u = 1)
  have hflat_eq : flatInd S = h := by
    ext v; simp only [flatInd, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (h v) with hv | hv <;> simp [hv]
  have hM : ∀ v : Vec (2 * k), v ≠ 0 → |W (flatInd S) v| ≤ ((2 ^ k : ℕ) : ℤ) := by
    intro v _; rw [hflat_eq, hh v]; push_cast; rfl
  have hW0 : |(W (flatInd S) 0 : ℝ)| = (2 : ℝ) ^ k := by
    rw [hflat_eq]; exact_mod_cast hh 0
  set m : ℝ := (2 : ℝ) ^ k
  have hm_ge8 : (8 : ℝ) ≤ m := by
    have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; exact this
  have h2_2k : (2 : ℝ) ^ (2 * k) = m ^ 2 := by simp only [m]; rw [pow_mul']
  have h2k_pos : (0 : ℝ) < m ^ 2 := by positivity
  have hM_cast : ((2 ^ k : ℕ) : ℝ) = m := by simp [m]
  have hγ_eq : |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ (2 * k) + ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) =
      2 / m := by
    rw [hW0, hM_cast, h2_2k]; field_simp; ring
  have hγ_lt : |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ (2 * k) + ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) < 1 := by
    rw [hγ_eq]
    have hm_pos : 0 < m := by linarith
    rw [div_lt_one hm_pos]; linarith
  have hquad : ((1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 ^ k : ℕ) : ℝ) +
        (1 - (|(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ (2 * k) + ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)))) * K * Δ ≤
      (1 - 1 / (2 : ℝ) ^ (2 * k)) * Δ ^ 2 +
        (1 - (|(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ (2 * k) + ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k))) *
          ((2 : ℝ) ^ (2 * k) / 2) * K ^ 2 := by
    rw [hγ_eq, hM_cast, h2_2k]
    have hm_pos : 0 < m := by linarith
    have hcoeff_pos : 0 < 2 * (m ^ 2 - 1) := by nlinarith
    have hdisc : (m ^ 3 + m ^ 2 - 3 * m) ^ 2 ≤ 2 * (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 3) := by
      have hdiff : 2 * (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 3) - (m ^ 3 + m ^ 2 - 3 * m) ^ 2 =
          m ^ 2 * ((m - 8) * (m ^ 3 + 2 * m ^ 2 + 19 * m + 162) + 1287) := by ring
      have hnn : 0 ≤ m ^ 2 * ((m - 8) * (m ^ 3 + 2 * m ^ 2 + 19 * m + 162) + 1287) := by
        have h1 : 0 ≤ m - 8 := by linarith
        have h2 : 0 ≤ m ^ 3 + 2 * m ^ 2 + 19 * m + 162 := by positivity
        exact mul_nonneg (sq_nonneg m) (by nlinarith)
      linarith
    have hnum : 0 ≤ 2 * (m ^ 2 - 1) * Δ ^ 2 - 2 * (m ^ 3 + m ^ 2 - 3 * m) * K * Δ +
        (m ^ 4 - 2 * m ^ 3) * K ^ 2 := by
      have hsq : 0 ≤ (2 * (m ^ 2 - 1) * Δ - (m ^ 3 + m ^ 2 - 3 * m) * K) ^ 2 := sq_nonneg _
      have hmul : 2 * (m ^ 2 - 1) * (2 * (m ^ 2 - 1) * Δ ^ 2 - 2 * (m ^ 3 + m ^ 2 - 3 * m) * K * Δ +
          (m ^ 4 - 2 * m ^ 3) * K ^ 2) =
          (2 * (m ^ 2 - 1) * Δ - (m ^ 3 + m ^ 2 - 3 * m) * K) ^ 2 +
            (2 * (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 3) - (m ^ 3 + m ^ 2 - 3 * m) ^ 2) * K ^ 2 := by ring
      nlinarith [sq_nonneg K]
    have hdiv := div_nonneg hnum (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)
    have heq : (2 * (m ^ 2 - 1) * Δ ^ 2 - 2 * (m ^ 3 + m ^ 2 - 3 * m) * K * Δ +
        (m ^ 4 - 2 * m ^ 3) * K ^ 2) / (2 * m ^ 2) =
        ((1 - 1 / m ^ 2) * Δ ^ 2 + (1 - 2 / m) * (m ^ 2 / 2) * K ^ 2) -
        (((1 - 1 / m ^ 2) * m + (1 - 2 / m)) * K * Δ) := by field_simp; ring
    linarith
  have hwS' : HasSign (fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0) w := fun z => by
    have hz := hwS z
    by_cases hex : ∃ v ∈ S, x₀ + L v = z
    · simpa only [S, if_pos hex] using hz
    · simpa only [S, if_neg hex] using hz
  exact normal_flat_exact_parabola_l2 (d := 2 * k) (by omega) B x₀ L hF S (2 ^ k) hM K Δ hK hΔ hγ_lt hquad w hwP hwS'

/-- **Corollary 2b (`d = 4` Bent-on-4-Flat Exact Parabola on `0 ≤ Δ ≤ (4/3) K`)**:
    Covers the entire Conjecture 1 range `0 ≤ Δ ≤ (16/15) K` and `K = Δ = 8` for `d = 4`. -/
theorem bent_on_flat_d4_exact_parabola
    (B : Vec 8 → ZMod 2) (x₀ : Vec 8) (L : Vec 4 →ₗ[ZMod 2] Vec 8)
    (hF : IsNormalFlat 4 B x₀ L)
    (h : Vec 4 → ZMod 2) (hh : IsBent (m := 2) h)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hΔ_le : Δ ≤ (4 / 3 : ℝ) * K)
    (w : Vec 8 → ℝ) (hwP : InPolytope 4 K Δ w)
    (hwS : HasSign (fun z => B z + if ∃ v ∈ Finset.univ.filter (fun u => h u = 1),
      x₀ + L v = z then 1 else 0) w) :
    ∑ z : Vec 8, (w z) ^ 2 ≤ 240 * K ^ 2 + (15 / 16 : ℝ) * Δ ^ 2 := by
  set S : Finset (Vec 4) := Finset.univ.filter (fun u => h u = 1)
  have hflat_eq : flatInd S = h := by
    ext v; simp only [flatInd, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (h v) with hv | hv <;> simp [hv]
  have hM : ∀ v : Vec 4, v ≠ 0 → |W (flatInd S) v| ≤ (4 : ℤ) := by
    intro v _; rw [hflat_eq, hh v]; norm_num
  have hW0 : |(W (flatInd S) 0 : ℝ)| = 4 := by
    rw [hflat_eq]; exact_mod_cast hh 0
  have hγ_lt : |(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ 4 + (4 : ℝ) / (2 : ℝ) ^ 4 < 1 := by
    rw [hW0]; norm_num
  have hquad : ((1 - 1 / (2 : ℝ) ^ 4) * (4 : ℝ) +
        (1 - (|(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ 4 + (4 : ℝ) / (2 : ℝ) ^ 4))) * K * Δ ≤
      (1 - 1 / (2 : ℝ) ^ 4) * Δ ^ 2 +
        (1 - (|(W (flatInd S) 0 : ℝ)| / (2 : ℝ) ^ 4 + (4 : ℝ) / (2 : ℝ) ^ 4)) *
          ((2 : ℝ) ^ 4 / 2) * K ^ 2 := by
    rw [hW0]; norm_num
    -- `15/16 * Δ^2 - 17/4 * K*Δ + 4 * K^2 = (1/16) * (3*Δ - 4*K) * (5*Δ - 16*K) ≥ 0` for `Δ ≤ (4/3)*K`!
    nlinarith
  have hwS' : HasSign (fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0) w := fun z => by
    have hz := hwS z
    by_cases hex : ∃ v ∈ S, x₀ + L v = z
    · simpa only [S, if_pos hex] using hz
    · simpa only [S, if_neg hex] using hz
  have hres := normal_flat_exact_parabola_l2 (d := 4) (by omega) B x₀ L hF S 4 hM K Δ hK hΔ hγ_lt hquad w hwP hwS'
  norm_num at hres ⊢; linarith

/-! ### Theorem 1: Complete All-`Δ` Sharp Parabola for ALL Balanced 6-Variable Sign Patterns -/

set_option maxHeartbeats 800000 in
/-- Exact `L²` parabola for normalized balanced 6-variable sign patterns with `‖W‖_∞ ≤ 12`
    (covering BOTH rank-4 and rank-2 mod-16 quadratics, for ALL `K ≥ 0` and ALL `Δ ≥ 0`!). -/
private theorem balanced_6var_normalized_exact_parabola
    (g : Vec 5 → ZMod 2 → ZMod 2)
    (Q : Vec 5 → ZMod 2) (hQ : IsQuadratic Q) (hQ0 : Q 0 = 0)
    (_hbal : (∑ x : Vec 5, (sgn (g x 0) + sgn (g x 1))) = 0)
    (hprops : ∀ (a : Vec 5) (c : ZMod 2),
      let Wg := ∑ x : Vec 5, (sgn (g x 0) + sgn c * sgn (g x 1)) * sgn (dotProduct a x)
      |Wg| ≤ 12 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q a).val : ℤ)))
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w)
    (hwS : HasSign (fun z => g ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2) w) :
    ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2 := by
  classical
  set f : Vec 6 → ZMod 2 := fun z => g ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2
  set A : Vec 5 → ℤ := fun a => ∑ x : Vec 5, (sgn (g x 0) + sgn (g x 1)) * sgn (dotProduct a x)
  set B : Vec 5 → ℤ := fun a => ∑ x : Vec 5, (sgn (g x 0) - sgn (g x 1)) * sgn (dotProduct a x)
  have hA_eq : ∀ a : Vec 5, A a = W f (snocEquiv 5 (a, 0)) := by
    intro a; simp only [W, walsh, A]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    simp only [f, LinearEquiv.symm_apply_apply, dotProduct_snoc, mul_zero, add_zero, mul_one]
    ring
  have hB_eq : ∀ a : Vec 5, B a = W f (snocEquiv 5 (a, 1)) := by
    intro a; simp only [W, walsh, B]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    simp only [f, LinearEquiv.symm_apply_apply, dotProduct_snoc, mul_zero, mul_one, add_zero,
      sgn_one, sgn_add]; ring
  have hA_spec : ∀ a : Vec 5, |A a| ≤ 12 ∧ (16 : ℤ) ∣ (A a - 8 * ((Q a).val : ℤ)) := fun a => by
    have h := hprops a 0
    simp only [sgn_zero, one_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h
    exact h
  have hB_spec : ∀ a : Vec 5, |B a| ≤ 12 ∧ (16 : ℤ) ∣ (B a - 4 - 8 * ((Q a).val : ℤ)) := fun a => by
    have h := hprops a 1
    have heq : (∑ x : Vec 5, (sgn (g x 0) + sgn (1 : ZMod 2) * sgn (g x 1)) * sgn (dotProduct a x)) = B a :=
      Finset.sum_congr rfl fun x _ => by rw [sgn_one]; ring
    rw [heq] at h; simpa [ZMod.val_one] using h
  -- Exact mod-16 spectrum of `A` and `B` and Parseval `2 * m₁₂ + wt Q = 56`:
  have hA_sq : ∀ a : Vec 5, (A a) ^ 2 = if Q a = 0 then 0 else 64 := by
    intro a
    rcases hA_spec a with ⟨hbd, ⟨t, ht⟩⟩
    rcases zmod2_cases (Q a) with hq | hq
    · rw [hq, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at ht; rw [if_pos hq]
      have ht0 : t = 0 := by rw [ht] at hbd; have := abs_le.mp hbd; omega
      rw [ht, ht0]; norm_num
    · rw [hq, ZMod.val_one, Nat.cast_one, mul_one] at ht; rw [if_neg (by rw [hq]; decide)]
      have h1 : A a = 16 * t + 8 := by linarith
      have ht_cases : t = 0 ∨ t = -1 := by
        rw [h1] at hbd; have := abs_le.mp hbd; omega
      rcases ht_cases with rfl | rfl <;> rw [h1] <;> norm_num
  set S12 : Finset (Vec 5) := Finset.univ.filter (fun a : Vec 5 => |B a| = 12)
  set m12 : ℤ := (S12.card : ℤ)
  have hB_exact : ∀ a : Vec 5, B a = sgn (Q a) * (4 - 16 * (if a ∈ S12 then (1 : ℤ) else 0)) := by
    intro a
    rcases hB_spec a with ⟨hbd, ⟨t, ht⟩⟩
    rcases zmod2_cases (Q a) with hq | hq
    · rw [hq, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at ht; rw [hq, sgn_zero, one_mul]
      have h1 : B a = 16 * t + 4 := by linarith
      have ht_cases : t = 0 ∨ t = -1 := by rw [h1] at hbd; have := abs_le.mp hbd; omega
      rcases ht_cases with rfl | rfl
      · have hBa : B a = 4 := by linarith
        have hnot : a ∉ S12 := by simp [S12, hBa]
        rw [if_neg hnot, hBa]; norm_num
      · have hBa : B a = -12 := by linarith
        have hmem : a ∈ S12 := by simp [S12, hBa]
        rw [if_pos hmem, hBa]; norm_num
    · rw [hq, ZMod.val_one, Nat.cast_one, mul_one] at ht; rw [hq, sgn_one]
      have h1 : B a = 16 * t + 12 := by linarith
      have ht_cases : t = 0 ∨ t = -1 := by rw [h1] at hbd; have := abs_le.mp hbd; omega
      rcases ht_cases with rfl | rfl
      · have hBa : B a = 12 := by linarith
        have hmem : a ∈ S12 := by simp [S12, hBa]
        rw [if_pos hmem, hBa]; norm_num
      · have hBa : B a = -4 := by linarith
        have hnot : a ∉ S12 := by simp [S12, hBa]
        rw [if_neg hnot, hBa]; norm_num
  have hParseval_f : (∑ a : Vec 5, (A a) ^ 2) + (∑ a : Vec 5, (B a) ^ 2) = 4096 := by
    have hP := parseval (fun z : Vec 6 => sgn (f z))
    have hsq : ∑ z : Vec 6, (sgn (f z)) ^ 2 = 64 := by
      simp_rw [sq, sgn_mul_self, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]; norm_num
    rw [hsq] at hP
    have hsplit : ∑ ω : Vec 6, (W f ω) ^ 2 = (∑ a : Vec 5, (A a) ^ 2) + (∑ a : Vec 5, (B a) ^ 2) := by
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      simp_rw [sum_zmod2, Finset.sum_add_distrib, hA_eq, hB_eq]
    change ∑ ω : Vec 6, (W f ω) ^ 2 = 2 ^ 6 * 64 at hP
    rw [hsplit] at hP; linarith
  have hsum_A2 : ∑ a : Vec 5, (A a) ^ 2 = 64 * (wt Q : ℤ) := by
    simp_rw [hA_sq, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hwt : (Finset.univ.filter (fun a : Vec 5 => ¬ Q a = 0)).card = wt Q := by
      simp only [wt]; congr 1; ext a; rcases zmod2_cases (Q a) with h | h <;> simp [h]
    rw [hwt]; ring
  have hsum_B2 : ∑ a : Vec 5, (B a) ^ 2 = 512 + 128 * m12 := by
    have hpt : ∀ a : Vec 5, (B a) ^ 2 = 16 + (if a ∈ S12 then (128 : ℤ) else 0) := fun a => by
      rw [hB_exact a, mul_pow, sq, sgn_mul_self, one_mul]
      by_cases ha : a ∈ S12 <;> simp [ha]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp only [m12]; ring
  have hm12_wtQ : 2 * m12 + (wt Q : ℤ) = 56 := by linarith
  -- Use `quadratic_normal_form 5 Q hQ hQ0` directly so we get BOTH rank classification AND the exact 3-flat `E₈` for `r = 1`!
  rcases quadratic_normal_form 5 Q hQ hQ0 with ⟨r, hr_le, e0, α, β, γ, hQ_eq⟩
  -- Define the dual adjoint `adj : Vec 5 ≃ (Vec r × Vec r × Vec (5 - 2*r))` and evaluate `W Q x`!
  let adj : Vec 5 →ₗ[ZMod 2] (Vec r × Vec r × Vec (5 - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e0 (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e0 (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e0 (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec 5) (x y : Vec r) (z : Vec (5 - 2 * r)),
      dotProduct ω (e0 (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have h1 : dotProduct ω (e0 (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (5 - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (5 - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e0 (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (5 - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (5 - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e0 (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (5 - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro ω hω; ext i
      have hdot : dotProduct ω (Pi.single i 1) = 0 := by
        rcases e0.surjective (Pi.single i 1) with ⟨⟨x, y, z⟩, hxyz⟩
        rw [← hxyz, hadj_dot, hω]; simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]
      rw [← pow_add, ← pow_add]; congr 1; omega
  let eAdj : Vec 5 ≃ₗ[ZMod 2] (Vec r × Vec r × Vec (5 - 2 * r)) := LinearEquiv.ofBijective adj hadj_bij
  have hWQ_eval : ∀ ω : Vec 5,
      W Q ω = (2 : ℤ) ^ r * sgn (dotProduct (α + (adj ω).1) (β + (adj ω).2.1)) *
        (if γ + (adj ω).2.2 = 0 then (2 : ℤ) ^ (5 - 2 * r) else 0) := by
    intro ω
    simp only [W, walsh]
    rw [← Equiv.sum_comp e0.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (x y : Vec r) (z : Vec (5 - 2 * r)),
        sgn (Q (e0 (x, y, z))) * sgn (dotProduct ω (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
          sgn (dotProduct (γ + (adj ω).2.2) z) := by
      intro x y z
      rw [hQ_eq, hadj_dot, ← sgn_add, ← sgn_add]
      congr 1; simp only [add_dotProduct]; ring
    simp_rw [hterm]
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (5 - 2 * r),
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
            sgn (dotProduct (γ + (adj ω).2.2) z)) =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (5 - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  -- Exact inner product identity `∑ x, W Q x * (sgn (g x 0) - sgn (g x 1)) = 128 - 16 * m12`:
  have hQ_B_inner : ∑ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1)) = 128 - 16 * m12 := by
    have hlhs : ∑ a : Vec 5, sgn (Q a) * B a = ∑ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1)) := by
      have h1 : ∑ a : Vec 5, sgn (Q a) * B a =
          ∑ a : Vec 5, sgn (Q a) * walsh (fun x => sgn (g x 0) - sgn (g x 1)) a := rfl
      rw [h1, walsh_inner]; rfl
    have hrhs : ∑ a : Vec 5, sgn (Q a) * B a = 128 - 16 * m12 := by
      have hpt : ∀ a : Vec 5, sgn (Q a) * B a = 4 - (if a ∈ S12 then (16 : ℤ) else 0) := fun a => by
        rw [hB_exact a, ← mul_assoc, sgn_mul_self, one_mul]
        by_cases ha : a ∈ S12 <;> simp [ha]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      simp only [m12]; ring
    linarith
  -- Compute exact `R_func(x, y) := ∑_{a ∈ S12} (-sgn(Q a)) * sgn(a·x + y)`:
  set R_func : Vec 6 → ℝ := fun z =>
    let xy := (snocEquiv 5).symm z
    ∑ a ∈ S12, (-(sgn (Q a) : ℝ)) * sgnR (dotProduct a xy.1 + xy.2)
  have hR_eval : ∀ (x : Vec 5) (y : ZMod 2),
      R_func (snocEquiv 5 (x, y)) =
        sgnR y * (2 * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) - (W Q x : ℝ) / 4) := by
    intro x y
    have hB_inv : 32 * (sgn (g x 0) - sgn (g x 1)) = 4 * W Q x + 16 * ∑ a ∈ S12, (-sgn (Q a)) * sgn (dotProduct a x) := by
      have hww := walsh_walsh (fun t : Vec 5 => sgn (g t 0) - sgn (g t 1)) x
      change ∑ a : Vec 5, B a * sgn (dotProduct x a) = 2 ^ 5 * (sgn (g x 0) - sgn (g x 1)) at hww
      have hrew : ∑ a : Vec 5, B a * sgn (dotProduct x a) =
          4 * W Q x + 16 * ∑ a ∈ S12, (-sgn (Q a)) * sgn (dotProduct a x) := by
        have hpt : ∀ a : Vec 5, B a * sgn (dotProduct x a) =
            4 * (sgn (Q a) * sgn (dotProduct x a)) +
              (if a ∈ S12 then 16 * ((-sgn (Q a)) * sgn (dotProduct a x)) else 0) := fun a => by
          rw [hB_exact a, dotProduct_comm_vec x a]
          by_cases ha : a ∈ S12 <;> simp [ha] <;> ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        congr 1
        rw [← Finset.mul_sum]
      linarith
    have hR_int : R_func (snocEquiv 5 (x, y)) =
        sgnR y * ((∑ a ∈ S12, (-sgn (Q a)) * sgn (dotProduct a x) : ℤ) : ℝ) := by
      simp only [R_func, LinearEquiv.symm_apply_apply]
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sgnR_add, Int.cast_mul, Int.cast_neg]; simp only [sgnR]; ring
    rw [hR_int]
    have hB_invR : (32 : ℝ) * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) =
        4 * (W Q x : ℝ) + 16 * ((∑ a ∈ S12, (-sgn (Q a)) * sgn (dotProduct a x) : ℤ) : ℝ) := by
      exact_mod_cast hB_inv
    have hdiv : ((∑ a ∈ S12, (-sgn (Q a)) * sgn (dotProduct a x) : ℤ) : ℝ) =
        2 * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) - (W Q x : ℝ) / 4 := by linarith
    rw [hdiv]
  have hwalsh_R : ∀ ω : Vec 6,
      walshR R_func ω =
        if ω (Fin.last 5) = 1 ∧ (fun i : Fin 5 => ω i.castSucc) ∈ S12
        then 64 * (-(sgn (Q (fun i : Fin 5 => ω i.castSucc)) : ℝ)) else 0 := by
    intro ω
    set aω : Vec 5 := ((snocEquiv 5).symm ω).1
    set cω : ZMod 2 := ((snocEquiv 5).symm ω).2
    have hω_eq : ω = snocEquiv 5 (aω, cω) := ((snocEquiv 5).apply_symm_apply ω).symm
    have hlast : ω (Fin.last 5) = cω := by rw [hω_eq]; simp [snocEquiv, Fin.last]
    have hinit : (fun i : Fin 5 => ω i.castSucc) = aω := by
      ext i; rw [hω_eq]; simp [snocEquiv]
    rw [hlast, hinit]
    simp only [walshR, R_func]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply, Fintype.sum_prod_type]
    have hrew : ∀ (x : Vec 5) (y : ZMod 2),
        (∑ a ∈ S12, (-(sgn (Q a) : ℝ)) * sgnR (dotProduct a x + y)) * sgnR (dotProduct ω (snocEquiv 5 (x, y))) =
        ∑ a ∈ S12, (-(sgn (Q a) : ℝ)) * sgnR (dotProduct (a + aω) x) * sgnR ((1 + cω) * y) := by
      intro x y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hω_eq, dotProduct_snoc, add_dotProduct, add_mul, one_mul, sgnR_add, sgnR_add, sgnR_add, sgnR_add]
      ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hswap : ∑ x : Vec 5, ∑ a ∈ S12, (-(sgn (Q a) : ℝ)) * sgnR (dotProduct (a + aω) x) *
          (∑ y : ZMod 2, sgnR ((1 + cω) * y)) =
        ∑ a ∈ S12, (-(sgn (Q a) : ℝ)) * (∑ x : Vec 5, sgnR (dotProduct (a + aω) x)) *
          (∑ y : ZMod 2, sgnR ((1 + cω) * y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hinner_y : ∑ x : Vec 5, ∑ y : ZMod 2, ∑ a ∈ S12,
        (-(sgn (Q a) : ℝ)) * sgnR (dotProduct (a + aω) x) * sgnR ((1 + cω) * y) =
      ∑ x : Vec 5, ∑ a ∈ S12, (-(sgn (Q a) : ℝ)) * sgnR (dotProduct (a + aω) x) *
        (∑ y : ZMod 2, sgnR ((1 + cω) * y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [hinner_y, hswap]
    have hy_sum : ∑ y : ZMod 2, sgnR ((1 + cω) * y) = if cω = 1 then 2 else 0 := by
      rcases zmod2_cases cω with hc | hc
      · rw [hc, sum_zmod2]; simp [sgnR_zero, sgnR_one]
      · rw [hc, sum_zmod2, show (1 : ZMod 2) + 1 = 0 by decide]; simp [sgnR_zero]; norm_num
    simp_rw [hy_sum, sum_sgnR_dotProduct_right]
    by_cases hc : cω = 1
    · rw [if_pos hc]
      have hterm : ∀ a ∈ S12,
          (-(sgn (Q a) : ℝ)) * (if a + aω = 0 then (2 : ℝ) ^ 5 else 0) * 2 =
            if a = aω then 64 * (-(sgn (Q aω) : ℝ)) else 0 := by
        intro a _
        have hiff : (a + aω = 0) ↔ (a = aω) := by
          constructor
          · intro h; have := congrArg (· + aω) h; simpa [add_assoc, vec_add_self] using this
          · intro h; rw [h, vec_add_self]
        by_cases ha : a = aω
        · rw [if_pos (hiff.mpr ha), if_pos ha, ha]; ring
        · rw [if_neg (mt hiff.mp ha), if_neg ha]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : aω ∈ S12
      · rw [if_pos hmem, if_pos ⟨hc, hmem⟩]
      · rw [if_neg hmem, if_neg (by tauto)]
    · rw [if_neg hc, if_neg (by tauto)]
      exact Finset.sum_eq_zero fun _ _ => by ring
  -- Classify `r ∈ {0, 1, 2}`!
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · -- `r = 0`: impossible (`128 - 16*m12 ≤ -192` vs `|∑ W Q x * (sgn(g x 0) - sgn(g x 1))| ≤ 64`)!
    subst hr0
    have hWQ0_abs : |W Q 0| = 0 ∨ |W Q 0| = 32 := by
      have h0 := hWQ_eval 0
      simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero, pow_zero, one_mul] at h0
      by_cases hγ : γ = 0
      · right; rw [h0, if_pos hγ, abs_mul, abs_sgn, one_mul]; decide
      · left; rw [h0, if_neg hγ, mul_zero, abs_zero]
    have hwtQ_cases : (wt Q : ℤ) = 0 ∨ (wt Q : ℤ) = 16 := by
      have hw0 := W_zero_eq Q; norm_num at hw0
      rcases hWQ0_abs with h0 | h32
      · right; have : W Q 0 = 0 := abs_eq_zero.mp h0; omega
      · left
        have hpos : W Q 0 = 32 ∨ W Q 0 = -32 := (abs_eq (by decide)).mp h32
        rcases hpos with h | h
        · omega
        · -- `wt Q = 32` contradicts `Q 0 = 0`!
          have hle : (wt Q : ℤ) ≤ 31 := by
            have hlt : wt Q < 32 := by
              have hcard : (Finset.univ.filter (fun x : Vec 5 => Q x = 1)).card < (Finset.univ : Finset (Vec 5)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
                  have hmem : (0 : Vec 5) ∈ Finset.univ.filter (fun x : Vec 5 => Q x = 1) := by
                    rw [heq]; exact Finset.mem_univ 0
                  simp [hQ0] at hmem⟩)
              simpa [wt, card_vec] using hcard
            omega
          omega
    have hm12_ge20 : 20 ≤ m12 := by omega
    -- Meanwhile `∑ |W Q x| = 32` (only one `x` has `γ + adj x = 0`, where `|W Q x| = 32`)!
    have hsum_bd : |∑ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1))| ≤ 64 := by
      have h1 : |∑ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1))| ≤ 2 * ∑ x : Vec 5, |W Q x| := by
        rw [Finset.mul_sum]
        calc |∑ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1))|
            ≤ ∑ x : Vec 5, |W Q x * (sgn (g x 0) - sgn (g x 1))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Vec 5, 2 * |W Q x| := Finset.sum_le_sum fun x _ => by
              rw [abs_mul]
              have h2 : |sgn (g x 0) - sgn (g x 1)| ≤ 2 := by
                rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;>
                  simp [h0, h1, sgn]
              nlinarith [abs_nonneg (W Q x)]
      have hL1 : ∑ x : Vec 5, |W Q x| = 32 := by
        have hrew : ∀ x : Vec 5, |W Q x| = if γ + (adj x).2.2 = 0 then (32 : ℤ) else 0 := fun x => by
          rw [hWQ_eval x]; split_ifs
          · rw [abs_mul, abs_mul, abs_sgn]; norm_num
          · simp
        simp_rw [hrew]
        rw [← Equiv.sum_comp eAdj.symm.toEquiv]
        have hsimp : ∀ p : Vec 0 × Vec 0 × Vec 5,
            (if γ + (adj (eAdj.symm p)).2.2 = 0 then (32 : ℤ) else 0) =
              if p.2.2 = γ then 32 else 0 := fun p => by
          have happ : adj (eAdj.symm p) = p := eAdj.apply_symm_apply p
          rw [happ]
          have hiff : (γ + p.2.2 = 0) ↔ (p.2.2 = γ) := by
            constructor
            · intro h; have := congrArg (γ + ·) h; simpa [← add_assoc, vec_add_self] using this
            · intro h; rw [h, vec_add_self]
          by_cases hp : p.2.2 = γ
          · rw [if_pos (hiff.mpr hp), if_pos hp]
          · rw [if_neg (mt hiff.mp hp), if_neg hp]
        simp_rw [LinearEquiv.coe_toEquiv, hsimp, Fintype.sum_prod_type, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]
        norm_num
      linarith
    rw [hQ_B_inner] at hsum_bd
    have := abs_le.mp hsum_bd; omega
  · -- **CASE `r = 1` (Rank-2 Mod-16 Quadratic)**: Exact Normal-Flat Rigidity + Parseval `L²` Miracle!
    subst hr1
    -- First show `m12 = 16`, `wt Q = 24`, `W Q 0 = -16`, `γ = 0`, and on all 4 points of `supp(W Q)`:
    --   `W Q x * (sgn (g x 0) - sgn (g x 1)) = -32`!
    have hWQ_vals : ∀ x : Vec 5, |W Q x| = if γ + (adj x).2.2 = 0 then 16 else 0 := fun x => by
      rw [hWQ_eval x]; split_ifs
      · rw [abs_mul, abs_mul, abs_sgn]; norm_num
      · simp
    have hL1_Q : ∑ x : Vec 5, |W Q x| = 64 := by
      simp_rw [hWQ_vals]
      rw [← Equiv.sum_comp eAdj.symm.toEquiv]
      have hsimp : ∀ p : Vec 1 × Vec 1 × Vec 3,
          (if γ + (adj (eAdj.symm p)).2.2 = 0 then (16 : ℤ) else 0) =
            if p.2.2 = γ then 16 else 0 := fun p => by
        have happ : adj (eAdj.symm p) = p := eAdj.apply_symm_apply p
        rw [happ]
        have hiff : (γ + p.2.2 = 0) ↔ (p.2.2 = γ) := by
          constructor
          · intro h; have := congrArg (γ + ·) h; simpa [← add_assoc, vec_add_self] using this
          · intro h; rw [h, vec_add_self]
        by_cases hp : p.2.2 = γ
        · rw [if_pos (hiff.mpr hp), if_pos hp]
        · rw [if_neg (mt hiff.mp hp), if_neg hp]
      simp_rw [LinearEquiv.coe_toEquiv, hsimp, Fintype.sum_prod_type, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]
      norm_num
    have hwtQ_le24 : (wt Q : ℤ) ≤ 24 := by
      have hw0 := W_zero_eq Q; norm_num at hw0
      have hbd : |W Q 0| ≤ 16 := by rw [hWQ_vals 0]; split_ifs <;> norm_num
      have := (abs_le.mp hbd).1; omega
    have hm12_ge16 : 16 ≤ m12 := by omega
    have hinner_lb : -128 ≤ ∑ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1)) := by
      have hpt : ∀ x : Vec 5, -2 * |W Q x| ≤ W Q x * (sgn (g x 0) - sgn (g x 1)) := fun x => by
        have h1 : |W Q x * (sgn (g x 0) - sgn (g x 1))| ≤ 2 * |W Q x| := by
          rw [abs_mul]
          have h2 : |sgn (g x 0) - sgn (g x 1)| ≤ 2 := by
            rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;>
              simp [h0, h1, sgn]
          nlinarith [abs_nonneg (W Q x)]
        linarith [(abs_le.mp h1).1]
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
      rw [← Finset.mul_sum, hL1_Q] at hsum; linarith
    have hm12_eq16 : m12 = 16 := by omega
    have hwtQ_eq24 : (wt Q : ℤ) = 24 := by omega
    have hWQ0_eq : W Q 0 = -16 := by have := W_zero_eq Q; norm_num at this; omega
    have hγ0 : γ = 0 := by
      by_contra hne
      have h0 := hWQ_eval 0
      simp only [map_zero, Prod.snd_zero, add_zero, if_neg hne, mul_zero] at h0
      omega
    -- Exact extremality on EVERY `x` in `supp(W Q)`: `W Q x * (sgn (g x 0) - sgn (g x 1)) = -2 * |W Q x|`!
    have hExt_all : ∀ x : Vec 5, W Q x * (sgn (g x 0) - sgn (g x 1)) = -2 * |W Q x| := by
      have hdiff0 : ∑ x : Vec 5, (W Q x * (sgn (g x 0) - sgn (g x 1)) + 2 * |W Q x|) = 0 := by
        rw [Finset.sum_add_distrib, hQ_B_inner, ← Finset.mul_sum, hL1_Q, hm12_eq16]; norm_num
      have hnn : ∀ x ∈ (Finset.univ : Finset (Vec 5)),
          0 ≤ W Q x * (sgn (g x 0) - sgn (g x 1)) + 2 * |W Q x| := fun x _ => by
        have h1 : |W Q x * (sgn (g x 0) - sgn (g x 1))| ≤ 2 * |W Q x| := by
          rw [abs_mul]
          have h2 : |sgn (g x 0) - sgn (g x 1)| ≤ 2 := by
            rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;>
              simp [h0, h1, sgn]
          nlinarith [abs_nonneg (W Q x)]
        linarith [(abs_le.mp h1).1]
      intro x
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 x (Finset.mem_univ x)
      linarith
    -- Construct the explicit injective linear map `L : Vec 3 →ₗ Vec 6` whose image is `E₈ = supp(W Q) × 𝔽₂`!
    let L : Vec 3 →ₗ[ZMod 2] Vec 6 :=
      { toFun := fun v => snocEquiv 5 (eAdj.symm (fun _ => v 0, fun _ => v 1, 0), v 2)
        map_add' := fun v₁ v₂ => by
          have hpair : ((fun _ : Fin 1 => (v₁ + v₂) 0), (fun _ : Fin 1 => (v₁ + v₂) 1), (0 : Vec 3)) =
              ((fun _ : Fin 1 => v₁ 0), (fun _ : Fin 1 => v₁ 1), (0 : Vec 3)) +
              ((fun _ : Fin 1 => v₂ 0), (fun _ : Fin 1 => v₂ 1), (0 : Vec 3)) := by
            ext i <;> simp
          rw [hpair, map_add]
          have hmk : (eAdj.symm ((fun _ => v₁ 0), (fun _ => v₁ 1), 0) +
                eAdj.symm ((fun _ => v₂ 0), (fun _ => v₂ 1), 0), (v₁ + v₂) 2) =
              (eAdj.symm ((fun _ => v₁ 0), (fun _ => v₁ 1), 0), v₁ 2) +
              (eAdj.symm ((fun _ => v₂ 0), (fun _ => v₂ 1), 0), v₂ 2) := by
            ext <;> simp
          rw [hmk, map_add]
        map_smul' := fun c v => by
          have hpair : ((fun _ : Fin 1 => (c • v) 0), (fun _ : Fin 1 => (c • v) 1), (0 : Vec 3)) =
              c • ((fun _ : Fin 1 => v 0), (fun _ : Fin 1 => v 1), (0 : Vec 3)) := by
            ext i <;> simp
          rw [hpair, map_smul]
          have hmk : (c • eAdj.symm ((fun _ => v 0), (fun _ => v 1), 0), (c • v) 2) =
              c • (eAdj.symm ((fun _ => v 0), (fun _ => v 1), 0), v 2) := by
            ext <;> simp
          rw [hmk, map_smul]; rfl }
    have hL_inj : Function.Injective L := by
      intro v₁ v₂ h
      have h1 := (snocEquiv 5).injective h
      have h2 := Prod.ext_iff.mp h1
      have h3 := eAdj.symm.injective h2.1
      have h4 := Prod.ext_iff.mp h3
      have h5 := Prod.ext_iff.mp h4.2
      ext i
      fin_cases i
      · exact congrFun h4.1 0
      · exact congrFun h5.1 0
      · exact h2.2
    set E8 : Finset (Vec 6) := Finset.univ.image (fun v : Vec 3 => (0 : Vec 6) + L v)
    have hmem_E8 : ∀ (x : Vec 5) (y : ZMod 2),
        snocEquiv 5 (x, y) ∈ E8 ↔ (adj x).2.2 = 0 := by
      intro x y
      constructor
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
        simp only [zero_add, L, LinearMap.coe_mk, AddHom.coe_mk] at hv
        have hpair := Prod.ext_iff.mp ((snocEquiv 5).injective hv)
        dsimp only at hpair
        rw [← hpair.1]
        have happ : adj (eAdj.symm (fun _ => v 0, fun _ => v 1, 0)) =
            (fun _ => v 0, fun _ => v 1, 0) := eAdj.apply_symm_apply _
        rw [happ]
      · intro h0
        refine Finset.mem_image.mpr ⟨fun i => if i = 0 then (adj x).1 0 else if i = 1 then (adj x).2.1 0 else y,
          Finset.mem_univ _, ?_⟩
        simp only [zero_add, L, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; apply Prod.ext
        · apply eAdj.injective
          change eAdj (eAdj.symm _) = adj x
          rw [eAdj.apply_symm_apply]
          ext i
          · have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp
          · have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp
          · rw [h0]
        · simp
    -- On `x` with `(adj x).2.2 = 0`: `sgn (g x 0) + sgn (g x 1) = 0` AND `8 * (sgn (g x 0) - sgn (g x 1)) = -W Q x`!
    have hx_rel : ∀ x : Vec 5, (adj x).2.2 = 0 →
        sgn (g x 0) + sgn (g x 1) = 0 ∧ 8 * (sgn (g x 0) - sgn (g x 1)) = -(W Q x) := by
      intro x hx
      have h1 := hExt_all x
      have habs : |W Q x| = 16 := by rw [hWQ_vals x, hγ0, zero_add, if_pos hx]
      have hpos : W Q x = 16 ∨ W Q x = -16 := (abs_eq (by decide)).mp habs
      rcases hpos with h16 | hm16
      · rcases zmod2_cases (g x 0) with hg0 | hg0 <;>
        rcases zmod2_cases (g x 1) with hg1 | hg1 <;>
        simp [h16, hg0, hg1, sgn] at h1 ⊢
      · rcases zmod2_cases (g x 0) with hg0 | hg0 <;>
        rcases zmod2_cases (g x 1) with hg1 | hg1 <;>
        simp [hm16, hg0, hg1, sgn] at h1 ⊢
    -- Define `B0 z := if z ∈ E8 then 0 else f z` and prove `IsNormalFlat 3 B0 0 L`!
    set B0 : Vec 6 → ZMod 2 := fun z => if z ∈ E8 then 0 else f z
    have hB0_normal : IsNormalFlat 3 B0 0 L := by
      refine ⟨?_, hL_inj, fun v => by
        have hmem : (0 : Vec 6) + L v ∈ E8 := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        simp only [B0, if_pos hmem]⟩
      -- Prove `IsBent B0`: evaluate `W B0 (snocEquiv 5 (a, c))` for all `a, c`!
      intro ω
      set a : Vec 5 := ((snocEquiv 5).symm ω).1
      set c : ZMod 2 := ((snocEquiv 5).symm ω).2
      have hω_eq : ω = snocEquiv 5 (a, c) := ((snocEquiv 5).apply_symm_apply ω).symm
      rw [hω_eq]
      -- Compute `W B0 (a, c) = W f (a, c) + ∑_{z ∈ E8} (1 - sgn (f z)) * sgn ((a,c)·z)`!
      have hdiff_W : W B0 (snocEquiv 5 (a, c)) = W f (snocEquiv 5 (a, c)) +
          ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
            ((1 - sgn (g x 0)) + sgn c * (1 - sgn (g x 1))) * sgn (dotProduct a x) := by
        simp only [W, walsh]
        rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, ← Equiv.sum_comp (snocEquiv 5).toEquiv]
        simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
        have hsub : (∑ x : Vec 5, ∑ y : ZMod 2,
              sgn (B0 (snocEquiv 5 (x, y))) * sgn (dotProduct (snocEquiv 5 (a, c)) (snocEquiv 5 (x, y)))) -
            (∑ x : Vec 5, ∑ y : ZMod 2,
              sgn (f (snocEquiv 5 (x, y))) * sgn (dotProduct (snocEquiv 5 (a, c)) (snocEquiv 5 (x, y)))) =
            ∑ x : Vec 5, if (adj x).2.2 = 0 then
              ((1 - sgn (g x 0)) + sgn c * (1 - sgn (g x 1))) * sgn (dotProduct a x) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib]
          by_cases hx : (adj x).2.2 = 0
          · rw [if_pos hx, sum_zmod2]
            have h0 : snocEquiv 5 (x, 0) ∈ E8 := (hmem_E8 x 0).mpr hx
            have h1 : snocEquiv 5 (x, 1) ∈ E8 := (hmem_E8 x 1).mpr hx
            simp only [B0, if_pos h0, if_pos h1, sgn_zero, f, LinearEquiv.symm_apply_apply,
              dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add]
            ring
          · rw [if_neg hx]
            refine Finset.sum_eq_zero fun y _ => ?_
            have hnot : snocEquiv 5 (x, y) ∉ E8 := mt (hmem_E8 x y).mp hx
            simp [B0, hnot]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at hsub
        linarith
      rw [hdiff_W]
      rcases zmod2_cases c with hc | hc
      · -- `c = 0`: `∑_{x ∈ supp} 2 * sgn(a·x) = 8 * (if Q a = 0 then 1 else 0)`!
        rw [hc, ← hA_eq]
        have hterm : ∀ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
            ((1 - sgn (g x 0)) + sgn (0 : ZMod 2) * (1 - sgn (g x 1))) * sgn (dotProduct a x) =
              2 * sgn (dotProduct a x) := by
          intro x hx
          have h0 := (hx_rel x (Finset.mem_filter.mp hx).2).1
          rw [sgn_zero]
          linear_combination -sgn (dotProduct a x) * h0
        rw [Finset.sum_congr rfl hterm]
        -- Note `∑_{adj x = (·,·,0)} sgn(a·x) = if (e0.symm a).1 = 0 ∧ (e0.symm a).2.1 = 0 then 4 else 0`!
        -- Even cleaner: check `W_0(a) := ∑_{x : (adj x).2.2 = 0} 2 * sgn(a·x) = 8` iff `Q a = 0`!
        -- Wait: from `hQ_eq`: `Q(e0(u, v, z)) = u·v + α·u + β·v + γ·z = u·v + α·u + β·v` (since `γ = 0`)!
        -- Wait: `W Q 0 = -16` forces `dotProduct α β = 1` (`sgn(α·β) = -1`), so `α = 1` AND `β = 1` (in `Vec 1`),
        -- so `Q(e0(u, v, z)) = u*v + u + v = 0 ↔ u = 0 ∧ v = 0`!!
        have hαβ : α = (fun _ => 1) ∧ β = (fun _ => 1) := by
          have h0 := hWQ_eval 0
          simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero, hγ0, ↓reduceIte] at h0
          rw [hWQ0_eq] at h0
          norm_num at h0
          have hsgn : sgn (dotProduct α β) = -1 := by linarith
          have hdot1 : dotProduct α β = 1 := by
            rcases zmod2_cases (dotProduct α β) with hd | hd <;> simp [hd, sgn] at hsgn ⊢
          have h1 : α 0 * β 0 = 1 := by
            simpa [dotProduct, Fin.sum_univ_one] using hdot1
          have hα1 : α 0 = 1 := by rcases zmod2_cases (α 0) with h | h <;> simp [h] at h1 ⊢
          have hβ1 : β 0 = 1 := by rcases zmod2_cases (β 0) with h | h <;> simp [h] at h1 ⊢
          exact ⟨by ext i; rw [Subsingleton.elim i 0, hα1], by ext i; rw [Subsingleton.elim i 0, hβ1]⟩
        have hQa_iff : Q a = 0 ↔ (e0.symm a).1 = 0 ∧ (e0.symm a).2.1 = 0 := by
          have ha_eq : a = e0 (e0.symm a) := (e0.apply_symm_apply a).symm
          rcases hp : e0.symm a with ⟨u, v, z⟩
          rw [ha_eq, hp, hQ_eq, hγ0, zero_dotProduct, add_zero, hαβ.1, hαβ.2]
          simp only [dotProduct, Fin.sum_univ_one, one_mul]
          have hu : u = 0 ↔ u 0 = 0 := ⟨fun h => by rw [h]; rfl, fun h => by ext i; rw [Subsingleton.elim i 0, h]; rfl⟩
          have hv : v = 0 ↔ v 0 = 0 := ⟨fun h => by rw [h]; rfl, fun h => by ext i; rw [Subsingleton.elim i 0, h]; rfl⟩
          rw [hu, hv]
          rcases zmod2_cases (u 0) with h1 | h1 <;> rcases zmod2_cases (v 0) with h2 | h2 <;>
            (simp [h1, h2]; try decide)
        have hsum_2 : ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
            2 * sgn (dotProduct a x) = if Q a = 0 then 8 else 0 := by
          rw [← Finset.mul_sum]
          have hpull : ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0), sgn (dotProduct a x) =
              ∑ p : Vec 1 × Vec 1, sgn (dotProduct (e0.symm a).1 p.1 + dotProduct (e0.symm a).2.1 p.2) := by
            have h1 : ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0), sgn (dotProduct a x) =
                ∑ x : Vec 5, if (adj x).2.2 = 0 then sgn (dotProduct a x) else 0 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            rw [h1, ← Equiv.sum_comp eAdj.symm.toEquiv]
            have hpt : ∀ p : Vec 1 × Vec 1 × Vec 3,
                (if (adj (eAdj.symm p)).2.2 = 0 then sgn (dotProduct a (eAdj.symm p)) else 0) =
                  if p.2.2 = 0 then sgn (dotProduct (e0.symm a).1 p.1 + dotProduct (e0.symm a).2.1 p.2.1) else 0 := fun p => by
              have happ : adj (eAdj.symm p) = p := eAdj.apply_symm_apply p
              rw [happ]
              by_cases hp : p.2.2 = 0
              · rw [if_pos hp, if_pos hp]
                have ha_eq : a = e0 (e0.symm a) := (e0.apply_symm_apply a).symm
                conv_lhs => rw [ha_eq, dotProduct_comm_vec]
                have hdot := hadj_dot (eAdj.symm p) (e0.symm a).1 (e0.symm a).2.1 (e0.symm a).2.2
                rw [happ, hp] at hdot
                have he0_eta : ((e0.symm a).1, (e0.symm a).2.1, (e0.symm a).2.2) = e0.symm a := by
                  rcases e0.symm a with ⟨_, _, _⟩; rfl
                rw [he0_eta] at hdot
                rw [hdot, zero_dotProduct, add_zero, dotProduct_comm_vec p.1, dotProduct_comm_vec p.2.1]
              · rw [if_neg hp, if_neg hp]
            simp_rw [LinearEquiv.coe_toEquiv, hpt, Fintype.sum_prod_type]
            have hsumz : ∀ (u v : Vec 1),
                (∑ z : Vec 3, if z = 0 then sgn (dotProduct (e0.symm a).1 u + dotProduct (e0.symm a).2.1 v) else 0) =
                  sgn (dotProduct (e0.symm a).1 u + dotProduct (e0.symm a).2.1 v) := fun u v => by
              rw [Finset.sum_ite_eq']; simp
            simp_rw [hsumz]
          rw [hpull, Fintype.sum_prod_type]
          simp_rw [sgn_add, ← Finset.mul_sum, ← Finset.sum_mul, sum_sgn_dotProduct_right]
          by_cases hq : Q a = 0
          · rcases hQa_iff.mp hq with ⟨h1, h2⟩
            rw [if_pos hq, if_pos h1, if_pos h2]; norm_num
          · rw [if_neg hq]
            by_cases h1 : (e0.symm a).1 = 0
            · have h2 : (e0.symm a).2.1 ≠ 0 := fun h2 => hq (hQa_iff.mpr ⟨h1, h2⟩)
              rw [if_pos h1, if_neg h2]; norm_num
            · rw [if_neg h1]; norm_num
        rw [hsum_2]
        have hAsq := hA_sq a
        by_cases hq : Q a = 0
        · rw [if_pos hq] at hAsq ⊢
          have hA0 : A a = 0 := sq_eq_zero_iff.mp hAsq
          rw [hA0, zero_add]; norm_num
        · rw [if_neg hq] at hAsq ⊢
          rw [add_zero]; rw [← sq_abs (A a)] at hAsq
          have : |A a| = 8 := by nlinarith only [hAsq, abs_nonneg (A a)]
          rw [this]; norm_num
      · -- `c = 1`: `∑_{x ∈ supp} (- (sgn(g x 0) - sgn(g x 1))) * sgn(a·x) = (1/8) * ∑ W Q x * sgn(a·x) = 4 * sgn(Q a)`!
        rw [hc, ← hB_eq]
        have hterm : ∀ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
            ((1 - sgn (g x 0)) + sgn (1 : ZMod 2) * (1 - sgn (g x 1))) * sgn (dotProduct a x) =
              -(sgn (g x 0) - sgn (g x 1)) * sgn (dotProduct a x) := fun x _ => by
          rw [sgn_one]; ring
        rw [Finset.sum_congr rfl hterm]
        have hsum_4 : 8 * ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
            (-(sgn (g x 0) - sgn (g x 1))) * sgn (dotProduct a x) = 32 * sgn (Q a) := by
          rw [Finset.mul_sum]
          have hpt : ∀ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
              8 * (-(sgn (g x 0) - sgn (g x 1)) * sgn (dotProduct a x)) = W Q x * sgn (dotProduct a x) := by
            intro x hx
            have h2 := (hx_rel x (Finset.mem_filter.mp hx).2).2
            linear_combination -sgn (dotProduct a x) * h2
          rw [Finset.sum_congr rfl hpt]
          have hext : ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0), W Q x * sgn (dotProduct a x) =
              ∑ x : Vec 5, W Q x * sgn (dotProduct a x) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec 5 => (adj x).2.2 = 0)]
            have hzero : ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => ¬ (adj x).2.2 = 0), W Q x * sgn (dotProduct a x) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hne : (adj x).2.2 ≠ 0 := (Finset.mem_filter.mp hx).2
                have h0 : W Q x = 0 := by rw [hWQ_eval x, hγ0, zero_add, if_neg hne, mul_zero]
                rw [h0, zero_mul]
            rw [hzero, add_zero]
          rw [hext]
          have hww := walsh_walsh (fun t : Vec 5 => sgn (Q t)) a
          change ∑ x : Vec 5, W Q x * sgn (dotProduct a x) = 2 ^ 5 * sgn (Q a) at hww
          linarith
        have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : Vec 5 => (adj x).2.2 = 0),
            (-(sgn (g x 0) - sgn (g x 1))) * sgn (dotProduct a x) = 4 * sgn (Q a) := by linarith
        rw [hsum_eq, hB_exact a]
        by_cases ha : a ∈ S12
        · rw [if_pos ha]
          have heq : sgn (Q a) * (4 - 16 * 1) + 4 * sgn (Q a) = -(8 * sgn (Q a)) := by ring
          rw [heq, abs_neg, abs_mul, abs_sgn, mul_one]; norm_num
        · rw [if_neg ha]
          have heq : sgn (Q a) * (4 - 16 * 0) + 4 * sgn (Q a) = 8 * sgn (Q a) := by ring
          rw [heq, abs_mul, abs_sgn, mul_one]; norm_num
    -- Now combine `normal_flat_parseval_l2` on `B0` with the exact `E₈` dual bound `A₈ ≤ 2*Δ + (1/2)*R`!
    set R56 : ℝ := ∑ z ∈ Finset.univ \ E8, (K - sgnR (B0 z) * w z)
    have hwOut : ∀ z : Vec 6, (∀ v : Vec 3, z ≠ (0 : Vec 6) + L v) → 0 ≤ sgnR (B0 z) * w z := by
      intro z hz
      have hnot : z ∉ E8 := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨v, _, rfl⟩; exact hz v rfl
      simp only [B0, if_neg hnot]; exact hwS z
    rcases normal_flat_parseval_l2 (d := 3) (by omega) B0 0 L hB0_normal K Δ hK hΔ w hwP hwOut with
      ⟨hR_nn, _, hparseval⟩
    -- Prove `A₈ := ∑ v : Vec 3, |w (0 + L v)| ≤ 2 * Δ + (1/2) * R56` using `h = (1/8) * R_func`!
    have hA8_bd : ∑ v : Vec 3, |w ((0 : Vec 6) + L v)| ≤ 2 * Δ + (1 / 2 : ℝ) * R56 := by
      set h : Vec 6 → ℝ := fun z => (1 / 8 : ℝ) * R_func z
      -- On `E8`: `h z = sgnR (f z)`; outside `E8`: `|h z| ≤ 1/2`!
      have hh_E8 : ∀ z ∈ E8, h z = sgnR (f z) := by
        intro z hz
        set x := ((snocEquiv 5).symm z).1
        set y := ((snocEquiv 5).symm z).2
        have hz_eq : z = snocEquiv 5 (x, y) := ((snocEquiv 5).apply_symm_apply z).symm
        have hx0 : (adj x).2.2 = 0 := (hmem_E8 x y).mp (by rw [← hz_eq]; exact hz)
        have hrel := hx_rel x hx0
        have hfx : f (snocEquiv 5 (x, y)) = g x y := by simp [f]
        rw [hz_eq]; simp only [h, hR_eval, hfx]
        have hWQ_eq' : (W Q x : ℝ) = -8 * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) := by
          have : W Q x = -8 * (sgn (g x 0) - sgn (g x 1)) := by linarith [hrel.2]
          exact_mod_cast this
        rw [hWQ_eq']
        rcases zmod2_cases y with hy | hy
        · rw [hy, sgnR_zero, one_mul]; simp only [sgnR]
          have hsum0 : (sgn (g x 0) : ℝ) + (sgn (g x 1) : ℝ) = 0 := by exact_mod_cast hrel.1
          linarith
        · rw [hy, sgnR_one]; simp only [sgnR]
          have hsum0 : (sgn (g x 0) : ℝ) + (sgn (g x 1) : ℝ) = 0 := by exact_mod_cast hrel.1
          linarith
      have hh_out : ∀ z ∈ Finset.univ \ E8, |h z| ≤ (1 / 2 : ℝ) := by
        intro z hz
        set x := ((snocEquiv 5).symm z).1
        set y := ((snocEquiv 5).symm z).2
        have hz_eq : z = snocEquiv 5 (x, y) := ((snocEquiv 5).apply_symm_apply z).symm
        have hx_ne : (adj x).2.2 ≠ 0 := fun h0 =>
          (Finset.mem_sdiff.mp hz).2 (by rw [hz_eq]; exact (hmem_E8 x y).mpr h0)
        have hWQx0 : W Q x = 0 := by rw [hWQ_eval x, hγ0, zero_add, if_neg hx_ne, mul_zero]
        rw [hz_eq]; simp only [h, hR_eval, hWQx0, Int.cast_zero, zero_div, sub_zero,
          abs_mul, abs_sgnR, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : |(sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)| ≤ 2 := by
          rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;>
            simp [h0, h1, sgn] <;> norm_num
        linarith
      -- Exact inner product `∑ z, sgnR (f z) * h z = 24`, hence `∑_{z ∉ E8} sgnR (f z) * h z = 16`!
      have hsf_h : ∑ z : Vec 6, sgnR (f z) * h z = 24 := by
        have hpl : (64 : ℝ) * ∑ z : Vec 6, sgnR (f z) * h z =
            ∑ ω : Vec 6, (W f ω : ℝ) * walshR h ω := by
          have h1 := sum_walshR_mul (fun z : Vec 6 => sgnR (f z)) h
          simp_rw [walshR_sgn] at h1
          norm_num at h1; linarith
        have hsum_ω : ∑ ω : Vec 6, (W f ω : ℝ) * walshR h ω = 1536 := by
          have hwh : ∀ ω : Vec 6, walshR h ω = (1 / 8 : ℝ) * walshR R_func ω := fun ω =>
            walshR_smul (1 / 8 : ℝ) R_func ω
          simp_rw [hwh, hwalsh_R]
          rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
          simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
          have hpt : ∀ (a : Vec 5) (c : ZMod 2),
              (W f (snocEquiv 5 (a, c)) : ℝ) *
                ((1 / 8 : ℝ) * if (snocEquiv 5 (a, c)) (Fin.last 5) = 1 ∧
                    (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) ∈ S12
                  then 64 * (-(sgn (Q (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc)) : ℝ)) else 0) =
              if c = 1 ∧ a ∈ S12 then 96 else 0 := by
            intro a c
            have hlast : (snocEquiv 5 (a, c)) (Fin.last 5) = c := by simp [snocEquiv, Fin.last]
            have hinit : (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) = a := by
              ext i; simp [snocEquiv]
            rw [hlast, hinit]
            by_cases hca : c = 1 ∧ a ∈ S12
            · rw [if_pos hca, if_pos hca, hca.1, ← hB_eq, hB_exact a, if_pos hca.2]
              have hsq : ((sgn (Q a) : ℝ)) * ((sgn (Q a) : ℝ)) = 1 := sgnR_mul_self (Q a)
              push_cast
              calc _ = 96 * ((sgn (Q a) : ℝ) * (sgn (Q a) : ℝ)) := by ring
                _ = 96 := by rw [hsq, mul_one]
            · rw [if_neg hca, if_neg hca]; ring
          simp_rw [hpt, sum_zmod2]
          trans (∑ a : Vec 5, if a ∈ S12 then (96 : ℝ) else 0)
          · exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S12 <;> simp [ha]
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            have hm12R : (S12.card : ℝ) = 16 := by
              have hcard : (S12.card : ℤ) = 16 := hm12_eq16
              exact_mod_cast hcard
            rw [hm12R]; norm_num
        linarith
      -- Plancherel upper bound `∑ z, h z * w z ≤ 16 * K + 2 * Δ`:
      have hhw_ub : ∑ z : Vec 6, h z * w z ≤ 16 * K + 2 * Δ := by
        have hpl : (64 : ℝ) * ∑ z : Vec 6, h z * w z =
            ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR h ω * walshR w ω := by
          have h1 := sum_walshR_mul h w
          have h0 : walshR h 0 * walshR w 0 = 0 := by rw [walshR_zero w, hwP.2.1, mul_zero]
          have h2 := Finset.add_sum_erase Finset.univ (fun ω => walshR h ω * walshR w ω) (Finset.mem_univ 0)
          norm_num at h1; linarith
        have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = 128 := by
          have hwh : ∀ ω : Vec 6, walshR h ω = (1 / 8 : ℝ) * walshR R_func ω := fun ω =>
            walshR_smul (1 / 8 : ℝ) R_func ω
          have h0 : |walshR h 0| = 0 := by
            rw [hwh, hwalsh_R]; simp
          have hfull : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = ∑ ω : Vec 6, |walshR h ω| := by
            have := Finset.add_sum_erase Finset.univ (fun ω => |walshR h ω|) (Finset.mem_univ 0)
            linarith
          rw [hfull]
          simp_rw [hwh, hwalsh_R]
          rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
          simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
          have hpt : ∀ (a : Vec 5) (c : ZMod 2),
              |(1 / 8 : ℝ) * if (snocEquiv 5 (a, c)) (Fin.last 5) = 1 ∧
                  (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) ∈ S12
                then 64 * (-(sgn (Q (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc)) : ℝ)) else 0| =
              if c = 1 ∧ a ∈ S12 then 8 else 0 := by
            intro a c
            have hlast : (snocEquiv 5 (a, c)) (Fin.last 5) = c := by simp [snocEquiv, Fin.last]
            have hinit : (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) = a := by
              ext i; simp [snocEquiv]
            rw [hlast, hinit]
            by_cases hca : c = 1 ∧ a ∈ S12
            · rw [if_pos hca, if_pos hca, abs_mul, abs_mul, abs_neg]
              have habs1 : |(sgn (Q a) : ℝ)| = 1 := abs_sgnR (Q a)
              rw [habs1]; norm_num
            · rw [if_neg hca, if_neg hca, mul_zero, abs_zero]
          simp_rw [hpt, sum_zmod2]
          trans (∑ a : Vec 5, if a ∈ S12 then (8 : ℝ) else 0)
          · exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S12 <;> simp [ha]
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            have hm12R : (S12.card : ℝ) = 16 := by
              have hcard : (S12.card : ℤ) = 16 := hm12_eq16
              exact_mod_cast hcard
            rw [hm12R]; norm_num
        have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR h ω * walshR w ω ≤
            (8 * K + Δ) * ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ω hω => ?_
          have hbd := hwP.2.2 ω (Finset.mem_erase.mp hω).1
          norm_num at hbd
          calc walshR h ω * walshR w ω ≤ |walshR h ω * walshR w ω| := le_abs_self _
            _ = |walshR h ω| * |walshR w ω| := abs_mul _ _
            _ ≤ |walshR h ω| * (8 * K + Δ) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
            _ = (8 * K + Δ) * |walshR h ω| := mul_comm _ _
        rw [hsum_abs] at hle; linarith
      -- Lower bound `∑ z, h z * w z` by splitting into `E8` and `E8ᶜ`:
      have hhw_lb : (∑ v : Vec 3, |w ((0 : Vec 6) + L v)|) + 16 * K - (1 / 2 : ℝ) * R56 ≤
          ∑ z : Vec 6, h z * w z := by
        have hsplit : ∑ z : Vec 6, h z * w z =
            (∑ z ∈ E8, h z * w z) + ∑ z ∈ Finset.univ \ E8, h z * w z := by
          rw [← Finset.sum_sdiff (Finset.subset_univ E8)]; ring
        have hE8_part : ∑ z ∈ E8, h z * w z = ∑ v : Vec 3, |w ((0 : Vec 6) + L v)| := by
          have h1 : ∑ z ∈ E8, h z * w z = ∑ z ∈ E8, |w z| := by
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [hh_E8 z hz]; exact (abs_eq_sgnR_mul_of_hasSign hwS z).symm
          rw [h1, Finset.sum_image (fun v₁ _ v₂ _ heq => hL_inj (add_left_cancel heq))]
        have hsf_out : ∑ z ∈ Finset.univ \ E8, sgnR (f z) * h z = 16 := by
          have hE8_sf : ∑ z ∈ E8, sgnR (f z) * h z = 8 := by
            have hpt : ∀ z ∈ E8, sgnR (f z) * h z = 1 := fun z hz => by
              rw [hh_E8 z hz, sgnR_mul_self]
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : E8.card = 8 := by
              rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hL_inj (add_left_cancel h)),
                Finset.card_univ, card_vec]; norm_num
            exact_mod_cast hcard
          have hs := Finset.sum_sdiff (Finset.subset_univ E8) (f := fun z => sgnR (f z) * h z)
          linarith
        have hout_lb : 16 * K - (1 / 2 : ℝ) * R56 ≤ ∑ z ∈ Finset.univ \ E8, h z * w z := by
          have hpt : ∀ z ∈ Finset.univ \ E8,
              K * (sgnR (f z) * h z) - (1 / 2 : ℝ) * (K - sgnR (B0 z) * w z) ≤ h z * w z := by
            intro z hz
            have hnot : z ∉ E8 := (Finset.mem_sdiff.mp hz).2
            have hBf : B0 z = f z := by simp [B0, hnot]
            rw [hBf]
            have hsq := sgnR_mul_self (f z)
            have hrew : h z * w z =
                K * (sgnR (f z) * h z) - (sgnR (f z) * h z) * (K - sgnR (f z) * w z) := by
              linear_combination -(h z * w z) * hsq
            rw [hrew]
            have hr_nn : 0 ≤ K - sgnR (f z) * w z := by
              have : sgnR (f z) * w z ≤ K := by
                calc sgnR (f z) * w z ≤ |sgnR (f z) * w z| := le_abs_self _
                  _ = |w z| := by rw [abs_mul, abs_sgnR, one_mul]
                  _ ≤ K := hwP.1 z
              linarith
            have hcoef : sgnR (f z) * h z ≤ 1 / 2 := by
              calc sgnR (f z) * h z ≤ |sgnR (f z) * h z| := le_abs_self _
                _ = |h z| := by rw [abs_mul, abs_sgnR, one_mul]
                _ ≤ 1 / 2 := hh_out z hz
            nlinarith only [hr_nn, hcoef]
          have hsum := Finset.sum_le_sum hpt
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsf_out] at hsum
          linarith
        linarith
      linarith
    -- Finally combine `hparseval` (`R56 ≤ 4*K - Δ`) and `hA8_bd` (`R56 ≥ 4*K - Δ`)!
    have hparseval' : ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2 -
        R56 * (K - 2 * Δ / 8 - 2 * R56 / 8) := by
      have hpow3 : (2 : ℝ) ^ 3 = 8 := by norm_num
      have hpow6 : (2 : ℝ) ^ (2 * 3) = 64 := by norm_num
      change ∑ z : Vec 6, (w z) ^ 2 ≤
        ((2 : ℝ) ^ (2 * 3) - (2 : ℝ) ^ 3) * K ^ 2 + (1 - 1 / (2 : ℝ) ^ 3) * Δ ^ 2 -
          R56 * (K - 2 * Δ / (2 : ℝ) ^ 3 - 2 * R56 / (2 : ℝ) ^ 3) at hparseval
      rw [hpow3, hpow6] at hparseval; linarith
    by_cases hR_le : R56 ≤ 4 * K - Δ
    · -- Branch A: `56 K^2 + (7/8) Δ^2 - R56 * (K - Δ/4 - R56/4) ≤ 56 K^2 + (7/8) Δ^2`!
      have hprod : 0 ≤ R56 * (K - 2 * Δ / 8 - 2 * R56 / 8) :=
        mul_nonneg hR_nn (by linarith)
      linarith
    · -- Branch B: `∑_{E8} w^2 ≤ K * A₈ ≤ 2*K*Δ + (1/2)*K*R56`, `∑_{E8ᶜ} w^2 ≤ 56*K^2 - K*R56`!
      push Not at hR_le
      have hF_l2 : ∑ v : Vec 3, (w ((0 : Vec 6) + L v)) ^ 2 ≤ K * ∑ v : Vec 3, |w ((0 : Vec 6) + L v)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← sq_abs (w ((0 : Vec 6) + L v)), sq]
        exact mul_le_mul_of_nonneg_right (hwP.1 _) (abs_nonneg _)
      have hout_l2 : ∑ z ∈ Finset.univ \ E8, (w z) ^ 2 ≤ 56 * K ^ 2 - K * R56 := by
        have hpt : ∀ z ∈ Finset.univ \ E8, (w z) ^ 2 ≤ K ^ 2 - K * (K - sgnR (B0 z) * w z) := by
          intro z hz
          have hnot : z ∉ E8 := (Finset.mem_sdiff.mp hz).2
          have hnn : 0 ≤ sgnR (B0 z) * w z := by simp only [B0, if_neg hnot]; exact hwS z
          have hle : sgnR (B0 z) * w z ≤ K := by
            calc sgnR (B0 z) * w z ≤ |sgnR (B0 z) * w z| := le_abs_self _
              _ = |w z| := by rw [abs_mul, abs_sgnR, one_mul]
              _ ≤ K := hwP.1 z
          have hsq : (w z) ^ 2 = (sgnR (B0 z) * w z) ^ 2 := by
            rw [mul_pow, sgnR_sq, one_mul]
          rw [hsq]; nlinarith only [hnn, hle]
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
        have hcard_out : ((Finset.univ \ E8).card : ℝ) = 56 := by
          have hEc : E8.card = 8 := by
            rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hL_inj (add_left_cancel h)),
              Finset.card_univ, card_vec]; norm_num
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_vec, hEc]; norm_num
        rw [hcard_out] at hsum; exact hsum
      have htot_split : ∑ z : Vec 6, (w z) ^ 2 =
          (∑ v : Vec 3, (w ((0 : Vec 6) + L v)) ^ 2) + ∑ z ∈ Finset.univ \ E8, (w z) ^ 2 := by
        have h1 := (Finset.sum_sdiff (Finset.subset_univ E8) (f := fun z => (w z) ^ 2)).symm
        rw [Finset.sum_image (fun v₁ _ v₂ _ heq => hL_inj (add_left_cancel heq))] at h1
        linarith
      have hmulA : K * ∑ v : Vec 3, |w ((0 : Vec 6) + L v)| ≤ K * (2 * Δ + (1 / 2 : ℝ) * R56) :=
        mul_le_mul_of_nonneg_left hA8_bd hK
      have hcomb : ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + 2 * K * Δ - (1 / 2 : ℝ) * K * R56 := by
        linarith
      -- Either `4*K - Δ ≥ 0` (so `R56 ≥ 4*K - Δ` gives `56 K^2 + (5/2) K Δ - 2 K^2 ≤ 56 K^2 + (7/8) Δ^2`)
      -- OR `4*K - Δ < 0` (so `R56 ≥ 0` gives `56 K^2 + 2 K Δ ≤ 56 K^2 + (7/8) Δ^2` since `Δ > 4 K`)!
      have hquad1 : 2 * K * Δ - (1 / 2 : ℝ) * K * (4 * K - Δ) ≤ (7 / 8 : ℝ) * Δ ^ 2 := by
        nlinarith [sq_nonneg (7 * Δ - 10 * K)]
      by_cases h4K : 0 ≤ 4 * K - Δ
      · nlinarith
      · nlinarith [mul_nonneg hK hR_nn]
  · -- **CASE `r = 2` (Rank-4 Mod-16 Quadratic)**: `h = (3 / m₁₂) * R_func` gives `‖w‖₁ ≤ 52 K + 3 Δ`,
    -- and `52 K^2 + 3 K Δ ≤ 56 K^2 + (7/8) Δ^2` for ALL `K, Δ ≥ 0`!
    subst hr2
    have hWQ_bd : ∀ x : Vec 5, |W Q x| ≤ 8 := fun x => by
      rw [hWQ_eval x]; split_ifs
      · rw [abs_mul, abs_mul, abs_sgn]; norm_num
      · simp
    have hwtQ_le20 : (wt Q : ℤ) ≤ 20 := by
      have hw0 := W_zero_eq Q; norm_num at hw0
      have := (abs_le.mp (hWQ_bd 0)).1; omega
    have hm12_ge18 : 18 ≤ m12 := by omega
    have hm12_pos : (0 : ℝ) < (m12 : ℝ) := by
      have : (18 : ℝ) ≤ (m12 : ℝ) := by exact_mod_cast hm12_ge18
      linarith
    set h : Vec 6 → ℝ := fun z => (3 / (m12 : ℝ)) * R_func z
    have hh_bd : ∀ z : Vec 6, |h z| ≤ 1 := by
      intro z
      set x := ((snocEquiv 5).symm z).1
      set y := ((snocEquiv 5).symm z).2
      have hz_eq : z = snocEquiv 5 (x, y) := ((snocEquiv 5).apply_symm_apply z).symm
      rw [hz_eq]; simp only [h, hR_eval, abs_mul, abs_sgnR, one_mul]
      have h1 : |2 * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) - (W Q x : ℝ) / 4| ≤ 6 := by
        have hW8 : |(W Q x : ℝ)| ≤ 8 := by exact_mod_cast hWQ_bd x
        have hg2 : |(sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)| ≤ 2 := by
          rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;>
            simp [h0, h1, sgn] <;> norm_num
        have htri := abs_sub (2 * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ))) ((W Q x : ℝ) / 4)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at htri
        linarith
      have h3m : |(3 : ℝ) / (m12 : ℝ)| = 3 / (m12 : ℝ) :=
        abs_of_nonneg (div_nonneg (by norm_num) (le_of_lt hm12_pos))
      rw [h3m]
      have hm18 : (18 : ℝ) ≤ (m12 : ℝ) := by exact_mod_cast hm12_ge18
      calc (3 / (m12 : ℝ)) * |2 * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) - (W Q x : ℝ) / 4|
          ≤ (3 / (m12 : ℝ)) * 6 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) (le_of_lt hm12_pos))
        _ = 18 / (m12 : ℝ) := by ring
        _ ≤ 1 := (div_le_one hm12_pos).mpr hm18
    have hbd_dual := bounded_dual_l1_bound f h w K (8 * K + Δ) hK (by linarith) hh_bd hwP.1 hwP.2.1
      (fun ω hω => by simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using hwP.2.2 ω hω)
    have hl1_eq : ∑ z : Vec 6, sgnR (f z) * w z = ∑ z : Vec 6, |w z| :=
      Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
    have hwh : ∀ ω : Vec 6, walshR h ω = (3 / (m12 : ℝ)) * walshR R_func ω := fun ω =>
      walshR_smul (3 / (m12 : ℝ)) R_func ω
    have hsum_hW : ∑ ω : Vec 6, walshR h ω * (W f ω : ℝ) = 36 * 64 := by
      simp_rw [hwh, hwalsh_R]
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      have hpt : ∀ (a : Vec 5) (c : ZMod 2),
          (3 / (m12 : ℝ) * if (snocEquiv 5 (a, c)) (Fin.last 5) = 1 ∧
              (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) ∈ S12
            then 64 * (-(sgn (Q (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc)) : ℝ)) else 0) *
            (W f (snocEquiv 5 (a, c)) : ℝ) =
          if c = 1 ∧ a ∈ S12 then (36 * 64 : ℝ) / (m12 : ℝ) else 0 := by
        intro a c
        have hlast : (snocEquiv 5 (a, c)) (Fin.last 5) = c := by simp [snocEquiv, Fin.last]
        have hinit : (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) = a := by
          ext i; simp [snocEquiv]
        rw [hlast, hinit]
        by_cases hca : c = 1 ∧ a ∈ S12
        · rw [if_pos hca, if_pos hca, hca.1, ← hB_eq, hB_exact a, if_pos hca.2]
          have hsq : ((sgn (Q a) : ℝ)) * ((sgn (Q a) : ℝ)) = 1 := sgnR_mul_self (Q a)
          push_cast
          calc _ = (36 * 64 : ℝ) / (m12 : ℝ) * ((sgn (Q a) : ℝ) * (sgn (Q a) : ℝ)) := by ring
            _ = (36 * 64 : ℝ) / (m12 : ℝ) := by rw [hsq, mul_one]
        · rw [if_neg hca, if_neg hca]; ring
      simp_rw [hpt, sum_zmod2]
      trans (∑ a : Vec 5, if a ∈ S12 then (36 * 64 : ℝ) / (m12 : ℝ) else 0)
      · exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S12 <;> simp [ha]
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hcast : (S12.card : ℝ) = (m12 : ℝ) := by simp [m12]
        rw [hcast, mul_div_cancel₀ _ (ne_of_gt hm12_pos)]
    have hsum_habs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = 3 * 64 := by
      have h0 : |walshR h 0| = 0 := by rw [hwh, hwalsh_R]; simp
      have hfull : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = ∑ ω : Vec 6, |walshR h ω| := by
        have := Finset.add_sum_erase Finset.univ (fun ω => |walshR h ω|) (Finset.mem_univ 0)
        linarith
      rw [hfull]
      simp_rw [hwh, hwalsh_R]
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      have hpt : ∀ (a : Vec 5) (c : ZMod 2),
          |(3 / (m12 : ℝ)) * if (snocEquiv 5 (a, c)) (Fin.last 5) = 1 ∧
              (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) ∈ S12
            then 64 * (-(sgn (Q (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc)) : ℝ)) else 0| =
          if c = 1 ∧ a ∈ S12 then (3 * 64 : ℝ) / (m12 : ℝ) else 0 := by
        intro a c
        have hlast : (snocEquiv 5 (a, c)) (Fin.last 5) = c := by simp [snocEquiv, Fin.last]
        have hinit : (fun i : Fin 5 => (snocEquiv 5 (a, c)) i.castSucc) = a := by
          ext i; simp [snocEquiv]
        rw [hlast, hinit]
        by_cases hca : c = 1 ∧ a ∈ S12
        · rw [if_pos hca, if_pos hca, abs_mul, abs_mul, abs_neg]
          have habs1 : |(sgn (Q a) : ℝ)| = 1 := abs_sgnR (Q a)
          rw [habs1, mul_one,
            abs_of_nonneg (div_nonneg (by norm_num) (le_of_lt hm12_pos)),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]; ring
        · rw [if_neg hca, if_neg hca, mul_zero, abs_zero]
      simp_rw [hpt, sum_zmod2]
      trans (∑ a : Vec 5, if a ∈ S12 then (3 * 64 : ℝ) / (m12 : ℝ) else 0)
      · exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S12 <;> simp [ha]
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hcast : (S12.card : ℝ) = (m12 : ℝ) := by simp [m12]
        rw [hcast, mul_div_cancel₀ _ (ne_of_gt hm12_pos)]
    rw [hl1_eq, hsum_hW, hsum_habs] at hbd_dual
    norm_num at hbd_dual
    have hl2 := l2_le_K_mul_l1 w K hwP.1
    -- `52 K^2 + 3 K Δ ≤ 56 K^2 + (7/8) Δ^2` since `32 K^2 - 24 K Δ + 7 Δ^2 = (1/7)*(7Δ - 12K)^2 + (80/7) K^2 ≥ 0`!
    nlinarith [sq_nonneg (7 * Δ - 12 * K)]

/-- **Theorem 1 (Complete All-`Δ` Sharp Hypercube Uncertainty for ALL Balanced 6-Variable Functions)**:
    For **every** balanced `g : Vec 6 → ZMod 2` (with NO bent-proximity or normal-flat assumption),
    **every** `K ≥ 0`, **every** `Δ ≥ 0` (with NO upper bound on `Δ`), and every `w ∈ 𝒫_3(K, Δ)`
    sign-compatible with `g`:
      `∑ z : Vec 6, (w z)² ≤ 56 * K² + (7 / 8) * Δ²`. -/
theorem balanced_6var_exact_parabola
    (g : Vec 6 → ZMod 2) (hbal : IsBalanced g)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w) (hwS : HasSign g w) :
    ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2 := by
  by_cases h12 : ∀ ω : Vec 6, |W g ω| ≤ 12
  · -- Normalize `g` identically to `balanced_6var_l1_uncertainty` and invoke `balanced_6var_normalized_exact_parabola`!
    have h4dvd : ∀ ω : Vec 6, (4 : ℤ) ∣ W g ω := four_dvd_W_of_balanced (by omega) g hbal
    let p_lin : Vec 6 → ZMod 2 := fun ω => ((W g ω / 4 : ℤ) : ZMod 2)
    have hp_second : ∀ a u v : Vec 6, p_lin a + p_lin (a + u) + p_lin (a + v) + p_lin (a + u + v) = 0 := by
      intro a u v
      have h8 := W_second_diff_mod_eight (by omega) g a u v
      have hdiv4 : ∀ ω : Vec 6, 4 * (W g ω / 4) = W g ω := fun ω => Int.mul_ediv_cancel' (h4dvd ω)
      have h2dvd : (2 : ℤ) ∣ (W g a / 4 + W g (a + u) / 4 + W g (a + v) / 4 + W g (a + u + v) / 4) := by
        rcases h8 with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have ha := hdiv4 a; have hu := hdiv4 (a + u); have hv := hdiv4 (a + v); have huv := hdiv4 (a + u + v)
        linarith
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
      simpa only [Int.cast_add, p_lin] using hz
    rcases affine_of_second_diff_zero p_lin hp_second with ⟨b, c_lin, hp_eq⟩
    have hc_lin0 : c_lin = 0 := by
      have h0 := hp_eq 0
      have hp0 : p_lin 0 = 0 := by simp [p_lin, show W g 0 = 0 from hbal]
      rw [hp0, zero_dotProduct, zero_add] at h0; exact h0.symm
    have hp_lin : ∀ ω : Vec 6, p_lin ω = dotProduct ω b := fun ω => by
      rw [hp_eq ω, hc_lin0, add_zero]
    have hb_ne : b ≠ 0 := by
      intro hb0
      have h8all : ∀ ω : Vec 6, (8 : ℤ) ∣ W g ω := fun ω => by
        have h4 := Int.mul_ediv_cancel' (h4dvd ω)
        have hp := hp_lin ω; rw [hb0, dotProduct_zero] at hp
        have h2 : (2 : ℤ) ∣ (W g ω / 4) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hp
        rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      have hle8 : ∀ ω : Vec 6, (W g ω) ^ 2 ≤ 64 := fun ω => by
        rcases h8all ω with ⟨t, ht⟩
        have hbd := h12 ω; rw [ht, abs_mul, show |(8 : ℤ)| = 8 by decide] at hbd
        have ht1 : |t| ≤ 1 := by omega
        have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
        rw [ht]; nlinarith
      have h0sq : (W g 0) ^ 2 = 0 := by rw [show W g 0 = 0 from hbal]; norm_num
      have hsum_le : ∑ ω : Vec 6, (W g ω) ^ 2 ≤ 63 * 64 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vec 6)), h0sq, zero_add]
        calc ∑ ω ∈ Finset.univ.erase (0 : Vec 6), (W g ω) ^ 2
            ≤ ∑ _ω ∈ Finset.univ.erase (0 : Vec 6), (64 : ℤ) := Finset.sum_le_sum fun ω _ => hle8 ω
          _ = 63 * 64 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
              norm_num
      have hP := parseval (fun x : Vec 6 => sgn (g x))
      have hsq : ∑ x : Vec 6, (sgn (g x)) ^ 2 = 64 := by
        simp_rw [sq, sgn_mul_self, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]; norm_num
      rw [hsq] at hP
      change ∑ ω : Vec 6, (W g ω) ^ 2 = 2 ^ 6 * 64 at hP; linarith
    let e_map : Vec 6 ≃ₗ[ZMod 2] Vec 6 := linearEquiv_map_last_to (k := 5) b hb_ne
    let f₁ : Vec 6 → ZMod 2 := fun z => g (e_map z)
    let w₁ : Vec 6 → ℝ := fun z => w (e_map z)
    have hf₁_W : ∀ ω : Vec 6, W f₁ ω = W g ((linearEquivTranspose e_map).symm ω) := fun ω =>
      W_comp_linearEquiv g e_map ω
    have hf₁_bal : IsBalanced f₁ := by
      rw [IsBalanced, hf₁_W, map_zero]; exact hbal
    have hf₁_bd : ∀ ω : Vec 6, |W f₁ ω| ≤ 12 := fun ω => by rw [hf₁_W]; exact h12 _
    have hf₁_mod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ)) := by
      intro ω; rw [hf₁_W]
      set ω' := (linearEquivTranspose e_map).symm ω
      have h4 := Int.mul_ediv_cancel' (h4dvd ω')
      have hp := hp_lin ω'
      have hdot_eq : dotProduct ω' b = ω (Fin.last 5) := by
        rw [← linearEquiv_map_last_to_apply (k := 5) b hb_ne]
        change dotProduct ω' (e_map.toLinearMap (Pi.single (Fin.last 5) 1)) = _
        have htr := dotProduct_linearTranspose e_map.toLinearMap ω' (Pi.single (Fin.last 5) 1)
        have happ : linearTranspose e_map.toLinearMap ω' = ω :=
          (linearEquivTranspose e_map).apply_symm_apply ω
        rw [happ] at htr; rw [← htr, dotProduct_single, mul_one]
      rw [hdot_eq] at hp
      set q := W g ω' / 4
      have hWg : W g ω' = 4 * q := by linarith
      rw [hWg]
      have hdiff_mod2 : ((q - ((ω (Fin.last 5)).val : ℤ) : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast]
        have hval : ((ω (Fin.last 5)).val : ZMod 2) = ω (Fin.last 5) := by
          rcases zmod2_cases (ω (Fin.last 5)) with h | h <;> rw [h] <;> decide
        rw [hval, show (q : ZMod 2) = p_lin ω' from rfl, hp, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hdiff_mod2 with ⟨t, ht⟩
      simp only [Nat.cast_ofNat] at ht
      exact ⟨t, by linarith⟩
    let q : Vec 6 → ZMod 2 := fun ω => (((W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ)) / 8 : ℤ) : ZMod 2)
    have hq_quad : IsQuadratic q := by
      intro a u₁ u₂ u₃
      have h16 := W_third_diff_mod_sixteen (by omega) f₁ a u₁ u₂ u₃
      have h4c := four_dvd_sum_zmod2_val_cube (a (Fin.last 5)) (u₁ (Fin.last 5))
        (u₂ (Fin.last 5)) (u₃ (Fin.last 5))
      have h16c : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ) := by
        rcases h4c with ⟨t, ht⟩; refine ⟨t, ?_⟩
        simp only [← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) := by
        simp_rw [Finset.sum_sub_distrib]; exact dvd_sub h16 h16c
      have hdiv8 : ∀ ω : Vec 6, 8 * ((W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ)) / 8) =
          W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ) := fun ω => Int.mul_ediv_cancel' (hf₁_mod8 ω)
      have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) / 8) := by
        rcases h16diff with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
              4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) / 8) =
            ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
              (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
                4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) := by
          simp_rw [Finset.mul_sum, hdiv8]
        linarith
      simp only [q, ← Int.cast_sum]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2dvd
    let Q₀ : Vec 5 → ZMod 2 := fun a => q (snocEquiv 5 (a, 0))
    let Q₁ : Vec 5 → ZMod 2 := fun a => q (snocEquiv 5 (a, 1))
    have hQ₀_quad : IsQuadratic Q₀ :=
      isQuadratic_comp_linearMap hq_quad
        ((snocEquiv 5).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec 5) (ZMod 2)))
    have hQ₀_zero : Q₀ 0 = 0 := by
      have hsnoc0 : snocEquiv 5 (0, 0) = 0 := map_zero _
      simp only [Q₀, hsnoc0, q, show W f₁ 0 = 0 from hf₁_bal, Pi.zero_apply, ZMod.val_zero]; decide
    let d_aff : Vec 5 → ZMod 2 := fun a => Q₀ a + Q₁ a
    have hd_aff : ∀ a u v : Vec 5, d_aff a + d_aff (a + u) + d_aff (a + v) + d_aff (a + u + v) = 0 := by
      intro a u v
      have h3 := hq_quad (snocEquiv 5 (a, 0)) (snocEquiv 5 (u, 0))
        (snocEquiv 5 (v, 0)) (snocEquiv 5 (0, 1))
      simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
      simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
      simp only [d_aff, Q₀, Q₁]; linear_combination h3
    rcases affine_of_second_diff_zero d_aff hd_aff with ⟨α, c₀, hd_eq⟩
    let shift : Vec 6 := snocEquiv 5 (α, 0)
    let f₂ : Vec 6 → ZMod 2 := fun z => f₁ (z + shift) + c₀
    let w₂ : Vec 6 → ℝ := fun z => sgnR c₀ * w₁ (z + shift)
    let g₂ : Vec 5 → ZMod 2 → ZMod 2 := fun x y => f₂ (snocEquiv 5 (x, y))
    have hWg₂_eq : ∀ (a : Vec 5) (c : ZMod 2),
        (∑ x : Vec 5, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct a x)) =
          W f₂ (snocEquiv 5 (a, c)) := by
      intro a c; simp only [W, walsh]
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add, g₂]; ring
    have hWf₂ : ∀ (a : Vec 5) (c : ZMod 2),
        W f₂ (snocEquiv 5 (a, c)) = sgn (dotProduct a α + c₀) * W f₁ (snocEquiv 5 (a, c)) := by
      intro a c; simp only [f₂, shift]
      rw [W_add_const, W_translate, dotProduct_snoc, mul_zero, add_zero, sgn_add]; ring
    have hg₂_bal : (∑ x : Vec 5, (sgn (g₂ x 0) + sgn (g₂ x 1))) = 0 := by
      have h0 := hWg₂_eq 0 0
      have hsnoc0 : snocEquiv 5 (0, 0) = 0 := map_zero _
      rw [hWf₂, hsnoc0, show W f₁ 0 = 0 from hf₁_bal, mul_zero] at h0
      simpa [sgn_zero, dotProduct_zero] using h0
    have hg₂_props : ∀ (a : Vec 5) (c : ZMod 2),
        let Wg := ∑ x : Vec 5, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct a x)
        |Wg| ≤ 12 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q₀ a).val : ℤ)) := by
      intro a c; dsimp only; rw [hWg₂_eq, hWf₂]
      refine ⟨by rw [abs_mul, abs_sgn, one_mul]; exact hf₁_bd _, ?_⟩
      set ω := snocEquiv 5 (a, c)
      have hω_last : ω (Fin.last 5) = c := by simp [ω, snocEquiv, Fin.last]
      have h8 := Int.mul_ediv_cancel' (hf₁_mod8 ω); rw [hω_last] at h8
      set k := (W f₁ ω - 4 * (c.val : ℤ)) / 8
      have hWf₁ : W f₁ ω = 8 * k + 4 * (c.val : ℤ) := by linarith
      have hkq : (k : ZMod 2) = q ω := by simp only [q, k, hω_last]
      rw [hWf₁]
      rcases zmod2_cases c with hc | hc
      · have hkQ0 : (k : ZMod 2) = Q₀ a := by simpa [Q₀, ω, hc] using hkq
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₀ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          push_cast; rw [hkQ0]
          rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rw [hq0] <;> decide
        rcases hk_mod with ⟨t, ht⟩; rw [hc, ZMod.val_zero]
        rcases zmod2_cases (dotProduct a α + c₀) with hs | hs
        · rw [hs, sgn_zero]; exact ⟨t, by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, one_mul]; linarith⟩
        · rw [hs, sgn_one]; exact ⟨-t - ((Q₀ a).val : ℤ), by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; linarith⟩
      · have hkQ1 : (k : ZMod 2) = Q₁ a := by simpa [Q₁, ω, hc] using hkq
        have hda : dotProduct a α + c₀ = Q₀ a + Q₁ a := (hd_eq a).symm
        rw [hda, hc, ZMod.val_one]
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₁ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          push_cast; rw [hkQ1]
          rcases zmod2_cases (Q₁ a) with hq1 | hq1 <;> rw [hq1] <;> decide
        rcases hk_mod with ⟨t, ht⟩
        rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rcases zmod2_cases (Q₁ a) with hq1 | hq1
        · rw [hq0, hq1, show (0 : ZMod 2) + 0 = 0 by decide, sgn_zero, ZMod.val_zero]
          rw [hq1, ZMod.val_zero] at ht; exact ⟨t, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (0 : ZMod 2) + 1 = 1 by decide, sgn_one, ZMod.val_zero]
          rw [hq1, ZMod.val_one] at ht; exact ⟨-t - 1, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (1 : ZMod 2) + 0 = 1 by decide, sgn_one, ZMod.val_one]
          rw [hq1, ZMod.val_zero] at ht; exact ⟨-t - 1, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (1 : ZMod 2) + 1 = 0 by decide, sgn_zero, ZMod.val_one]
          rw [hq1, ZMod.val_one] at ht; exact ⟨t, by simp at ht ⊢; linarith⟩
    have hw₂P : InPolytope 3 K Δ w₂ := by
      refine ⟨fun z => ?_, ?_, fun ω hω => ?_⟩
      · simp only [w₂, w₁, abs_mul, abs_sgnR, one_mul]; exact hwP.1 _
      · simp only [w₂, w₁, ← Finset.mul_sum]
        have hs1 : ∑ z : Vec 6, w (e_map (z + shift)) = ∑ z : Vec 6, w (e_map z) :=
          Equiv.sum_comp (Equiv.addRight shift) (fun z => w (e_map z))
        have hs2 : ∑ z : Vec 6, w (e_map z) = ∑ z : Vec 6, w z := Equiv.sum_comp e_map.toEquiv w
        rw [hs1, hs2, hwP.2.1, mul_zero]
      · simp only [w₂]
        rw [walshR_smul, walshR_translate, walshR_comp_linearEquiv]
        rw [abs_mul, abs_sgnR, one_mul, abs_mul, abs_sgnR, one_mul]
        have hne : (linearEquivTranspose e_map).symm ω ≠ 0 := fun h0 =>
          hω (by simpa using congrArg (linearEquivTranspose e_map) h0)
        exact hwP.2.2 _ hne
    have hw₂S : HasSign (fun z => g₂ ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2) w₂ := by
      intro z; dsimp only
      have hg₂z : g₂ ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2 = f₂ z := by
        simp only [g₂, Prod.mk.eta, (snocEquiv 5).apply_symm_apply]
      rw [hg₂z]; simp only [f₂, f₁, w₂, w₁, sgnR_add]
      have hsq := sgnR_mul_self c₀
      have hmul : sgnR (g (e_map (z + shift))) * sgnR c₀ * (sgnR c₀ * w (e_map (z + shift))) =
          sgnR (g (e_map (z + shift))) * w (e_map (z + shift)) := by
        linear_combination (sgnR (g (e_map (z + shift))) * w (e_map (z + shift))) * hsq
      rw [hmul]; exact hwS (e_map (z + shift))
    have hl2_eq : ∑ z : Vec 6, (w₂ z) ^ 2 = ∑ z : Vec 6, (w z) ^ 2 := by
      have hpt : ∀ z : Vec 6, (w₂ z) ^ 2 = (w (e_map (z + shift))) ^ 2 := fun z => by
        simp only [w₂, w₁]
        rw [mul_pow, sgnR_sq, one_mul]
      simp_rw [hpt]
      have hs1 : ∑ z : Vec 6, (w (e_map (z + shift))) ^ 2 = ∑ z : Vec 6, (w (e_map z)) ^ 2 :=
        Equiv.sum_comp (Equiv.addRight shift) (fun z => (w (e_map z)) ^ 2)
      have hs2 : ∑ z : Vec 6, (w (e_map z)) ^ 2 = ∑ z : Vec 6, (w z) ^ 2 :=
        Equiv.sum_comp e_map.toEquiv (fun z => (w z) ^ 2)
      rw [hs1, hs2]
    rw [← hl2_eq]
    exact balanced_6var_normalized_exact_parabola g₂ Q₀ hQ₀_quad hQ₀_zero hg₂_bal hg₂_props K Δ hK hΔ w₂ hw₂P hw₂S
  · -- Case 2: `∃ u, |W g u| > 12` ⇒ `|W g u| ≥ 16` (`G ≥ 8`)!
    push Not at h12
    rcases h12 with ⟨u, hu_gt⟩
    have h4u := four_dvd_W_of_balanced (by omega) g hbal u
    have hu_ge16 : 16 ≤ |W g u| := by
      rcases h4u with ⟨t, ht⟩
      rw [ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)] at hu_gt ⊢; omega
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, hbal, abs_zero] at hu_ge16; omega
    set G : ℤ := |W g u| - 8
    have hG8 : 8 ≤ G := by omega
    by_cases hΔ2K : Δ ≤ 2 * K
    · -- Subcase 2a (`0 ≤ Δ ≤ 2*K`): `signed_quadrant_l2` gives `∑(K² - w²) ≥ 8 K² - (1/2) Δ²`,
      -- hence `∑ w² ≤ 56 K² + (1/2) Δ² ≤ 56 K² + (7/8) Δ²`!
      have hsq := signed_quadrant_l2 (d := 3) (by omega) g u hu_ne G (by omega)
        (by rw [show W g 0 = 0 from hbal, abs_zero]; omega) K Δ hK hΔ hΔ2K w hwP hwS
      have hsum_K2 : ∑ _z : Vec 6, K ^ 2 = 64 * K ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]; norm_num
      rw [Finset.sum_sub_distrib, hsum_K2] at hsq
      have hGR : (8 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG8
      nlinarith [sq_nonneg K, sq_nonneg Δ]
    · -- Subcase 2b (`Δ > 2*K`): `single_freq_l1_bound` gives `‖w‖₁ ≤ 56 K + Δ`,
      -- hence `∑ w² ≤ 56 K² + K Δ ≤ 56 K² + (1/2) Δ² ≤ 56 K² + (7/8) Δ²`!
      push Not at hΔ2K
      have hl1 := single_freq_l1_bound (d := 3) g u hu_ne G (by omega) K Δ hK hΔ w hwP hwS
      have hl2 := l2_le_K_mul_l1 w K hwP.1
      have hGR : (8 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG8
      norm_num at hl1
      nlinarith
      
/-- **Corollary 1a (Unconditional Elimination of ALL Balanced Sign Patterns for `E₉` at `2n = 12`)**:
    For every balanced `g : Vec 6 → ZMod 2` and every `w ∈ 𝒫_3(8, 8)` sign-compatible with `g`,
    the deficit strictly beats the `E₉` threshold `448`: `∑ (8² - w²) ≥ 456 > 448`. -/
theorem e9_all_balanced_elimination
    (g : Vec 6 → ZMod 2) (hbal : IsBalanced g)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  have hpar := balanced_6var_exact_parabola g hbal 8 8 (by norm_num) (by norm_num) w hwP hwS
  have hsum : ∑ _z : Vec 6, (8 : ℝ) ^ 2 = 64 * 64 := by
    rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]; norm_num
  rw [Finset.sum_sub_distrib, hsum]
  linarith

end HypercubeUncertainty2
