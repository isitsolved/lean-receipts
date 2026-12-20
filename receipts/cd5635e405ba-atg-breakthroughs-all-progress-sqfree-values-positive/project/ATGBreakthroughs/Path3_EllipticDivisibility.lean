import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 3: Uniform Non-Powerfulness and Perfect Powers in Elliptic Divisibility Sequences

Complete Lean 4 formalization of Path 3:
1. **Exact Naive-Reduction Identity (`naive_reduction_at_O_iff`, `ratPoint_proj_primitive`)**:
   For ANY integral Weierstrass model `E` and ANY reduced rational point `Q = (A/B², C/B³)`,
   the projective coordinates `(A·B : C : B³)` are primitive, and at EVERY prime `p` (good or
   bad reduction!) they reduce mod `p` to `(0 : 1 : 0)` if and only if `p ∣ B`.
   Hence the exact naive truncated contact count is `N_{{O},ℚ}(Q) = log(radical Q.B)`.
2. **Effective Szpiro & Hall–Szpiro Inequalities Directly from `ATGTheoremA`
   (`weierstrass_hall_szpiro_log_from_ATG_A`, `minimal_weierstrass_szpiro_log_from_ATG_A`,
   `weierstrass_modelHeight_le_log_disc_from_ATG_A`)**:
   Using `c₄³ - c₆² = 1728 Δ`, exact prime-power radical splitting modulo `1728 Δ`, and the
   exact Weierstrass identities `48 a₄ = b₂² - c₄ - 24 a₁ a₃` and
   `1728 a₆ = b₂³ - 3 b₂ c₄ - 2 c₆ - 432 a₃²`, proves `E.modelHeight ≤ C_mod · max 1 (log |Δ|)`
   unconditionally from `ATGTheoremA` for every normalized non-singular model `E`.
3. **Fixed-Curve Effective Bound (`eds_fixed_curve_effective_bound`)**:
   Directly from `ATGTheoremC_Elliptic`, every rational point `Q ∈ E(ℚ)` with powerful
   denominator `B` satisfies `Q.projHeight ≤ 12 · C_C(1/12) · E.modelHeight`.
4. **Uniform EDS Non-Powerfulness & Perfect-Power Theorems (`eds_uniform_non_powerfulness`,
   `eds_uniform_no_perfect_powers`)**:
   Combining `ATGTheoremA`, `ATGTheoremC_Elliptic`, uniform Silverman height comparison, and
   uniform Hindry–Silverman height floor yields exact cancellation of `max 1 (log |Δ_E|)` and an
   **explicit absolute constant `N₀`** independent of both `E/ℚ` and `P ∈ E(ℚ)` such that
   `B_n` is never powerful (and never `y^m`, `m ≥ 2`) for any `n > N₀`.
-/

open scoped BigOperators

namespace ATGBreakthroughs.Path3

/-! ## Step 1: Exact Naive-Reduction Identity at `O = (0 : 1 : 0)` -/

/-- The projective triple `(A·B, C, B³)` of a reduced rational point `Q = (A/B², C/B³)`
is primitive (has global `gcd = 1`). -/
theorem ratPoint_proj_primitive {E : WeierstrassModel} (Q : E.RatPoint) :
    Nat.gcd (Q.A * (Q.B : ℤ)).natAbs (Nat.gcd Q.C.natAbs (Q.B ^ 3)) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hdvd_right : p ∣ Nat.gcd Q.C.natAbs (Q.B ^ 3) := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
  have hpC : p ∣ Q.C.natAbs := dvd_trans hdvd_right (Nat.gcd_dvd_left _ _)
  have hpB3 : p ∣ Q.B ^ 3 := dvd_trans hdvd_right (Nat.gcd_dvd_right _ _)
  have hpB : p ∣ Q.B := hp.dvd_of_dvd_pow hpB3
  have hp1 : p ∣ 1 := Q.cop_CB ▸ Nat.dvd_gcd hpC hpB
  exact hp.not_dvd_one hp1

/-- **Lemma 3.1 (Exact Naive-Reduction Identity at ALL Primes, Good or Bad)**:
For any integral Weierstrass model `E`, any reduced rational point `Q = (A/B², C/B³)`,
and any prime `p`, the primitive projective coordinates `(A·B : C : B³)` reduce mod `p`
to `(0 : 1 : 0)` (i.e. `p ∣ |A·B| ∧ p ∣ B³ ∧ ¬ p ∣ |C|`) if and only if `p ∣ B`. -/
theorem naive_reduction_at_O_iff {E : WeierstrassModel} (Q : E.RatPoint) {p : ℕ} (hp : p.Prime) :
    (p ∣ (Q.A * (Q.B : ℤ)).natAbs ∧ p ∣ Q.B ^ 3 ∧ ¬ p ∣ Q.C.natAbs) ↔ p ∣ Q.B := by
  constructor
  · rintro ⟨_, hpB3, _⟩
    exact hp.dvd_of_dvd_pow hpB3
  · intro hpB
    refine ⟨?_, dvd_trans hpB (dvd_pow_self Q.B (by norm_num : 3 ≠ 0)), ?_⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_right hpB Q.A.natAbs
    · intro hpC
      have hp1 : p ∣ 1 := Q.cop_CB ▸ Nat.dvd_gcd hpC hpB
      exact hp.not_dvd_one hp1

/-- Projective height dominates `3 · log B`. -/
lemma projHeight_ge_three_log_B {E : WeierstrassModel} (Q : E.RatPoint) :
    3 * Real.log (Q.B : ℝ) ≤ Q.projHeight := by
  unfold WeierstrassModel.RatPoint.projHeight
  have hBpos : (0 : ℝ) < (Q.B : ℝ) := Nat.cast_pos.mpr (by have := Q.B_pos; omega)
  have hle : (Q.B : ℝ) ^ 3 ≤
      max ((Q.A * (Q.B : ℤ)).natAbs : ℝ) (max (Q.C.natAbs : ℝ) ((Q.B : ℝ) ^ 3)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog := Real.log_le_log (pow_pos hBpos 3) hle
  rwa [Real.log_pow] at hlog

/-- If `Q.B` is powerful, then `log(radical Q.B) ≤ (1 / 6) · Q.projHeight`. -/
lemma log_radical_le_sixth_projHeight {E : WeierstrassModel} (Q : E.RatPoint)
    (hpow : IsPowerful Q.B) :
    Real.log (radical Q.B : ℝ) ≤ (1 / 6 : ℝ) * Q.projHeight := by
  have hsq : ((radical Q.B : ℝ) ^ 2) ≤ (Q.B : ℝ) := by
    exact_mod_cast radical_sq_le_of_powerful hpow
  have hrad_pos : (0 : ℝ) < (radical Q.B : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hlog := Real.log_le_log (pow_pos hrad_pos 2) hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hproj := projHeight_ge_three_log_B Q
  linarith

/-! ## Step 2: Fixed-Curve Effective Bound Directly from `ATGTheoremC_Elliptic` -/

/-- **Theorem 3.2 (Fixed-Curve Effective Bound for Powerful EDS Denominators)**:
Conditional on `ATGTheoremC_Elliptic` alone, for any non-singular integral Weierstrass
model `E` and any reduced rational point `Q ∈ E(ℚ)` with powerful denominator `Q.B`,
`Q.projHeight ≤ 12 · C_C(1/12) · E.modelHeight`. -/
theorem eds_fixed_curve_effective_bound (hC : ATGTheoremC_Elliptic)
    {E : WeierstrassModel} (hdisc : E.disc ≠ 0) {Q : E.RatPoint} (hpow : IsPowerful Q.B) :
    Q.projHeight ≤ 12 * hC.C (1 / 12) * E.modelHeight := by
  have hthmC := hC.bound (1 / 12) (by norm_num) E hdisc Q
  have hrad := log_radical_le_sixth_projHeight Q hpow
  linarith

/-- **Corollary 3.2b (Fixed-Curve Northcott Finiteness of Powerful Points on `E(ℚ)`)**:
Conditional **ONLY** on `ATGTheoremC_Elliptic`, for every non-singular integral Weierstrass
model `E`, the set of reduced rational points `Q ∈ E(ℚ)` with powerful denominator `Q.B`
is **finite** (`Set.Finite`). -/
theorem eds_fixed_curve_powerful_finite (hC : ATGTheoremC_Elliptic)
    {E : WeierstrassModel} (hdisc : E.disc ≠ 0) :
    {Q : E.RatPoint | IsPowerful Q.B}.Finite := by
  let emb : E.RatPoint → ℤ × ℕ × ℤ := fun Q => (Q.A, Q.B, Q.C)
  have hinj : Function.Injective emb := by
    intro Q₁ Q₂ h
    cases Q₁; cases Q₂
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  set H₀ : ℝ := 12 * hC.C (1 / 12) * E.modelHeight
  set M : ℕ := max 1 ⌈Real.exp H₀⌉₊
  have hM_ge : Real.exp H₀ ≤ (M : ℝ) := by
    have h1 : Real.exp H₀ ≤ (⌈Real.exp H₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp H₀⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have hsub : emb '' {Q : E.RatPoint | IsPowerful Q.B} ⊆
      ↑((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
        (Finset.Icc 1 M ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
    rintro _ ⟨Q, hpow, rfl⟩
    have hH := eds_fixed_curve_effective_bound hC hdisc hpow
    have hB1 : 1 ≤ Q.B := Q.B_pos
    have harg_pos : (0 : ℝ) <
        max ((Q.A * (Q.B : ℤ)).natAbs : ℝ) (max (Q.C.natAbs : ℝ) ((Q.B : ℝ) ^ 3)) := by
      have h1 : (1 : ℝ) ≤ (Q.B : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hB1)
      have h2 : (Q.B : ℝ) ^ 3 ≤
          max ((Q.A * (Q.B : ℤ)).natAbs : ℝ) (max (Q.C.natAbs : ℝ) ((Q.B : ℝ) ^ 3)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hmax_le :
        max ((Q.A * (Q.B : ℤ)).natAbs : ℝ) (max (Q.C.natAbs : ℝ) ((Q.B : ℝ) ^ 3)) ≤ (M : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hH
      unfold WeierstrassModel.RatPoint.projHeight at hexp
      rw [Real.exp_log harg_pos] at hexp
      exact le_trans hexp hM_ge
    have hAB_le : (Q.A * (Q.B : ℤ)).natAbs ≤ M := by
      exact_mod_cast le_trans (le_max_left _ _) hmax_le
    have hA_le : Q.A.natAbs ≤ M := by
      have h1 : Q.A.natAbs ≤ Q.A.natAbs * Q.B := Nat.le_mul_of_pos_right _ hB1
      have h2 : Q.A.natAbs * Q.B = (Q.A * (Q.B : ℤ)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hC_le : Q.C.natAbs ≤ M := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax_le
    have hB3_le : Q.B ^ 3 ≤ M := by
      have h1 : ((Q.B ^ 3 : ℕ) : ℝ) ≤ (M : ℝ) := by
        simpa using le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax_le
      exact_mod_cast h1
    have hB_le : Q.B ≤ M := by
      have h1 : Q.B ≤ Q.B ^ 3 := Nat.le_self_pow (by norm_num) Q.B
      omega
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, emb]
    exact ⟨⟨by omega, by omega⟩, ⟨hB1, hB_le⟩, ⟨by omega, by omega⟩⟩
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj.injOn

/-- **Corollary 3.2c (Fixed-Curve Finiteness of Perfect-Power Denominators on `E(ℚ)`)**:
Conditional **ONLY** on `ATGTheoremC_Elliptic`, for every non-singular integral Weierstrass
model `E`, only finitely many reduced rational points `Q ∈ E(ℚ)` have denominator `Q.B = y^m`
for some `y : ℕ` and `m ≥ 2`. -/
theorem eds_fixed_curve_perfect_powers_finite (hC : ATGTheoremC_Elliptic)
    {E : WeierstrassModel} (hdisc : E.disc ≠ 0) :
    {Q : E.RatPoint | ∃ (y m : ℕ), 2 ≤ m ∧ Q.B = y ^ m}.Finite := by
  refine (eds_fixed_curve_powerful_finite hC hdisc).subset ?_
  rintro Q ⟨y, m, hm, heq⟩
  have hBpos : 0 < Q.B := Q.B_pos
  refine ⟨hBpos, fun p hp hdvd => ?_⟩
  rw [heq] at hdvd ⊢
  have hpy : p ∣ y := hp.dvd_of_dvd_pow hdvd
  exact dvd_trans (pow_dvd_pow_of_dvd hpy 2) (pow_dvd_pow y hm)

/-! ## Step 3: Szpiro, Hall–Szpiro, and Model-Height Bounds Directly from `ATGTheoremA` -/

/-- Exact radical of 1728 is 6 (`1728 = 2⁶ · 3³`). -/
lemma radical_1728_le : radical 1728 ≤ 6 := by
  have h1728 : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h1728]
  calc
    radical (2 ^ 6 * 3 ^ 3)
        ≤ radical (2 ^ 6) * radical (3 ^ 3) := radical_mul_le _ _
    _ = 2 * 3 := by
        unfold radical
        rw [Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
          Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
          Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
        simp
    _ = 6 := by norm_num

/-- Auxiliary: if `x, y, z : ℤ` are nonzero with `x - y = z`, then one of their
absolute values equals the sum of the other two. -/
lemma natAbs_trichotomy_of_sub {x y z : ℤ} (h : x - y = z) :
    x.natAbs + y.natAbs = z.natAbs ∨
    x.natAbs + z.natAbs = y.natAbs ∨
    y.natAbs + z.natAbs = x.natAbs := by
  omega

/-- Auxiliary: applying `ATGTheoremA` symmetrically to any coprime positive triple
`(a, b, d)` where one is the sum of the other two bounds `max a (max b d)`. -/
lemma abc_bound_symm (hA : ATGTheoremA) {ε : ℝ} (hε : 0 < ε) {a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hcop : Nat.Coprime a b)
    (hsum : a + b = d ∨ a + d = b ∨ b + d = a) :
    ((max a (max b d) : ℕ) : ℝ) ≤ hA.K ε * (radical (a * b * d) : ℝ) ^ (1 + ε) := by
  rcases hsum with h1 | h2 | h3
  · have hmax : max a (max b d) = d := by omega
    rw [hmax]
    exact hA.bound ε hε a b d ha hb h1 hcop
  · have hmax : max a (max b d) = b := by omega
    rw [hmax]
    have hcop_ad : Nat.Coprime a d := by
      have : Nat.Coprime a (a + d) := h2 ▸ hcop
      exact (Nat.coprime_self_add_right).mp this
    have hbound := hA.bound ε hε a d b ha hd h2 hcop_ad
    have hmul : a * d * b = a * b * d := by ring
    rwa [hmul] at hbound
  · have hmax : max a (max b d) = a := by omega
    rw [hmax]
    have hcop_bd : Nat.Coprime b d := by
      have : Nat.Coprime b (b + d) := h3 ▸ hcop.symm
      exact (Nat.coprime_self_add_right).mp this
    have hbound := hA.bound ε hε b d a hb hd h3 hcop_bd
    have hmul : b * d * a = a * b * d := by ring
    rwa [hmul] at hbound

/-- Core reduced-triple Szpiro bound from `ATGTheoremA` at `ε = 1/12`:
For any `E` with `c₄ ≠ 0`, `c₆ ≠ 0`, `Δ ≠ 0`, letting `g = gcd(|c₄|³, |c₆|²)`,
`a' = |c₄|³/g`, `b' = |c₆|²/g`, `d' = 1728|Δ|/g`, and `M' = max a' (max b' d')`:
`log M' ≤ (72/7) · log(max 1 (K (1/12))) + (78/7) · log(6 · radical |Δ|)`. -/
lemma reduced_weierstrass_abc_log_bound (hA : ATGTheoremA) {E : WeierstrassModel}
    (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) (hdisc : E.disc ≠ 0) :
    let A := E.c₄.natAbs ^ 3
    let B := E.c₆.natAbs ^ 2
    let D := 1728 * E.disc.natAbs
    let g := Nat.gcd A B
    let M' := max (A / g) (max (B / g) (D / g))
    Real.log (M' : ℝ) ≤
      (72 / 7 : ℝ) * Real.log (max 1 (hA.K (1 / 12))) +
        (78 / 7 : ℝ) * Real.log (6 * (radical E.disc.natAbs : ℝ)) := by
  intro A B D g M'
  have hA_pos : 0 < A := pow_pos (Int.natAbs_pos.mpr hc4) 3
  have hB_pos : 0 < B := pow_pos (Int.natAbs_pos.mpr hc6) 2
  have hD_pos : 0 < D := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hdisc)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have hgD : g ∣ D := by
    have hgA_Z : (g : ℤ) ∣ E.c₄ ^ 3 := by
      have h1 : (g : ℤ) ∣ (E.c₄.natAbs ^ 3 : ℕ) := Int.natCast_dvd_natCast.mpr hgA
      have h2 : ((E.c₄.natAbs ^ 3 : ℕ) : ℤ) = (E.c₄ ^ 3).natAbs := by
        simp [Int.natAbs_pow]
      rw [h2] at h1
      exact Int.dvd_natAbs.mp h1
    have hgB_Z : (g : ℤ) ∣ E.c₆ ^ 2 := by
      have h1 : (g : ℤ) ∣ (E.c₆.natAbs ^ 2 : ℕ) := Int.natCast_dvd_natCast.mpr hgB
      have h2 : ((E.c₆.natAbs ^ 2 : ℕ) : ℤ) = (E.c₆ ^ 2).natAbs := by
        simp [Int.natAbs_pow]
      rw [h2] at h1
      exact Int.dvd_natAbs.mp h1
    have hg_sub : (g : ℤ) ∣ 1728 * E.disc := by
      rw [← E.c4_cube_sub_c6_sq]
      exact dvd_sub hgA_Z hgB_Z
    have hg_abs : (g : ℤ) ∣ ((1728 * E.disc).natAbs : ℤ) := Int.dvd_natAbs.mpr hg_sub
    have hD_eq : (1728 * E.disc).natAbs = D := by
      simp [D, Int.natAbs_mul]
    rw [hD_eq] at hg_abs
    exact Int.natCast_dvd_natCast.mp hg_abs
  set a' := A / g
  set b' := B / g
  set d' := D / g
  have ha'_eq : g * a' = A := Nat.mul_div_cancel' hgA
  have hb'_eq : g * b' = B := Nat.mul_div_cancel' hgB
  have hd'_eq : g * d' = D := Nat.mul_div_cancel' hgD
  have ha'_pos : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h0 | hpos
    · rw [h0, mul_zero] at ha'_eq; omega
    · exact hpos
  have hb'_pos : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h0 | hpos
    · rw [h0, mul_zero] at hb'_eq; omega
    · exact hpos
  have hd'_pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h0 | hpos
    · rw [h0, mul_zero] at hd'_eq; omega
    · exact hpos
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hsum_big : A + B = D ∨ A + D = B ∨ B + D = A := by
    have htri := natAbs_trichotomy_of_sub E.c4_cube_sub_c6_sq
    simpa [A, B, D, Int.natAbs_pow, Int.natAbs_mul] using htri
  have hsum : a' + b' = d' ∨ a' + d' = b' ∨ b' + d' = a' := by
    rcases hsum_big with h1 | h2 | h3
    · left
      have : g * (a' + b') = g * d' := by rw [mul_add, ha'_eq, hb'_eq, hd'_eq, h1]
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    · right; left
      have : g * (a' + d') = g * b' := by rw [mul_add, ha'_eq, hb'_eq, hd'_eq, h2]
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    · right; right
      have : g * (b' + d') = g * a' := by rw [mul_add, ha'_eq, hb'_eq, hd'_eq, h3]
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
  -- Exact prime-power radical split: rad(a'·b'·d')^6 ≤ (6 · rad|Δ|)^6 · (a')^2 · (b')^3
  set S_D := D.primeFactors
  set S_a := a'.primeFactors \ S_D
  set S_b := b'.primeFactors \ S_D
  have hrad_split : radical (a' * b' * d') ≤ S_D.prod id * S_a.prod id * S_b.prod id := by
    have hsub : (a' * b' * d').primeFactors ⊆ S_D ∪ (S_a ∪ S_b) := by
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hp_prime : p.Prime := hp'.1
      have hp_dvd : p ∣ a' * b' * d' := hp'.2.1
      by_cases hpD : p ∈ S_D
      · exact Finset.mem_union_left _ hpD
      · refine Finset.mem_union_right _ ?_
        rcases hp_prime.dvd_mul.mp hp_dvd with hab | hpd'
        · rcases hp_prime.dvd_mul.mp hab with hpa' | hpb'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpa', ha'_pos.ne'⟩, hpD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpb', hb'_pos.ne'⟩, hpD⟩)
        · exfalso
          apply hpD
          exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpd' ⟨g, by rw [mul_comm, hd'_eq]⟩, hD_pos.ne'⟩
    have hprod_le_union : ∀ (s t : Finset ℕ),
        (∀ x ∈ s, 1 ≤ x) → (∀ x ∈ t, 1 ≤ x) →
        (s ∪ t).prod id ≤ s.prod id * t.prod id := by
      intro s t hs ht
      have heq := Finset.prod_union_inter (s₁ := s) (s₂ := t) (f := id)
      have hpos : 0 < (s ∩ t).prod id :=
        Finset.prod_pos fun x hx => hs x (Finset.mem_of_mem_inter_left hx)
      calc (s ∪ t).prod id
          ≤ (s ∪ t).prod id * (s ∩ t).prod id := Nat.le_mul_of_pos_right _ hpos
        _ = s.prod id * t.prod id := heq
    have hpos_SD : ∀ x ∈ S_D, 1 ≤ x := fun x hx => (Nat.prime_of_mem_primeFactors hx).pos
    have hpos_Sa : ∀ x ∈ S_a, 1 ≤ x := fun x hx =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1).pos
    have hpos_Sb : ∀ x ∈ S_b, 1 ≤ x := fun x hx =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1).pos
    have hpos_Sab : ∀ x ∈ S_a ∪ S_b, 1 ≤ x := fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hpos_Sa x h1
      · exact hpos_Sb x h2
    have hpos_all : ∀ x ∈ S_D ∪ (S_a ∪ S_b), 1 ≤ x := fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hpos_SD x h1
      · exact hpos_Sab x h2
    have hle1 : (a' * b' * d').primeFactors.prod id ≤ (S_D ∪ (S_a ∪ S_b)).prod id := by
      have hdvd : (a' * b' * d').primeFactors.prod id ∣ (S_D ∪ (S_a ∪ S_b)).prod id :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      exact Nat.le_of_dvd (Finset.prod_pos hpos_all) hdvd
    calc
      radical (a' * b' * d')
          ≤ (S_D ∪ (S_a ∪ S_b)).prod id := hle1
      _ ≤ S_D.prod id * (S_a ∪ S_b).prod id := hprod_le_union S_D (S_a ∪ S_b) hpos_SD hpos_Sab
      _ ≤ S_D.prod id * (S_a.prod id * S_b.prod id) :=
          Nat.mul_le_mul_left _ (hprod_le_union S_a S_b hpos_Sa hpos_Sb)
      _ = S_D.prod id * S_a.prod id * S_b.prod id := by ring
  have hSD_le : S_D.prod id ≤ 6 * radical E.disc.natAbs := by
    have h1 : radical D ≤ radical 1728 * radical E.disc.natAbs := radical_mul_le 1728 E.disc.natAbs
    exact le_trans h1 (Nat.mul_le_mul_right _ radical_1728_le)
  have hSa_cube : (S_a.prod id) ^ 3 ≤ a' := by
    have hdvd : (S_a.prod id) ^ 3 ∣ a' := by
      refine finset_prod_pow_dvd_of_prime ?_ ?_
      · intro p hp
        exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      · intro p hp
        have hp_mem := (Finset.mem_sdiff.mp hp).1
        have hp_notD := (Finset.mem_sdiff.mp hp).2
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hpa' : p ∣ a' := Nat.dvd_of_mem_primeFactors hp_mem
        have hnot_g : ¬ p ∣ g := fun hpg =>
          hp_notD (Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpg hgD, hD_pos.ne'⟩)
        have hpc4 : p ∣ E.c₄.natAbs :=
          hp_prime.dvd_of_dvd_pow (dvd_trans hpa' ⟨g, by rw [mul_comm, ha'_eq]⟩)
        have hp3_A : p ^ 3 ∣ g * a' := by
          rw [ha'_eq]
          exact pow_dvd_pow_of_dvd hpc4 3
        have hcop3 : Nat.Coprime (p ^ 3) g :=
          (hp_prime.coprime_iff_not_dvd.mpr hnot_g).pow_left 3
        exact hcop3.dvd_of_dvd_mul_left hp3_A
    exact Nat.le_of_dvd ha'_pos hdvd
  have hSb_sq : (S_b.prod id) ^ 2 ≤ b' := by
    have hdvd : (S_b.prod id) ^ 2 ∣ b' := by
      refine finset_prod_pow_dvd_of_prime ?_ ?_
      · intro p hp
        exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      · intro p hp
        have hp_mem := (Finset.mem_sdiff.mp hp).1
        have hp_notD := (Finset.mem_sdiff.mp hp).2
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hpb' : p ∣ b' := Nat.dvd_of_mem_primeFactors hp_mem
        have hnot_g : ¬ p ∣ g := fun hpg =>
          hp_notD (Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpg hgD, hD_pos.ne'⟩)
        have hpc6 : p ∣ E.c₆.natAbs :=
          hp_prime.dvd_of_dvd_pow (dvd_trans hpb' ⟨g, by rw [mul_comm, hb'_eq]⟩)
        have hp2_B : p ^ 2 ∣ g * b' := by
          rw [hb'_eq]
          exact pow_dvd_pow_of_dvd hpc6 2
        have hcop2 : Nat.Coprime (p ^ 2) g :=
          (hp_prime.coprime_iff_not_dvd.mpr hnot_g).pow_left 2
        exact hcop2.dvd_of_dvd_mul_left hp2_B
    exact Nat.le_of_dvd hb'_pos hdvd
  have ha'_le_M' : a' ≤ M' := le_max_left _ _
  have hb'_le_M' : b' ≤ M' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM'_pos : 0 < M' := lt_of_lt_of_le ha'_pos ha'_le_M'
  have hrad6 : (radical (a' * b' * d')) ^ 6 ≤ (6 * radical E.disc.natAbs) ^ 6 * M' ^ 5 := by
    have h1 : (radical (a' * b' * d')) ^ 6 ≤ (S_D.prod id) ^ 6 * (S_a.prod id) ^ 6 * (S_b.prod id) ^ 6 := by
      have := Nat.pow_le_pow_left hrad_split 6
      simpa only [mul_pow] using this
    have hSa6 : (S_a.prod id) ^ 6 ≤ M' ^ 2 := by
      have : ((S_a.prod id) ^ 3) ^ 2 ≤ M' ^ 2 := Nat.pow_le_pow_left (le_trans hSa_cube ha'_le_M') 2
      simpa only [← pow_mul] using this
    have hSb6 : (S_b.prod id) ^ 6 ≤ M' ^ 3 := by
      have : ((S_b.prod id) ^ 2) ^ 3 ≤ M' ^ 3 := Nat.pow_le_pow_left (le_trans hSb_sq hb'_le_M') 3
      simpa only [← pow_mul] using this
    calc
      (radical (a' * b' * d')) ^ 6
          ≤ (S_D.prod id) ^ 6 * (S_a.prod id) ^ 6 * (S_b.prod id) ^ 6 := h1
      _ ≤ (6 * radical E.disc.natAbs) ^ 6 * M' ^ 2 * M' ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hSD_le 6) hSa6) hSb6
      _ = (6 * radical E.disc.natAbs) ^ 6 * M' ^ 5 := by ring
  -- Combine log of hrad6 with log of ATGTheoremA at ε = 1/12
  have habc := abc_bound_symm hA (show (0 : ℝ) < 1 / 12 by norm_num) ha'_pos hb'_pos hd'_pos hcop hsum
  have hK_le : hA.K (1 / 12) ≤ max 1 (hA.K (1 / 12)) := le_max_right 1 _
  have hK_pos : 0 < max 1 (hA.K (1 / 12)) := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hR_pos : (0 : ℝ) < (radical (a' * b' * d') : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hM'_posR : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
  have h6rad_pos : (0 : ℝ) < 6 * (radical E.disc.natAbs : ℝ) := by
    have : (0 : ℝ) < (radical E.disc.natAbs : ℝ) := Nat.cast_pos.mpr (radical_pos _)
    positivity
  have habc' : (M' : ℝ) ≤ max 1 (hA.K (1 / 12)) * (radical (a' * b' * d') : ℝ) ^ (13 / 12 : ℝ) := by
    have h13 : (1 : ℝ) + 1 / 12 = 13 / 12 := by norm_num
    rw [h13] at habc
    have hMcast : (M' : ℝ) = ((max a' (max b' d') : ℕ) : ℝ) := rfl
    rw [hMcast]
    exact le_trans habc (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hR_pos.le _))
  have hlog_abc : Real.log (M' : ℝ) ≤
      Real.log (max 1 (hA.K (1 / 12))) + (13 / 12 : ℝ) * Real.log (radical (a' * b' * d') : ℝ) := by
    have h := Real.log_le_log hM'_posR habc'
    rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hR_pos _).ne',
      Real.log_rpow hR_pos] at h
    exact h
  have hlog_rad : 6 * Real.log (radical (a' * b' * d') : ℝ) ≤
      6 * Real.log (6 * (radical E.disc.natAbs : ℝ)) + 5 * Real.log (M' : ℝ) := by
    have hreal : ((radical (a' * b' * d') : ℝ) ^ 6) ≤
        (6 * (radical E.disc.natAbs : ℝ)) ^ 6 * (M' : ℝ) ^ 5 := by
      exact_mod_cast hrad6
    have h := Real.log_le_log (pow_pos hR_pos 6) hreal
    rw [Real.log_pow, Real.log_mul (pow_pos h6rad_pos 6).ne' (pow_pos hM'_posR 5).ne',
      Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  linarith

/-- **Lemma 3.3 (Effective Szpiro Inequality from `ATGTheoremA` for Minimal Models)**:
If `E` is minimal so that `g = gcd(|c₄|³, |c₆|²) ≤ C_min · (radical |Δ_E|)^10`, then
`ATGTheoremA` implies `log |Δ_E| ≤ (72/7) log(max 1 K) + (78/7) log 6 + log C_min + (148/7) log(radical |Δ_E|)`. -/
theorem minimal_weierstrass_szpiro_log_from_ATG_A (hA : ATGTheoremA) {E : WeierstrassModel}
    (hc4 : E.c₄ ≠ 0) (hc6 : E.c₆ ≠ 0) (hdisc : E.disc ≠ 0)
    {C_min : ℝ} (hC_min : 0 < C_min)
    (hmin : (Nat.gcd (E.c₄.natAbs ^ 3) (E.c₆.natAbs ^ 2) : ℝ) ≤
      C_min * (radical E.disc.natAbs : ℝ) ^ 10) :
    Real.log (E.disc.natAbs : ℝ) ≤
      (72 / 7 : ℝ) * Real.log (max 1 (hA.K (1 / 12))) +
        (78 / 7 : ℝ) * Real.log 6 + Real.log C_min +
        (148 / 7 : ℝ) * Real.log (radical E.disc.natAbs : ℝ) := by
  set A := E.c₄.natAbs ^ 3
  set B := E.c₆.natAbs ^ 2
  set D := 1728 * E.disc.natAbs
  set g := Nat.gcd A B
  set M' := max (A / g) (max (B / g) (D / g))
  have hred := reduced_weierstrass_abc_log_bound hA hc4 hc6 hdisc
  have hdisc_pos : (0 : ℝ) < (E.disc.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdisc)
  have hg_pos_nat : 0 < g := Nat.gcd_pos_of_pos_left B (pow_pos (Int.natAbs_pos.mpr hc4) 3)
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos_nat
  have hgD : g ∣ D := by
    have hgA_Z : (g : ℤ) ∣ E.c₄ ^ 3 := by
      have h1 : (g : ℤ) ∣ (A : ℕ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left A B)
      have h2 : ((A : ℕ) : ℤ) = (E.c₄ ^ 3).natAbs := by simp [A, Int.natAbs_pow]
      rw [h2] at h1; exact Int.dvd_natAbs.mp h1
    have hgB_Z : (g : ℤ) ∣ E.c₆ ^ 2 := by
      have h1 : (g : ℤ) ∣ (B : ℕ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A B)
      have h2 : ((B : ℕ) : ℤ) = (E.c₆ ^ 2).natAbs := by simp [B, Int.natAbs_pow]
      rw [h2] at h1; exact Int.dvd_natAbs.mp h1
    have hg_sub : (g : ℤ) ∣ 1728 * E.disc := by rw [← E.c4_cube_sub_c6_sq]; exact dvd_sub hgA_Z hgB_Z
    have hD_eq : (1728 * E.disc).natAbs = D := by simp [D, Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (hD_eq ▸ Int.dvd_natAbs.mpr hg_sub)
  have hdisc_le_gM' : (E.disc.natAbs : ℝ) ≤ (g : ℝ) * (M' : ℝ) := by
    have hnat : E.disc.natAbs ≤ g * M' := by
      have h1 : E.disc.natAbs ≤ D := Nat.le_mul_of_pos_left _ (by norm_num)
      have h2 : D = g * (D / g) := (Nat.mul_div_cancel' hgD).symm
      have h3 : D / g ≤ M' := le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans h1 (h2 ▸ Nat.mul_le_mul_left g h3)
    exact_mod_cast hnat
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by
    have : 0 < g * M' := lt_of_lt_of_le (Int.natAbs_pos.mpr hdisc) (by exact_mod_cast hdisc_le_gM')
    have : 0 < M' := Nat.pos_of_mul_pos_left this
    exact Nat.cast_pos.mpr this
  have hrad_pos : (0 : ℝ) < (radical E.disc.natAbs : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hlog_disc : Real.log (E.disc.natAbs : ℝ) ≤ Real.log (g : ℝ) + Real.log (M' : ℝ) := by
    have h := Real.log_le_log hdisc_pos hdisc_le_gM'
    rwa [Real.log_mul hg_pos.ne' hM'_pos.ne'] at h
  have hlog_g : Real.log (g : ℝ) ≤ Real.log C_min + 10 * Real.log (radical E.disc.natAbs : ℝ) := by
    have h := Real.log_le_log hg_pos hmin
    rw [Real.log_mul hC_min.ne' (pow_pos hrad_pos 10).ne', Real.log_pow] at h
    push_cast at h
    exact h
  have hlog6 : Real.log (6 * (radical E.disc.natAbs : ℝ)) =
      Real.log 6 + Real.log (radical E.disc.natAbs : ℝ) :=
    Real.log_mul (by norm_num) hrad_pos.ne'
  rw [hlog6] at hred
  linarith

/-- **Lemma 3.4 (Unconditional Hall–Szpiro Inequality from `ATGTheoremA` for ALL Models)**:
For EVERY non-singular `WeierstrassModel` `E` (including `c₄ = 0` and `c₆ = 0`),
`log max(|c₄|³, |c₆|²) ≤ (72/7) log(max 1 (K(1/12))) + (78/7) log 6 + log 1728 + (85/7) log |Δ_E|`. -/
theorem weierstrass_hall_szpiro_log_from_ATG_A (hA : ATGTheoremA) {E : WeierstrassModel}
    (hdisc : E.disc ≠ 0) :
    Real.log (max (E.c₄.natAbs ^ 3 : ℝ) (E.c₆.natAbs ^ 2 : ℝ)) ≤
      (72 / 7 : ℝ) * Real.log (max 1 (hA.K (1 / 12))) +
        (78 / 7 : ℝ) * Real.log 6 + Real.log 1728 +
        (85 / 7 : ℝ) * Real.log (E.disc.natAbs : ℝ) := by
  have hdisc_pos_nat : 0 < E.disc.natAbs := Int.natAbs_pos.mpr hdisc
  have hdisc_ge1 : (1 : ℝ) ≤ (E.disc.natAbs : ℝ) := by exact_mod_cast hdisc_pos_nat
  have hdisc_pos : (0 : ℝ) < (E.disc.natAbs : ℝ) := by linarith
  have hlog_disc_nonneg : 0 ≤ Real.log (E.disc.natAbs : ℝ) := Real.log_nonneg hdisc_ge1
  have hlogK_nonneg : 0 ≤ Real.log (max 1 (hA.K (1 / 12))) := Real.log_nonneg (le_max_left 1 _)
  have hlog6_nonneg : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  by_cases hc4 : E.c₄ = 0
  · have heq : E.c₆.natAbs ^ 2 = 1728 * E.disc.natAbs := by
      have h := congrArg Int.natAbs E.c4_cube_sub_c6_sq
      rw [hc4] at h
      simpa [Int.natAbs_pow, Int.natAbs_mul] using h
    have hmax_eq : max ((E.c₄.natAbs : ℝ) ^ 3) ((E.c₆.natAbs : ℝ) ^ 2) =
        1728 * (E.disc.natAbs : ℝ) := by
      have hc4_0 : (E.c₄.natAbs : ℝ) ^ 3 = 0 := by simp [hc4]
      have hc6_eq : (E.c₆.natAbs : ℝ) ^ 2 = 1728 * (E.disc.natAbs : ℝ) := by exact_mod_cast heq
      rw [hc4_0, hc6_eq, max_eq_right (by positivity)]
    rw [hmax_eq, Real.log_mul (by norm_num) hdisc_pos.ne']
    linarith
  · by_cases hc6 : E.c₆ = 0
    · have heq : E.c₄.natAbs ^ 3 = 1728 * E.disc.natAbs := by
        have h := congrArg Int.natAbs E.c4_cube_sub_c6_sq
        rw [hc6] at h
        simpa [Int.natAbs_pow, Int.natAbs_mul] using h
      have hmax_eq : max ((E.c₄.natAbs : ℝ) ^ 3) ((E.c₆.natAbs : ℝ) ^ 2) =
          1728 * (E.disc.natAbs : ℝ) := by
        have hc6_0 : (E.c₆.natAbs : ℝ) ^ 2 = 0 := by simp [hc6]
        have hc4_eq : (E.c₄.natAbs : ℝ) ^ 3 = 1728 * (E.disc.natAbs : ℝ) := by exact_mod_cast heq
        rw [hc6_0, hc4_eq, max_eq_left (by positivity)]
      rw [hmax_eq, Real.log_mul (by norm_num) hdisc_pos.ne']
      linarith
    · set A := E.c₄.natAbs ^ 3
      set B := E.c₆.natAbs ^ 2
      set D := 1728 * E.disc.natAbs
      set g := Nat.gcd A B
      set M' := max (A / g) (max (B / g) (D / g))
      have hred := reduced_weierstrass_abc_log_bound hA hc4 hc6 hdisc
      have hg_pos_nat : 0 < g := Nat.gcd_pos_of_pos_left B (pow_pos (Int.natAbs_pos.mpr hc4) 3)
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos_nat
      have hgD : g ∣ D := by
        have hgA_Z : (g : ℤ) ∣ E.c₄ ^ 3 := by
          have h1 : (g : ℤ) ∣ (A : ℕ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left A B)
          have h2 : ((A : ℕ) : ℤ) = (E.c₄ ^ 3).natAbs := by simp [A, Int.natAbs_pow]
          rw [h2] at h1; exact Int.dvd_natAbs.mp h1
        have hgB_Z : (g : ℤ) ∣ E.c₆ ^ 2 := by
          have h1 : (g : ℤ) ∣ (B : ℕ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A B)
          have h2 : ((B : ℕ) : ℤ) = (E.c₆ ^ 2).natAbs := by simp [B, Int.natAbs_pow]
          rw [h2] at h1; exact Int.dvd_natAbs.mp h1
        have hg_sub : (g : ℤ) ∣ 1728 * E.disc := by rw [← E.c4_cube_sub_c6_sq]; exact dvd_sub hgA_Z hgB_Z
        have hD_eq : (1728 * E.disc).natAbs = D := by simp [D, Int.natAbs_mul]
        exact Int.natCast_dvd_natCast.mp (hD_eq ▸ Int.dvd_natAbs.mpr hg_sub)
      have hg_le_D : (g : ℝ) ≤ 1728 * (E.disc.natAbs : ℝ) := by
        have : g ≤ D := Nat.le_of_dvd (Nat.mul_pos (by norm_num) hdisc_pos_nat) hgD
        exact_mod_cast this
      have hmax_le : max (E.c₄.natAbs ^ 3 : ℝ) (E.c₆.natAbs ^ 2 : ℝ) ≤ (g : ℝ) * (M' : ℝ) := by
        have hA_le : A ≤ g * M' := by
          have h1 : A = g * (A / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)).symm
          have h2 : A / g ≤ M' := le_max_left _ _
          exact h1 ▸ Nat.mul_le_mul_left g h2
        have hB_le : B ≤ g * M' := by
          have h1 : B = g * (B / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)).symm
          have h2 : B / g ≤ M' := le_trans (le_max_left _ _) (le_max_right _ _)
          exact h1 ▸ Nat.mul_le_mul_left g h2
        exact max_le (by exact_mod_cast hA_le) (by exact_mod_cast hB_le)
      have hmax_pos : (0 : ℝ) < max (E.c₄.natAbs ^ 3 : ℝ) (E.c₆.natAbs ^ 2 : ℝ) := by
        have : (0 : ℝ) < (E.c₄.natAbs : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hc4)) 3
        exact lt_of_lt_of_le this (le_max_left _ _)
      have hM'_pos : (0 : ℝ) < (M' : ℝ) := by
        have : 0 < (g : ℝ) * (M' : ℝ) := lt_of_lt_of_le hmax_pos hmax_le
        nlinarith
      have hrad_pos : (0 : ℝ) < (radical E.disc.natAbs : ℝ) := Nat.cast_pos.mpr (radical_pos _)
      have hrad_le_disc : (radical E.disc.natAbs : ℝ) ≤ (E.disc.natAbs : ℝ) := by
        exact_mod_cast radical_le_self hdisc_pos_nat
      have hlog_max : Real.log (max (E.c₄.natAbs ^ 3 : ℝ) (E.c₆.natAbs ^ 2 : ℝ)) ≤
          Real.log (g : ℝ) + Real.log (M' : ℝ) := by
        have h := Real.log_le_log hmax_pos hmax_le
        rwa [Real.log_mul hg_pos.ne' hM'_pos.ne'] at h
      have hlog_g : Real.log (g : ℝ) ≤ Real.log 1728 + Real.log (E.disc.natAbs : ℝ) := by
        have h := Real.log_le_log hg_pos hg_le_D
        rwa [Real.log_mul (by norm_num) hdisc_pos.ne'] at h
      have hlog_rad : Real.log (6 * (radical E.disc.natAbs : ℝ)) ≤
          Real.log 6 + Real.log (E.disc.natAbs : ℝ) := by
        rw [Real.log_mul (by norm_num) hrad_pos.ne']
        linarith [Real.log_le_log hrad_pos hrad_le_disc]
      linarith

/-- Explicit universal Hall–Szpiro model-height constant derived from `ATGTheoremA`. -/
noncomputable def hallSzpiroModelConst (hA : ATGTheoremA) : ℝ :=
  1 + Real.log 3 + (1 / 2 : ℝ) *
    ((72 / 7 : ℝ) * Real.log (max 1 (hA.K (1 / 12))) +
      (78 / 7 : ℝ) * Real.log 6 + Real.log 1728) + 85 / 14

lemma hallSzpiroModelConst_pos (hA : ATGTheoremA) : 0 < hallSzpiroModelConst hA := by
  unfold hallSzpiroModelConst
  have h1 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log (max 1 (hA.K (1 / 12))) := Real.log_nonneg (le_max_left 1 _)
  have h3 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 1728 := Real.log_nonneg (by norm_num)
  linarith

/-- Exact algebraic recovery of `a₄` and `a₆` from `(a₁, a₂, a₃, c₄, c₆)`. -/
lemma weierstrass_a4_a6_identities (E : WeierstrassModel) :
    48 * E.a₄ = E.b₂ ^ 2 - E.c₄ - 24 * E.a₁ * E.a₃ ∧
    1728 * E.a₆ = E.b₂ ^ 3 - 3 * E.b₂ * E.c₄ - 2 * E.c₆ - 432 * E.a₃ ^ 2 := by
  constructor
  · unfold WeierstrassModel.c₄ WeierstrassModel.b₂ WeierstrassModel.b₄
    ring
  · unfold WeierstrassModel.c₄ WeierstrassModel.c₆ WeierstrassModel.b₂
      WeierstrassModel.b₄ WeierstrassModel.b₆
    ring

/-- **Theorem 3.5 (Uniform Model-Height Bound from `ATGTheoremA`)**:
For EVERY non-singular normalized `WeierstrassModel` `E`,
`E.modelHeight ≤ hallSzpiroModelConst hA · max 1 (log |Δ_E|)`. -/
theorem weierstrass_modelHeight_le_log_disc_from_ATG_A (hA : ATGTheoremA)
    {E : WeierstrassModel} (hdisc : E.disc ≠ 0) :
    E.modelHeight ≤ hallSzpiroModelConst hA * max 1 (Real.log (E.disc.natAbs : ℝ)) := by
  have ha1_le : E.a₁.natAbs ≤ 1 := by
    rcases E.ha₁ with h | h <;> simp [h]
  have ha2_le : E.a₂.natAbs ≤ 1 := by
    rcases E.ha₂ with h | h | h <;> simp [h]
  have ha3_le : E.a₃.natAbs ≤ 1 := by
    rcases E.ha₃ with h | h <;> simp [h]
  have hb2_le : E.b₂.natAbs ≤ 5 := by
    unfold WeierstrassModel.b₂
    rcases E.ha₁ with h1 | h1 <;> rcases E.ha₂ with h2 | h2 | h2 <;> simp [h1, h2]
  have hids := weierstrass_a4_a6_identities E
  have ha4_le : E.a₄.natAbs ≤ E.c₄.natAbs + 1 := by
    have h1 : (48 * E.a₄).natAbs = (E.b₂ ^ 2 - E.c₄ - 24 * E.a₁ * E.a₃).natAbs :=
      congrArg Int.natAbs hids.1
    have h2 : 48 * E.a₄.natAbs ≤ 25 + E.c₄.natAbs + 24 := by
      have h48 : (48 * E.a₄).natAbs = 48 * E.a₄.natAbs := by simp [Int.natAbs_mul]
      rw [← h48, h1]
      have hsub1 := Int.natAbs_sub_le (E.b₂ ^ 2 - E.c₄) (24 * E.a₁ * E.a₃)
      have hsub2 := Int.natAbs_sub_le (E.b₂ ^ 2) E.c₄
      have hb2sq : (E.b₂ ^ 2).natAbs ≤ 25 := by
        rw [Int.natAbs_pow]
        exact le_trans (Nat.pow_le_pow_left hb2_le 2) (by norm_num)
      have h24 : (24 * E.a₁ * E.a₃).natAbs ≤ 24 := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        have : (24 : ℤ).natAbs = 24 := rfl
        rw [this]
        have hmul1 : 24 * E.a₁.natAbs ≤ 24 * 1 := Nat.mul_le_mul_left 24 ha1_le
        have hmul2 : 24 * E.a₁.natAbs * E.a₃.natAbs ≤ 24 * 1 * 1 := Nat.mul_le_mul hmul1 ha3_le
        simpa using hmul2
      omega
    omega
  have ha6_le : E.a₆.natAbs ≤ E.c₄.natAbs + E.c₆.natAbs + 1 := by
    have h1 : (1728 * E.a₆).natAbs =
        (E.b₂ ^ 3 - 3 * E.b₂ * E.c₄ - 2 * E.c₆ - 432 * E.a₃ ^ 2).natAbs :=
      congrArg Int.natAbs hids.2
    have h2 : 1728 * E.a₆.natAbs ≤ 125 + 15 * E.c₄.natAbs + 2 * E.c₆.natAbs + 432 := by
      have h1728 : (1728 * E.a₆).natAbs = 1728 * E.a₆.natAbs := by simp [Int.natAbs_mul]
      rw [← h1728, h1]
      have hs1 := Int.natAbs_sub_le (E.b₂ ^ 3 - 3 * E.b₂ * E.c₄ - 2 * E.c₆) (432 * E.a₃ ^ 2)
      have hs2 := Int.natAbs_sub_le (E.b₂ ^ 3 - 3 * E.b₂ * E.c₄) (2 * E.c₆)
      have hs3 := Int.natAbs_sub_le (E.b₂ ^ 3) (3 * E.b₂ * E.c₄)
      have hb2cu : (E.b₂ ^ 3).natAbs ≤ 125 := by
        rw [Int.natAbs_pow]
        exact le_trans (Nat.pow_le_pow_left hb2_le 3) (by norm_num)
      have h3b2c4 : (3 * E.b₂ * E.c₄).natAbs ≤ 15 * E.c₄.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        have : (3 : ℤ).natAbs = 3 := rfl
        rw [this]
        have h15 : 3 * E.b₂.natAbs ≤ 15 := by omega
        exact Nat.mul_le_mul_right E.c₄.natAbs h15
      have h2c6 : (2 * E.c₆).natAbs = 2 * E.c₆.natAbs := by simp [Int.natAbs_mul]
      have h432 : (432 * E.a₃ ^ 2).natAbs ≤ 432 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        have : (432 : ℤ).natAbs = 432 := rfl
        rw [this]
        have ha3sq : E.a₃.natAbs ^ 2 ≤ 1 := le_trans (Nat.pow_le_pow_left ha3_le 2) (by norm_num)
        simpa using Nat.mul_le_mul_left 432 ha3sq
      omega
    omega
  set M : ℝ := max (E.c₄.natAbs ^ 3 : ℝ) (E.c₆.natAbs ^ 2 : ℝ)
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hc4_or_c6 : 1 ≤ E.c₄.natAbs ∨ 1 ≤ E.c₆.natAbs := by
      by_contra h0
      push Not at h0
      have h4 : E.c₄ = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h6 : E.c₆ = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h := E.c4_cube_sub_c6_sq
      rw [h4, h6] at h
      have : E.disc = 0 := by omega
      exact hdisc this
    rcases hc4_or_c6 with h4 | h6
    · have h4R : (1 : ℝ) ≤ (E.c₄.natAbs : ℝ) := by exact_mod_cast h4
      exact le_trans (one_le_pow₀ h4R) (le_max_left _ _)
    · have h6R : (1 : ℝ) ≤ (E.c₆.natAbs : ℝ) := by exact_mod_cast h6
      exact le_trans (one_le_pow₀ h6R) (le_max_right _ _)
  have hM_pos : 0 < M := by linarith
  have hc4_le_sqrtM : (E.c₄.natAbs : ℝ) ≤ Real.sqrt M := by
    have h1 : (E.c₄.natAbs : ℝ) ^ 2 ≤ M := by
      have hleM : (E.c₄.natAbs : ℝ) ^ 3 ≤ M := le_max_left _ _
      by_cases hc4_0 : E.c₄.natAbs = 0
      · simp [hc4_0]; linarith
      · have hc4_ge1 : (1 : ℝ) ≤ (E.c₄.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.c₄.natAbs)
        nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hc6_le_sqrtM : (E.c₆.natAbs : ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (le_max_right _ _)
  have h1_le_sqrtM : (1 : ℝ) ≤ Real.sqrt M := by
    simpa using Real.sqrt_le_sqrt hM_ge1
  have hcoeff_le :
      max 1 (max (max (E.a₁.natAbs : ℝ) (E.a₂.natAbs : ℝ))
        (max (E.a₃.natAbs : ℝ) (max (E.a₄.natAbs : ℝ) (E.a₆.natAbs : ℝ)))) ≤
      3 * Real.sqrt M := by
    have ha1R : (E.a₁.natAbs : ℝ) ≤ 1 := by exact_mod_cast ha1_le
    have ha2R : (E.a₂.natAbs : ℝ) ≤ 1 := by exact_mod_cast ha2_le
    have ha3R : (E.a₃.natAbs : ℝ) ≤ 1 := by exact_mod_cast ha3_le
    have ha4R : (E.a₄.natAbs : ℝ) ≤ (E.c₄.natAbs : ℝ) + 1 := by exact_mod_cast ha4_le
    have ha6R : (E.a₆.natAbs : ℝ) ≤ (E.c₄.natAbs : ℝ) + (E.c₆.natAbs : ℝ) + 1 := by exact_mod_cast ha6_le
    refine max_le (by linarith) (max_le (max_le (by linarith) (by linarith))
      (max_le (by linarith) (max_le (by linarith) (by linarith))))
  have hlog_mod : E.modelHeight ≤ 1 + Real.log 3 + (1 / 2 : ℝ) * Real.log M := by
    unfold WeierstrassModel.modelHeight
    have hpos_lhs : (0 : ℝ) < max 1 (max (max (E.a₁.natAbs : ℝ) (E.a₂.natAbs : ℝ))
        (max (E.a₃.natAbs : ℝ) (max (E.a₄.natAbs : ℝ) (E.a₆.natAbs : ℝ)))) :=
      lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
    have hlog := Real.log_le_log hpos_lhs hcoeff_le
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hM_pos).ne', Real.log_sqrt hM_pos.le] at hlog
    linarith
  have hHS := weierstrass_hall_szpiro_log_from_ATG_A hA hdisc
  set L : ℝ := max 1 (Real.log (E.disc.natAbs : ℝ))
  have hL_ge1 : 1 ≤ L := le_max_left 1 _
  have hL_ge_log : Real.log (E.disc.natAbs : ℝ) ≤ L := le_max_right 1 _
  have hconst_nonneg : 0 ≤ 1 + Real.log 3 + (1 / 2 : ℝ) *
      ((72 / 7 : ℝ) * Real.log (max 1 (hA.K (1 / 12))) +
        (78 / 7 : ℝ) * Real.log 6 + Real.log 1728) := by
    have h1 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (max 1 (hA.K (1 / 12))) := Real.log_nonneg (le_max_left 1 _)
    have h3 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 1728 := Real.log_nonneg (by norm_num)
    linarith
  unfold hallSzpiroModelConst
  nlinarith

/-! ## Step 4: Uniform EDS Non-Powerfulness & Perfect-Power Theorems -/

/-- **Master Theorem 3.6 (Uniform Non-Powerfulness in Elliptic Divisibility Sequences)**:
Conditional on `ATGTheoremA` (which proves `E.modelHeight ≤ C_mod · max 1 (log |Δ_E|)`
via Theorem 3.5) and `ATGTheoremC_Elliptic` (which proves `Q.projHeight ≤ 12 C_C(1/12) H(E)`
via Theorem 3.2), together with uniform Silverman height comparison and uniform
Hindry–Silverman canonical-height floor, `max 1 (log |Δ_E|)` **cancels identically**,
yielding an **explicit absolute constant `N₀`** independent of BOTH `E/ℚ` and `P ∈ E(ℚ)`
such that for all `n > N₀`, the EDS denominator `B_n = (Q_n).B` is NOT powerful. -/
theorem eds_uniform_non_powerfulness (hA : ATGTheoremA) (hC : ATGTheoremC_Elliptic)
    {C_Silv c_HS : ℝ} (hc_HS : 0 < c_HS) :
    ∃ N₀ : ℕ,
      ∀ (E : WeierstrassModel), E.disc ≠ 0 →
      ∀ (h_hat : ℝ),
        c_HS * max 1 (Real.log (E.disc.natAbs : ℝ)) ≤ h_hat →
      ∀ (Q : ℕ → E.RatPoint),
        (∀ n : ℕ, 1 ≤ n →
          |(Q n).projHeight - 3 * (n : ℝ) ^ 2 * h_hat| ≤
            C_Silv * max 1 (Real.log (E.disc.natAbs : ℝ))) →
      ∀ n : ℕ, N₀ < n → ¬ IsPowerful (Q n).B := by
  set C_mod := hallSzpiroModelConst hA
  set B_tot : ℝ := (12 * hC.C (1 / 12) * C_mod + C_Silv) / (3 * c_HS)
  refine ⟨⌈Real.sqrt (max 0 B_tot)⌉₊, fun E hdisc h_hat hHS Q hSilv n hn hpow => ?_⟩
  have hn1 : 1 ≤ n := by omega
  set L : ℝ := max 1 (Real.log (E.disc.natAbs : ℝ))
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hfixed := eds_fixed_curve_effective_bound hC hdisc hpow
  have hmod := weierstrass_modelHeight_le_log_disc_from_ATG_A hA hdisc
  have hC12_pos : 0 < hC.C (1 / 12) := hC.C_pos (1 / 12) (by norm_num)
  have hproj_upper : (Q n).projHeight ≤ (12 * hC.C (1 / 12) * C_mod) * L := by
    have := mul_le_mul_of_nonneg_left hmod (by positivity : 0 ≤ 12 * hC.C (1 / 12))
    linarith
  have hproj_lower : 3 * (n : ℝ) ^ 2 * h_hat - C_Silv * L ≤ (Q n).projHeight := by
    have := (abs_le.mp (hSilv n hn1)).1
    linarith
  have hquad_L : (3 * (n : ℝ) ^ 2 * c_HS) * L ≤ (12 * hC.C (1 / 12) * C_mod + C_Silv) * L := by
    have h1 : 3 * (n : ℝ) ^ 2 * (c_HS * L) ≤ 3 * (n : ℝ) ^ 2 * h_hat :=
      mul_le_mul_of_nonneg_left hHS (by positivity)
    linarith
  -- Exact cancellation of L = max 1 (log |Δ_E|) > 0!
  have hquad : 3 * (n : ℝ) ^ 2 * c_HS ≤ 12 * hC.C (1 / 12) * C_mod + C_Silv :=
    le_of_mul_le_mul_right hquad_L hL_pos
  have hn_sq_le : (n : ℝ) ^ 2 ≤ B_tot := by
    unfold B_tot
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * c_HS)]
    linarith
  have hsqrt_lt : Real.sqrt (max 0 B_tot) < (n : ℝ) := by
    have h1 : Real.sqrt (max 0 B_tot) ≤ (⌈Real.sqrt (max 0 B_tot)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.sqrt (max 0 B_tot)⌉₊ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    linarith
  have hn_sq_gt : max 0 B_tot < (n : ℝ) ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsqrt_lt
    rw [Real.mul_self_sqrt (le_max_left 0 B_tot), ← sq] at hsq
    exact hsq
  have hle_max : B_tot ≤ max 0 B_tot := le_max_right 0 B_tot
  linarith

/-- Any positive perfect power `y^m` (`m ≥ 2`) is powerful. -/
lemma isPowerful_of_eq_pow {n y m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (heq : n = y ^ m) :
    IsPowerful n := by
  refine ⟨hn, fun p hp hdvd => ?_⟩
  rw [heq] at hdvd ⊢
  have hpy : p ∣ y := hp.dvd_of_dvd_pow hdvd
  exact dvd_trans (pow_dvd_pow_of_dvd hpy 2) (pow_dvd_pow y hm)

/-- **Corollary 3.7 (Uniform Absence of Perfect Powers in All Elliptic Divisibility Sequences)**:
Under the hypotheses of Theorem 3.6, there is an **explicit absolute constant `N₀`**
independent of `E/ℚ` and `P ∈ E(ℚ)` such that for every `n > N₀`, the EDS term `B_n`
is NEVER a perfect power `y^m` for any `y : ℕ` and any exponent `m ≥ 2`. -/
theorem eds_uniform_no_perfect_powers (hA : ATGTheoremA) (hC : ATGTheoremC_Elliptic)
    {C_Silv c_HS : ℝ} (hc_HS : 0 < c_HS) :
    ∃ N₀ : ℕ,
      ∀ (E : WeierstrassModel), E.disc ≠ 0 →
      ∀ (h_hat : ℝ),
        c_HS * max 1 (Real.log (E.disc.natAbs : ℝ)) ≤ h_hat →
      ∀ (Q : ℕ → E.RatPoint),
        (∀ n : ℕ, 1 ≤ n →
          |(Q n).projHeight - 3 * (n : ℝ) ^ 2 * h_hat| ≤
            C_Silv * max 1 (Real.log (E.disc.natAbs : ℝ))) →
      ∀ n : ℕ, N₀ < n → ∀ (y m : ℕ), 2 ≤ m → (Q n).B ≠ y ^ m := by
  obtain ⟨N₀, hN₀⟩ := eds_uniform_non_powerfulness hA hC (C_Silv := C_Silv) hc_HS
  refine ⟨N₀, fun E hdisc h_hat hHS Q hSilv n hn y m hm heq => ?_⟩
  have hBpos : 0 < (Q n).B := by have := (Q n).B_pos; omega
  exact hN₀ E hdisc h_hat hHS Q hSilv n hn (isPowerful_of_eq_pow hBpos hm heq)

end ATGBreakthroughs.Path3
