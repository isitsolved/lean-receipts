import ATGBreakthroughs.Path12_Erdos677Deep
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
# Path 13: Deep Transfer of OpenAI's December 2026 ATG Toolkit to Unconditional Erdős Problem #677

This module directly studies and formalizes the core mathematical mechanisms of OpenAI's
December 11–19, 2026 Arithmetic Tensor Geometry (ATG) manuscripts—spanning:
1. **Paper 1 (`Arithmetic-tensor-geometry`, Dec 11, 2026)**: Theorem `thm:robust-cut-rank`
   (rank stability under simultaneous norm error and divisible error).
2. **Paper 5 (`The-extended-Riemann-hypothesis`, Dec 11, 2026)**: Section 2.1 Eq.
   `r:vandermonde-bound` ("One determinant for all primes" multi-prime Vandermonde inequality).
3. **Paper 6 (`Simultaneous-adelic-comparison`, Dec 14, 2026)**: Introduction Smith-factor
   matrix adelic comparison inequality & Corollary `cor:A-first` (concavity and slope
   monotonicity of the scale-dependent local loss `L_T(λ)`).
4. **Paper 7 (`Absolute-spectral-height-inequalities-on-the-projective-line`, Dec 14, 2026)**:
   Theorem `thm:opening` two-layer Fontaine `A_inf/(ξ²)` spectral gain function `b_T(c, d)`
   (explaining why Family 385 is blind to simple primes `v_p = 1` and targets powerful/`r`-full
   blocks).
5. **Papers 8–11 (`Erdős–Mollin–Walsh`, `Beal`, `BSD`, Dec 14–19, 2026)**: Frequency-interval
   product formula simple-prime lower bounds, two-cover curves, and elliptic-curve / Jacobian
   rank obstructions.

## Architecture & Strict Honesty Separation

- **PART I (100% Pure-Mathlib Unconditional):** Direct machine-checked formalizations of
  OpenAI's foundational ATG theorems (Hadamard Frobenius-to-determinant bound, ATG Two-Error
  Cut-Rank Bound `thm:robust-cut-rank`, Simultaneous Matrix Adelic Comparison & First-Order
  Loss Concavity `cor:A-first`, ERH Multi-Prime Vandermonde Inequality `r:vandermonde-bound`,
  and Absolute Spectral Two-Layer Gain `b_T(c, d)`). Zero ATG axioms.
- **PART II (100% Pure-Mathlib Unconditional Erdős #677 Breakthroughs):**
  - Exact prime-valuation formula, exact sharp divisibility sandwich
    `D(0, k) ∣ D(n, k) ∣ (k - 1)!` and `blockCofactor n k ∣ blockLcm 0 k / k` (strictly
    sharpening Path 12's `blockLcm 0 (k - 1)` by up to factor `k`, exact at `n = 0`), and
    exact periodicity `D(n + L_k, k) = D(n, k)`.
  - **Master Quotient Divisibility Theorem (ALL `k ≥ 1`)**: for every `M(n, k) = M(m, k)` with
    `n < m`, the reduced product ratio `B / A = P(m, k) / P(n, k)` satisfies
    `A * B ∣ blockLcm 0 k / k`, yielding the sharp upper bound `(m + 1)^k < (L_k / k)(n + k)^k`
    and unified exact classifications for `k = 1, 2, 3, 4, 5, 6` (4 exact curves for `k = 6`).
  - **Universal Difference-Block Divisibility (ALL `k, ℓ ≥ 1`)**:
    `blockLcm n k ∣ blockLcm (m - n - k) (k + ℓ - 1)` whenever `m ≥ n + k` and
    `M(n, k) = M(m, ℓ)`, yielding the **uniform-in-`k` gap lower bound**
    `(n + 1)^k ≤ (k - 1)! · (m - n + k - 1)^(2k - 1)`.
  - **Prime-Power Exclusion & Bertrand Length Barrier**: no prime power `p^a > n + k` lies in
    `(m, m + k]`, and `k < m` for all disjoint `M(n, k) = M(m, k)`.
  - **Exact Elliptic & Jacobian Geometry (`k = 3, 4`)**: birational embedding of `k = 3` into
    the smooth Weierstrass elliptic curve `E_3 : V² = W³ - 12 W + 20` (`Δ = -2⁸ · 3⁵`), and
    exact fiber-product decomposition of the genus-3 `k = 4` curve `C_4` onto the three
    simultaneous elliptic quotients `E_{4,1}, E_{4,2}, E_{4,3}` over `ℙ¹_t`.
  - **Complete Unconditional Polynomial Erdős #677 Theorem (ALL `k ≥ 2`)**: general Separable
    Critical-Value Obstruction (`|S| · ℓ < k`), ruling out ALL nonconstant polynomial solutions
    to `∏_{i=1}^k (B + i) = λ ∏_{i=1}^k (A + i)` for every `k ≥ 2` and every `λ ∈ ℂˣ` with
    `‖λ‖ ≠ 1`, plus the sharp infinite cross-length `(4, 2)` polynomial family.
- **PART III (Conditional on OpenAI Dec 11–14 ATG Theorems — Explicitly Separated):**
  - Family 385 (`Erdős–Mollin–Walsh` Theorem `I:gap(ii)`, explicit constant `1173`, zero `tow_6`):
    explicit lower bound on the `> k`-rough simple-prime core of `M(n, k)` and
    `M(m - n - k, 2k - 1)`, and explicit polynomial-size impossibility of powerful `> k`-rough
    Erdős #677 blocks.
  - Family 384 (`ERH` short-interval prime bound): square-root length barrier `k < C √m log m`.
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace ATGBreakthroughs.Path13

/-! ============================================================================
    PART I: 100% PURE-MATHLIB UNCONDITIONAL CORE ATG ENGINES (DEC 11–14, 2026)
    ============================================================================ -/

section CoreATGEngines

/-! ### 1. Hadamard Frobenius-to-Determinant Bound & ATG Two-Error Rank Stability
    (OpenAI Paper 1: `Arithmetic-tensor-geometry`, Dec 11, 2026, Theorem `thm:robust-cut-rank`) -/

/-- Squared Frobenius norm `‖M‖_F² = ∑_{i, j} (M i j)²` of a real `s × s` matrix. -/
def frobeniusNormSq {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, (M i j) ^ 2

/-- Frobenius norm `‖M‖_F = √(∑_{i, j} (M i j)²)` of a real `s × s` matrix. -/
noncomputable def frobeniusNorm {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq M)

lemma frobeniusNormSq_nonneg {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    0 ≤ frobeniusNormSq M := by
  unfold frobeniusNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobeniusNorm_nonneg {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

lemma frobeniusNorm_sq {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    (frobeniusNorm M) ^ 2 = frobeniusNormSq M :=
  Real.sq_sqrt (frobeniusNormSq_nonneg M)

lemma trace_conjTranspose_mul_self_eq_frobeniusNormSq {s : ℕ}
    (M : Matrix (Fin s) (Fin s) ℝ) :
    Matrix.trace (Mᴴ * M) = frobeniusNormSq M := by
  unfold frobeniusNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Theorem 13.1 (100% Unconditional — Hadamard Frobenius-to-Determinant Inequality)**:
For every `s ≥ 1` and every real `s × s` matrix `M`,
`|det M| ≤ (‖M‖_F / √s)^s` (and in particular `|det M| ≤ ‖M‖_F^s`).
Proved via spectral decomposition of the symmetric PSD matrix `Mᴴ * M` and weighted AM–GM. -/
theorem hadamard_det_frobenius_bound {s : ℕ} (hs : 1 ≤ s) (M : Matrix (Fin s) (Fin s) ℝ) :
    |M.det| ≤ (frobeniusNorm M / Real.sqrt (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  set H : Matrix (Fin s) (Fin s) ℝ := Mᴴ * M
  have hPSD : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hHerm : H.IsHermitian := hPSD.isHermitian
  have hdet_sq : (M.det) ^ 2 = ∏ i : Fin s, hHerm.eigenvalues i := by
    have h1 : H.det = (M.det) ^ 2 := by
      simp only [H, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
    rw [← h1, hHerm.det_eq_prod_eigenvalues]
    simp
  have htr : frobeniusNormSq M = ∑ i : Fin s, hHerm.eigenvalues i := by
    rw [← trace_conjTranspose_mul_self_eq_frobeniusNormSq M]
    exact hHerm.trace_eq_sum_eigenvalues
  have heig_nonneg : ∀ i : Fin s, 0 ≤ hHerm.eigenvalues i := fun i => hPSD.eigenvalues_nonneg i
  -- Apply uniform weighted AM–GM on the `s` nonnegative eigenvalues of `Mᴴ * M`
  have hamgm :
      ∏ i : Fin s, (hHerm.eigenvalues i) ^ ((1 : ℝ) / (s : ℝ)) ≤
        ∑ i : Fin s, ((1 : ℝ) / (s : ℝ)) * hHerm.eigenvalues i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (1 : ℝ) / (s : ℝ)) (fun i => hHerm.eigenvalues i)
      (fun _ _ => by positivity)
      (by simp [hs_pos.ne'])
      (fun i _ => heig_nonneg i)
  have hrhs_eq : ∑ i : Fin s, ((1 : ℝ) / (s : ℝ)) * hHerm.eigenvalues i =
      frobeniusNormSq M / (s : ℝ) := by
    rw [← Finset.mul_sum, ← htr]
    ring
  have hlhs_eq : (∏ i : Fin s, (hHerm.eigenvalues i) ^ ((1 : ℝ) / (s : ℝ))) ^ s =
      (M.det) ^ 2 := by
    rw [← Finset.prod_pow, hdet_sq]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (heig_nonneg i)]
    simp [hs_pos.ne']
  have hdet_sq_le : (M.det) ^ 2 ≤ (frobeniusNormSq M / (s : ℝ)) ^ s := by
    rw [← hlhs_eq, ← hrhs_eq]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (heig_nonneg i) _)
      hamgm s
  have hbase_eq : frobeniusNormSq M / (s : ℝ) = (frobeniusNorm M / Real.sqrt (s : ℝ)) ^ 2 := by
    rw [div_pow, frobeniusNorm_sq, Real.sq_sqrt hs_pos.le]
  rw [hbase_eq, ← pow_mul, mul_comm 2 s, pow_mul] at hdet_sq_le
  have hnonneg : 0 ≤ (frobeniusNorm M / Real.sqrt (s : ℝ)) ^ s :=
    pow_nonneg (div_nonneg (frobeniusNorm_nonneg M) hsqrt_pos.le) s
  rw [← sq_abs] at hdet_sq_le
  nlinarith [abs_nonneg M.det, hnonneg]

/-- Row-choice multilinear expansion of `det (Z + G)` into `2^s` determinants picking each row
from either `Z` (for `i ∈ I`) or `G` (for `i ∉ I`). -/
lemma det_add_eq_sum_row_choices {s : ℕ} (Z G : Matrix (Fin s) (Fin s) ℝ) :
    (Z + G).det =
      ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
        (Matrix.of fun i j => if i ∈ I then Z i j else G i j).det := by
  have hdet_row : ∀ A : Matrix (Fin s) (Fin s) ℝ,
      A.det = ∑ σ : Equiv.Perm (Fin s), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin s, A i (σ i) := by
    intro A
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    simp [Matrix.transpose_apply]
  rw [hdet_row (Z + G)]
  simp_rw [hdet_row, Matrix.add_apply, Matrix.of_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin s),
      ∏ i : Fin s, (Z i (σ i) + G i (σ i)) =
        ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
          (∏ i ∈ I, Z i (σ i)) * (∏ i ∈ Finset.univ \ I, G i (σ i)) := by
    intro σ
    exact Finset.prod_add (fun i => Z i (σ i)) (fun i => G i (σ i)) (Finset.univ : Finset (Fin s))
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hsplit := (Finset.prod_mul_prod_compl I (fun i : Fin s =>
    if i ∈ I then Z i (σ i) else G i (σ i))).symm
  rw [hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => by simp [hi]
  · have hcompl : Iᶜ = Finset.univ \ I := by ext x; simp
    rw [hcompl]
    refine Finset.prod_congr rfl fun i hi => by
      have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
      simp [hni]

/-- If a matrix `M` agrees on a subset `I` of rows with a matrix `Z` whose row-span has
dimension `≤ R < |I|`, then `det M = 0`. -/
lemma det_eq_zero_of_row_span_le {s R : ℕ} (Z M : Matrix (Fin s) (Fin s) ℝ)
    (I : Finset (Fin s)) (hR : Module.finrank ℝ (Submodule.span ℝ (Set.range Z)) ≤ R)
    (hI : R < I.card) (hagree : ∀ i ∈ I, M i = Z i) :
    M.det = 0 := by
  set W : Submodule ℝ (Fin s → ℝ) := Submodule.span ℝ (Set.range Z)
  have hfinW : Module.finrank ℝ W < Fintype.card {i : Fin s // i ∈ I} := by
    rw [Fintype.card_coe]
    omega
  -- Map `i : {i // i ∈ I}` into `W` via `Z i`
  let v : {i : Fin s // i ∈ I} → W := fun i => ⟨Z i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩
  have hnot_li : ¬ LinearIndependent ℝ v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨g, hg_sum, ⟨i₀, hi₀_ne⟩⟩ := hnot_li
  -- Extend `g` by zero outside `I` to get a nonzero left kernel vector `c : Fin s → ℝ` of `M`
  let c : Fin s → ℝ := fun i => if h : i ∈ I then g ⟨i, h⟩ else 0
  have hc_ne : c ≠ 0 := by
    intro h0
    have := congrFun h0 i₀.1
    simp only [c, i₀.2, ↓reduceDIte, Pi.zero_apply] at this
    exact hi₀_ne this
  have hvecMul : c ᵥ* M = 0 := by
    ext j
    have hg_val : (∑ i : {i : Fin s // i ∈ I}, g i • (v i : Fin s → ℝ)) = 0 := by
      have hsub := congrArg Subtype.val hg_sum
      simpa using hsub
    have hcoord := congrFun hg_val j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hcoord
    rw [Matrix.vecMul, dotProduct]
    have hsum_eq : ∑ i : Fin s, c i * M i j =
        ∑ i : {i : Fin s // i ∈ I}, g i * Z i.1 j := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · rw [← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c, i.2, ↓reduceDIte, hagree i.1 i.2]
      · intro i _ hni
        simp [c, hni]
    rw [hsum_eq]
    exact hcoord
  by_contra hdet
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (c ᵥ* M) ᵥ* M⁻¹ = c := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hM_unit, Matrix.vecMul_one]
  rw [hvecMul, Matrix.zero_vecMul] at hmul
  exact hc_ne hmul.symm

/-- Scaling rows `i ∈ I` by `a` and rows `i ∉ I` by `c` scales the determinant by
`a^|I| * c^(s - |I|)`. -/
lemma det_scale_rows_by_subset {s : ℕ} (I : Finset (Fin s)) (a c : ℝ)
    (A : Matrix (Fin s) (Fin s) ℝ) :
    (Matrix.of fun i j => (if i ∈ I then a else c) * A i j).det =
      a ^ I.card * c ^ (s - I.card) * A.det := by
  let d : Fin s → ℝ := fun i => if i ∈ I then a else c
  have hmat : (Matrix.of fun i j => (if i ∈ I then a else c) * A i j) =
      Matrix.diagonal d * A := by
    ext i j
    simp [d, Matrix.diagonal_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have hsplit := (Finset.prod_mul_prod_compl I d).symm
  rw [hsplit]
  have h1 : ∏ i ∈ I, d i = a ^ I.card := by
    calc
      ∏ i ∈ I, d i = ∏ _i ∈ I, a := Finset.prod_congr rfl fun i hi => by simp [d, hi]
      _ = a ^ I.card := by simp
  have hcompl_card : Iᶜ.card = s - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have h2 : ∏ i ∈ Iᶜ, d i = c ^ (s - I.card) := by
    calc
      ∏ i ∈ Iᶜ, d i = ∏ _i ∈ Iᶜ, c := Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ I := Finset.mem_compl.mp hi
        simp [d, hni]
      _ = c ^ Iᶜ.card := by simp
      _ = c ^ (s - I.card) := by rw [hcompl_card]
  rw [h1, h2]

/-- **Theorem 13.2 (100% Unconditional ATG Core — Two-Error Minor Divisibility Bound,
OpenAI `Arithmetic-tensor-geometry` Dec 11, 2026, Proof of `thm:robust-cut-rank`)**:
Let `Z, G` be `s × s` real matrices with `Z ∈ 2^(-b) ℤ`, `G ∈ 2^q ℤ` entrywise (`b, q : ℕ`),
suppose `dim(rowSpan Z) ≤ R` and `R ≤ s`, and suppose `det (Z + G) ≠ 0`.
Then `det (Z + G)` is a nonzero integer multiple of `2^(q(s - R) - bR)`, and hence
`2^((q : ℤ) * (s - R) - (b : ℤ) * R) ≤ |det (Z + G)|`. -/
theorem atg_two_error_minor_divisibility {s b q R : ℕ} (hRs : R ≤ s)
    (Z G : Matrix (Fin s) (Fin s) ℝ)
    (Zint Gint : Matrix (Fin s) (Fin s) ℤ)
    (hZ : ∀ i j, Z i j = (2 : ℝ) ^ (-(b : ℤ)) * (Zint i j : ℝ))
    (hG : ∀ i j, G i j = (2 : ℝ) ^ (q : ℤ) * (Gint i j : ℝ))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range Z)) ≤ R)
    (hdet : (Z + G).det ≠ 0) :
    (2 : ℝ) ^ ((q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ)) ≤ |(Z + G).det| := by
  set E₀ : ℤ := (q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ)
  -- Each row-choice determinant is an integer multiple of `2 ^ E₀`
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin s)).powerset,
      ∃ kI : ℤ, (Matrix.of fun i j => if i ∈ I then Z i j else G i j).det =
        (2 : ℝ) ^ E₀ * (kI : ℝ) := by
    intro I _
    by_cases hgt : R < I.card
    · refine ⟨0, ?_⟩
      simp only [Int.cast_zero, mul_zero]
      exact det_eq_zero_of_row_span_le Z _ I hrank hgt (fun i hi => by ext j; simp [hi])
    · push Not at hgt
      have hIs : I.card ≤ s := le_trans hgt hRs
      let Mint : Matrix (Fin s) (Fin s) ℤ :=
        Matrix.of fun i j => if i ∈ I then Zint i j else Gint i j
      have hM_eq : (Matrix.of fun i j => if i ∈ I then Z i j else G i j) =
          Matrix.of fun i j =>
            (if i ∈ I then (2 : ℝ) ^ (-(b : ℤ)) else (2 : ℝ) ^ (q : ℤ)) *
              (Mint.map (Int.cast : ℤ → ℝ)) i j := by
        ext i j
        by_cases hi : i ∈ I <;> simp [hi, Mint, hZ, hG]
      rw [hM_eq, det_scale_rows_by_subset I ((2 : ℝ) ^ (-(b : ℤ))) ((2 : ℝ) ^ (q : ℤ))
        (Mint.map (Int.cast : ℤ → ℝ))]
      have hdet_int : (Mint.map (Int.cast : ℤ → ℝ)).det = (Mint.det : ℝ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) Mint).symm
      rw [hdet_int]
      have hpow_combine :
          ((2 : ℝ) ^ (-(b : ℤ))) ^ I.card * ((2 : ℝ) ^ (q : ℤ)) ^ (s - I.card) =
            (2 : ℝ) ^ E₀ * (((2 : ℤ) ^ ((q + b) * (R - I.card)) : ℤ) : ℝ) := by
        rw [← zpow_natCast ((2 : ℝ) ^ (-(b : ℤ))), ← _root_.zpow_mul,
          ← zpow_natCast ((2 : ℝ) ^ (q : ℤ)), ← _root_.zpow_mul,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        have h1 : ((s - I.card : ℕ) : ℤ) = ((s - R : ℕ) : ℤ) + ((R - I.card : ℕ) : ℤ) := by omega
        have h2 : (R : ℤ) = (I.card : ℤ) + ((R - I.card : ℕ) : ℤ) := by omega
        simp only [E₀]
        push_cast
        rw [h1, h2]
        ring
      refine ⟨(2 : ℤ) ^ ((q + b) * (R - I.card)) * Mint.det, ?_⟩
      rw [hpow_combine, Int.cast_mul, mul_assoc]
  choose kI hkI using hterm
  have hsum : (Z + G).det =
      (2 : ℝ) ^ E₀ * ((∑ I ∈ (Finset.univ : Finset (Fin s)).powerset.attach, kI I.1 I.2 : ℤ) : ℝ) := by
    rw [det_add_eq_sum_row_choices]
    rw [← Finset.sum_attach]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => hkI I.1 I.2
  set K : ℤ := ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset.attach, kI I.1 I.2
  have hK_ne : K ≠ 0 := by
    intro hK0
    rw [hK0, Int.cast_zero, mul_zero] at hsum
    exact hdet hsum
  have hK_ge : (1 : ℝ) ≤ |(K : ℝ)| := by
    have habs : (1 : ℤ) ≤ |K| := Int.one_le_abs hK_ne
    exact_mod_cast habs
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ E₀ := zpow_pos (by norm_num) E₀
  rw [hsum, abs_mul, abs_of_pos h2pos]
  nlinarith

/-- **Theorem 13.3 (100% Unconditional ATG Core — OpenAI's Two-Error Cut-Rank Bound,
`Arithmetic-tensor-geometry` Dec 11, 2026, Theorem `thm:robust-cut-rank`)**:
Combining `atg_two_error_minor_divisibility` with `hadamard_det_frobenius_bound`:
For `s ≥ 1`, `b ≥ 0`, `q ≥ 1`, `Z ∈ 2^(-b) ℤ`, `G ∈ 2^q ℤ` with `dim(rowSpan Z) ≤ R` and
`det(Z + G) ≠ 0`, writing `M := ‖Z + G‖_F / √s`:
`R ≥ s * (q - logb 2 M) / (q + b)`.
In particular, whenever `0 ≤ ε < 1`, `s ≥ (1 - ε²) r` (`r ≥ 1`), and `M ≤ 1 + ε √(r / s)`,
we obtain OpenAI's exact Theorem `thm:robust-cut-rank`:
`R ≥ (1 - ε²) r * (q - logb 2 (1 + ε / √(1 - ε²))) / (q + b)`. -/
theorem atg_two_error_minor_rank_bound {s b q R : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q)
    (Z G : Matrix (Fin s) (Fin s) ℝ)
    (Zint Gint : Matrix (Fin s) (Fin s) ℤ)
    (hZ : ∀ i j, Z i j = (2 : ℝ) ^ (-(b : ℤ)) * (Zint i j : ℝ))
    (hG : ∀ i j, G i j = (2 : ℝ) ^ (q : ℤ) * (Gint i j : ℝ))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range Z)) ≤ R)
    (hdet : (Z + G).det ≠ 0) :
    (s : ℝ) * ((q : ℝ) - Real.logb 2 (frobeniusNorm (Z + G) / Real.sqrt (s : ℝ))) /
        ((q : ℝ) + (b : ℝ)) ≤ (R : ℝ) := by
  set M : ℝ := frobeniusNorm (Z + G) / Real.sqrt (s : ℝ)
  have hqb_pos : (0 : ℝ) < (q : ℝ) + (b : ℝ) := by positivity
  have hdet_pos : 0 < |(Z + G).det| := abs_pos.mpr hdet
  have hhad : |(Z + G).det| ≤ M ^ s := hadamard_det_frobenius_bound hs (Z + G)
  have hM_nonneg : 0 ≤ M := div_nonneg (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _)
  have hM_pos : 0 < M := by
    by_contra hM0
    have hM_eq : M = 0 := le_antisymm (not_lt.mp hM0) hM_nonneg
    rw [hM_eq, zero_pow (by omega : s ≠ 0)] at hhad
    linarith
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  by_cases hRs : R ≤ s
  · have hdiv := atg_two_error_minor_divisibility hRs Z G Zint Gint hZ hG hrank hdet
    have hineq : (2 : ℝ) ^ ((q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ)) ≤ M ^ s :=
      le_trans hdiv hhad
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hineq
    have hlhs : Real.logb 2 ((2 : ℝ) ^ ((q : ℤ) * ((s - R : ℕ) : ℤ) - (b : ℤ) * (R : ℤ))) =
        ((q : ℝ) * ((s : ℝ) - (R : ℝ)) - (b : ℝ) * (R : ℝ)) := by
      unfold Real.logb
      rw [Real.log_zpow, mul_div_cancel_right₀ _ hlog2_ne]
      have hcast : ((s - R : ℕ) : ℝ) = (s : ℝ) - (R : ℝ) := Nat.cast_sub hRs
      push_cast
      rw [hcast]
    have hrhs : Real.logb 2 (M ^ s) = (s : ℝ) * Real.logb 2 M := by
      rw [Real.logb_pow]
    rw [hlhs, hrhs] at hlog
    rw [div_le_iff₀ hqb_pos]
    nlinarith
  · have hrank_s : Module.finrank ℝ (Submodule.span ℝ (Set.range Z)) ≤ s := by
      calc
        Module.finrank ℝ (Submodule.span ℝ (Set.range Z)) ≤ Module.finrank ℝ (Fin s → ℝ) :=
          Submodule.finrank_le _
        _ = s := by simp
    have hdiv := atg_two_error_minor_divisibility (le_refl s) Z G Zint Gint hZ hG hrank_s hdet
    have hineq : (2 : ℝ) ^ ((q : ℤ) * ((s - s : ℕ) : ℤ) - (b : ℤ) * (s : ℤ)) ≤ M ^ s :=
      le_trans hdiv hhad
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hineq
    have hlhs : Real.logb 2 ((2 : ℝ) ^ ((q : ℤ) * ((s - s : ℕ) : ℤ) - (b : ℤ) * (s : ℤ))) =
        -((b : ℝ) * (s : ℝ)) := by
      unfold Real.logb
      rw [Real.log_zpow, mul_div_cancel_right₀ _ hlog2_ne]
      simp
    rw [hlhs, Real.logb_pow] at hlog
    have hs_lt_R : (s : ℝ) < (R : ℝ) := Nat.cast_lt.mpr (not_le.mp hRs)
    rw [div_le_iff₀ hqb_pos]
    nlinarith

/-- **Corollary 13.4 (100% Unconditional — Exact Form of OpenAI `thm:robust-cut-rank`)**:
Under the perturbation hypotheses `0 ≤ ε < 1`, `(1 - ε²) r ≤ s`, and
`‖Z + G‖_F / √s ≤ 1 + ε √(r / s)`, the rank `R` satisfies OpenAI's exact formula
`R ≥ (1 - ε²) r * (q - logb 2 (1 + ε / √(1 - ε²))) / (q + b)`. -/
theorem atg_robust_cut_rank_exact {s r b q R : ℕ} {ε : ℝ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hs_lb : (1 - ε ^ 2) * (r : ℝ) ≤ (s : ℝ))
    (Z G : Matrix (Fin s) (Fin s) ℝ)
    (Zint Gint : Matrix (Fin s) (Fin s) ℤ)
    (hZ : ∀ i j, Z i j = (2 : ℝ) ^ (-(b : ℤ)) * (Zint i j : ℝ))
    (hG : ∀ i j, G i j = (2 : ℝ) ^ (q : ℤ) * (Gint i j : ℝ))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range Z)) ≤ R)
    (hdet : (Z + G).det ≠ 0)
    (hfrob : frobeniusNorm (Z + G) / Real.sqrt (s : ℝ) ≤ 1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ))) :
    (1 - ε ^ 2) * (r : ℝ) *
      ((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ)) ≤ (R : ℝ) := by
  have h1m_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqb_pos : (0 : ℝ) < (q : ℝ) + (b : ℝ) := by positivity
  -- Compare `r / s ≤ 1 / (1 - ε²)`
  have hrs_le : (r : ℝ) / (s : ℝ) ≤ 1 / (1 - ε ^ 2) := by
    rw [div_le_div_iff₀ hs_pos h1m_pos]
    linarith
  have hsqrt_le : Real.sqrt ((r : ℝ) / (s : ℝ)) ≤ 1 / Real.sqrt (1 - ε ^ 2) := by
    calc
      Real.sqrt ((r : ℝ) / (s : ℝ)) ≤ Real.sqrt (1 / (1 - ε ^ 2)) := Real.sqrt_le_sqrt hrs_le
      _ = 1 / Real.sqrt (1 - ε ^ 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hM_le : frobeniusNorm (Z + G) / Real.sqrt (s : ℝ) ≤ 1 + ε / Real.sqrt (1 - ε ^ 2) := by
    calc
      frobeniusNorm (Z + G) / Real.sqrt (s : ℝ) ≤ 1 + ε * Real.sqrt ((r : ℝ) / (s : ℝ)) := hfrob
      _ ≤ 1 + ε * (1 / Real.sqrt (1 - ε ^ 2)) := by
        linarith [mul_le_mul_of_nonneg_left hsqrt_le hε0]
      _ = 1 + ε / Real.sqrt (1 - ε ^ 2) := by ring
  set T : ℝ := (q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))
  by_cases hT : T ≤ 0
  · have hnum : (1 - ε ^ 2) * (r : ℝ) * T ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1m_pos.le hr_pos.le) hT
    exact le_trans (div_nonpos_of_nonpos_of_nonneg hnum hqb_pos.le) (Nat.cast_nonneg R)
  · push Not at hT
    have hM_pos : 0 < frobeniusNorm (Z + G) / Real.sqrt (s : ℝ) := by
      have hhad := hadamard_det_frobenius_bound hs (Z + G)
      have hdpos : 0 < |(Z + G).det| := abs_pos.mpr hdet
      by_contra hle
      have h0 : frobeniusNorm (Z + G) / Real.sqrt (s : ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (div_nonneg (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _))
      rw [h0, zero_pow (by omega : s ≠ 0)] at hhad
      linarith
    have hlog_le : Real.logb 2 (frobeniusNorm (Z + G) / Real.sqrt (s : ℝ)) ≤
        Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2)) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hM_pos hM_le
    have hbase := atg_two_error_minor_rank_bound hs hq Z G Zint Gint hZ hG hrank hdet
    have hstep1 : (1 - ε ^ 2) * (r : ℝ) * T ≤
        (s : ℝ) * ((q : ℝ) - Real.logb 2 (frobeniusNorm (Z + G) / Real.sqrt (s : ℝ))) := by
      calc
        (1 - ε ^ 2) * (r : ℝ) * T ≤ (s : ℝ) * T :=
          mul_le_mul_of_nonneg_right hs_lb hT.le
        _ ≤ (s : ℝ) * ((q : ℝ) - Real.logb 2 (frobeniusNorm (Z + G) / Real.sqrt (s : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hs_pos.le
          linarith
    exact le_trans (div_le_div_of_nonneg_right hstep1 hqb_pos.le) hbase

/-! ### 2. Simultaneous Matrix Adelic Comparison & Concavity of First-Order Loss
    (OpenAI Paper 6: `Simultaneous-adelic-comparison`, Dec 14, 2026, Intro & Corollary `cor:A-first`) -/

/-- The scale-`λ` local rank loss at prime `p` for Smith invariant factors `d : Fin q → ℕ`:
`L_p(λ) = log(q / ∑_j p^(-λ v_p(d_j)))`. -/
noncomputable def matrixLocalLoss {q : ℕ} (d : Fin q → ℕ) (p : ℕ) (lam : ℝ) : ℝ :=
  Real.log ((q : ℝ) / ∑ j : Fin q, ((p : ℝ) ^ (-(lam * (d j).factorization p))))

/-- Local AM–GM bound at a single prime `p`:
`L_p(λ) ≤ (λ / q) * (∑_j v_p(d_j)) * log p`. -/
lemma matrixLocalLoss_le_avg_val {q : ℕ} (hq : 1 ≤ q) (d : Fin q → ℕ)
    {p : ℕ} (hp : p.Prime) {lam : ℝ} (_hlam : 0 < lam) :
    matrixLocalLoss d p lam ≤
      (lam / (q : ℝ)) * (∑ j : Fin q, ((d j).factorization p : ℝ)) * Real.log (p : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hterm_pos : ∀ j : Fin q, 0 < (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ))) :=
    fun j => Real.rpow_pos_of_pos hp_pos _
  have hsum_pos : 0 < ∑ j : Fin q, (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ))) :=
    Finset.sum_pos (fun j _ => hterm_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- AM–GM on the `q` positive numbers `p^(-λ v_p(d_j))`
  have hamgm :
      ∏ j : Fin q, ((p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ)))) ^ ((1 : ℝ) / (q : ℝ)) ≤
        ∑ j : Fin q, ((1 : ℝ) / (q : ℝ)) * (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ))) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (1 : ℝ) / (q : ℝ))
      (fun j => (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ))))
      (fun _ _ => by positivity)
      (by simp [hq_pos.ne'])
      (fun j _ => (hterm_pos j).le)
  have hlhs_eq :
      ∏ j : Fin q, ((p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ)))) ^ ((1 : ℝ) / (q : ℝ)) =
        (p : ℝ) ^ (-((lam / (q : ℝ)) * ∑ j : Fin q, ((d j).factorization p : ℝ))) := by
    have hstep : ∀ j : Fin q,
        ((p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ)))) ^ ((1 : ℝ) / (q : ℝ)) =
          (p : ℝ) ^ (-(lam / (q : ℝ) * ((d j).factorization p : ℝ))) := by
      intro j
      rw [← Real.rpow_mul hp_pos.le]
      congr 1; ring
    simp_rw [hstep]
    rw [← Real.rpow_sum_of_pos hp_pos]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hrhs_eq :
      ∑ j : Fin q, ((1 : ℝ) / (q : ℝ)) * (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ))) =
        (∑ j : Fin q, (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ)))) / (q : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rw [hlhs_eq, hrhs_eq] at hamgm
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp_pos _) hamgm
  rw [Real.log_rpow hp_pos, Real.log_div hsum_pos.ne' hq_pos.ne'] at hlog
  unfold matrixLocalLoss
  rw [Real.log_div hq_pos.ne' hsum_pos.ne']
  linarith

/-- **Theorem 13.5 (100% Unconditional ATG Core — OpenAI's Simultaneous Matrix Adelic Comparison
Inequality, `Simultaneous-adelic-comparison`, Dec 14, 2026, Introduction)**:
For ANY `q ≥ 1`, ANY positive Smith invariant factors `d : Fin q → ℕ` (`∀ j, 0 < d j`),
ANY finite set `S` of primes, and EVERY scale `λ > 0`:
`∑_{p ∈ S} log(q / ∑_j |d_j|_p^λ) ≤ (λ / q) * log(∏_j d_j)`.
In particular, if `∏_j d_j ≤ |det M|` for a real `q × q` matrix `M`, then by Hadamard
(`hadamard_det_frobenius_bound`),
`∑_{p ∈ S} log(q / ∑_j |d_j|_p^λ) ≤ λ * log ‖M‖_F` simultaneously for EVERY `λ > 0`! -/
theorem atg_simultaneous_matrix_adelic_comparison {q : ℕ} (hq : 1 ≤ q)
    (d : Fin q → ℕ) (hd : ∀ j, 0 < d j)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {lam : ℝ} (hlam : 0 < lam) :
    ∑ p ∈ S, matrixLocalLoss d p lam ≤
      (lam / (q : ℝ)) * Real.log ((∏ j : Fin q, d j : ℕ) : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    ∑ p ∈ S, matrixLocalLoss d p lam
      ≤ ∑ p ∈ S, (lam / (q : ℝ)) * (∑ j : Fin q, ((d j).factorization p : ℝ)) * Real.log (p : ℝ) :=
        Finset.sum_le_sum fun p hp => matrixLocalLoss_le_avg_val hq d (hS p hp) hlam
    _ = (lam / (q : ℝ)) * ∑ j : Fin q, ∑ p ∈ S, ((d j).factorization p : ℝ) * Real.log (p : ℝ) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
    _ ≤ (lam / (q : ℝ)) * ∑ j : Fin q, Real.log (d j : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun j _ => ?_
        -- `∏_{p ∈ S} p^(v_p(d j)) ∣ d j` via `Nat.factorization_le_iff_dvd`
        have hprod_ne : (∏ p ∈ S, p ^ ((d j).factorization p)) ≠ 0 :=
          (Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _).ne'
        have hdvd : (∏ p ∈ S, p ^ ((d j).factorization p)) ∣ d j := by
          rw [← Nat.factorization_le_iff_dvd hprod_ne (hd j).ne']
          intro r
          rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero),
              Finsupp.finsetSum_apply]
          have hterm : ∀ p ∈ S, (p ^ ((d j).factorization p)).factorization r =
              if p = r then (d j).factorization r else 0 := by
            intro p hp
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (hS p hp).factorization, Finsupp.single_apply]
            by_cases hpr : p = r
            · subst hpr; simp
            · simp [hpr]
          rw [Finset.sum_congr rfl hterm]
          by_cases hrS : r ∈ S
          · simp [Finset.sum_ite_eq', hrS]
          · simp [Finset.sum_ite_eq', hrS]
        have hle_nat : (∏ p ∈ S, p ^ ((d j).factorization p)) ≤ d j :=
          Nat.le_of_dvd (hd j) hdvd
        have hpos_prod : (0 : ℝ) < ((∏ p ∈ S, p ^ ((d j).factorization p) : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
        have hle_R : ((∏ p ∈ S, p ^ ((d j).factorization p) : ℕ) : ℝ) ≤ (d j : ℝ) := by
          exact_mod_cast hle_nat
        have hlog_le := Real.log_le_log hpos_prod hle_R
        have hlog_prod : Real.log ((∏ p ∈ S, p ^ ((d j).factorization p) : ℕ) : ℝ) =
            ∑ p ∈ S, ((d j).factorization p : ℝ) * Real.log (p : ℝ) := by
          push_cast
          rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero))]
          refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
        linarith
    _ = (lam / (q : ℝ)) * Real.log ((∏ j : Fin q, d j : ℕ) : ℝ) := by
        congr 1
        push_cast
        rw [Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (hd j).ne')]

/-- Combining `atg_simultaneous_matrix_adelic_comparison` with `hadamard_det_frobenius_bound`:
when `∏_j d_j ≤ |det M|` (`M ∈ M_{q×q}(ℝ)`), the total adelic rank loss at scale `λ` is at most
`λ * log ‖M‖_F` simultaneously across all primes and all scales `λ > 0`. -/
theorem atg_matrix_adelic_comparison_frobenius {q : ℕ} (hq : 1 ≤ q)
    (d : Fin q → ℕ) (hd : ∀ j, 0 < d j)
    (M : Matrix (Fin q) (Fin q) ℝ)
    (hminor : ((∏ j : Fin q, d j : ℕ) : ℝ) ≤ |M.det|)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {lam : ℝ} (hlam : 0 < lam) :
    ∑ p ∈ S, matrixLocalLoss d p lam ≤ lam * Real.log (frobeniusNorm M) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : (0 : ℝ) < ((∏ j : Fin q, d j : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ => hd j
  have hhad := hadamard_det_frobenius_bound hq M
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]
    norm_num
    exact_mod_cast hq
  have hM_le_frob : frobeniusNorm M / Real.sqrt (q : ℝ) ≤ frobeniusNorm M :=
    div_le_self (frobeniusNorm_nonneg M) hsqrt_ge
  have hprod_le_frob : ((∏ j : Fin q, d j : ℕ) : ℝ) ≤ (frobeniusNorm M) ^ q := by
    calc
      ((∏ j : Fin q, d j : ℕ) : ℝ) ≤ |M.det| := hminor
      _ ≤ (frobeniusNorm M / Real.sqrt (q : ℝ)) ^ q := hhad
      _ ≤ (frobeniusNorm M) ^ q :=
        pow_le_pow_left₀ (div_nonneg (frobeniusNorm_nonneg M) (Real.sqrt_nonneg _)) hM_le_frob q
  have hlog_le := Real.log_le_log hprod_pos hprod_le_frob
  rw [Real.log_pow] at hlog_le
  calc
    ∑ p ∈ S, matrixLocalLoss d p lam
      ≤ (lam / (q : ℝ)) * Real.log ((∏ j : Fin q, d j : ℕ) : ℝ) :=
        atg_simultaneous_matrix_adelic_comparison hq d hd S hS hlam
    _ ≤ (lam / (q : ℝ)) * ((q : ℝ) * Real.log (frobeniusNorm M)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = lam * Real.log (frobeniusNorm M) := by field_simp [hq_pos.ne']

/-- **Theorem 13.6 (100% Unconditional ATG Core — First-Order Scale Loss Concavity & Slope
Monotonicity, OpenAI `Simultaneous-adelic-comparison`, Dec 14, 2026, Corollary `cor:A-first`)**:
For every `q ≥ 1`, positive `d : Fin q → ℕ`, and prime `p`, the scale-dependent loss
`L(λ) = matrixLocalLoss d p λ` satisfies:
1. `L(0) = 0`, `0 ≤ L(λ)` for `λ ≥ 0`, and `L` is monotone nondecreasing on `[0, ∞)`;
2. `L` is **concave** on `ℝ`: `t * L(λ₁) + (1 - t) * L(λ₂) ≤ L(t * λ₁ + (1 - t) * λ₂)`
   for all `t ∈ [0, 1]`;
3. The normalized slope `L(λ) / λ` is **monotone nonincreasing** on `(0, ∞)`. -/
theorem atg_local_loss_monotone_and_concave {q : ℕ} (hq : 1 ≤ q) (d : Fin q → ℕ)
    {p : ℕ} (hp : p.Prime) :
    matrixLocalLoss d p 0 = 0 ∧
    (∀ lam, 0 ≤ lam → 0 ≤ matrixLocalLoss d p lam) ∧
    (∀ lam₁ lam₂, 0 ≤ lam₁ → lam₁ ≤ lam₂ →
      matrixLocalLoss d p lam₁ ≤ matrixLocalLoss d p lam₂) ∧
    (∀ lam₁ lam₂ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * matrixLocalLoss d p lam₁ + (1 - t) * matrixLocalLoss d p lam₂ ≤
        matrixLocalLoss d p (t * lam₁ + (1 - t) * lam₂)) ∧
    (∀ lam₁ lam₂, 0 < lam₁ → lam₁ ≤ lam₂ →
      matrixLocalLoss d p lam₂ / lam₂ ≤ matrixLocalLoss d p lam₁ / lam₁) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hsum_pos : ∀ lam : ℝ, 0 < ∑ j : Fin q, (p : ℝ) ^ (-(lam * ((d j).factorization p : ℝ))) :=
    fun lam => Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos hp_pos _)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- 1. `L(0) = 0`
  have hL0 : matrixLocalLoss d p 0 = 0 := by
    unfold matrixLocalLoss
    simp [hq_pos.ne']
  -- 2. Monotonicity on `ℝ` (in fact for all `lam₁ ≤ lam₂`!)
  have hmono : ∀ lam₁ lam₂ : ℝ, lam₁ ≤ lam₂ →
      matrixLocalLoss d p lam₁ ≤ matrixLocalLoss d p lam₂ := by
    intro lam₁ lam₂ hle
    unfold matrixLocalLoss
    apply Real.log_le_log (div_pos hq_pos (hsum_pos lam₁))
    apply div_le_div_of_nonneg_left hq_pos.le (hsum_pos lam₂)
    refine Finset.sum_le_sum fun j _ => ?_
    apply Real.rpow_le_rpow_of_exponent_le hp_ge1
    have hv : (0 : ℝ) ≤ ((d j).factorization p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hnonneg : ∀ lam, 0 ≤ lam → 0 ≤ matrixLocalLoss d p lam := fun lam hlam => by
    rw [← hL0]; exact hmono 0 lam hlam
  -- 3. Concavity via pointwise 2-term weighted AM–GM (= Hölder on `∑ p^(-λ v_j)`)
  have hconc : ∀ lam₁ lam₂ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * matrixLocalLoss d p lam₁ + (1 - t) * matrixLocalLoss d p lam₂ ≤
        matrixLocalLoss d p (t * lam₁ + (1 - t) * lam₂) := by
    intro lam₁ lam₂ t ht0 ht1
    set S₁ : ℝ := ∑ j : Fin q, (p : ℝ) ^ (-(lam₁ * ((d j).factorization p : ℝ)))
    set S₂ : ℝ := ∑ j : Fin q, (p : ℝ) ^ (-(lam₂ * ((d j).factorization p : ℝ)))
    set St : ℝ := ∑ j : Fin q, (p : ℝ) ^ (-((t * lam₁ + (1 - t) * lam₂) * ((d j).factorization p : ℝ)))
    have hS1 : 0 < S₁ := hsum_pos lam₁
    have hS2 : 0 < S₂ := hsum_pos lam₂
    have hSt : 0 < St := hsum_pos (t * lam₁ + (1 - t) * lam₂)
    have hholder : St ≤ S₁ ^ t * S₂ ^ (1 - t) := by
      have hdiv_le : St / (S₁ ^ t * S₂ ^ (1 - t)) ≤ 1 := by
        have hstep : St / (S₁ ^ t * S₂ ^ (1 - t)) =
            ∑ j : Fin q,
              ((p : ℝ) ^ (-(lam₁ * ((d j).factorization p : ℝ))) / S₁) ^ t *
              ((p : ℝ) ^ (-(lam₂ * ((d j).factorization p : ℝ))) / S₂) ^ (1 - t) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le hS1.le,
            Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le hS2.le,
            ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le,
            div_mul_div_comm, ← Real.rpow_add hp_pos]
          congr 2; ring
        rw [hstep]
        calc
          ∑ j : Fin q,
              ((p : ℝ) ^ (-(lam₁ * ((d j).factorization p : ℝ))) / S₁) ^ t *
              ((p : ℝ) ^ (-(lam₂ * ((d j).factorization p : ℝ))) / S₂) ^ (1 - t)
            ≤ ∑ j : Fin q,
                (t * ((p : ℝ) ^ (-(lam₁ * ((d j).factorization p : ℝ))) / S₁) +
                 (1 - t) * ((p : ℝ) ^ (-(lam₂ * ((d j).factorization p : ℝ))) / S₂)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact Real.geom_mean_le_arith_mean2_weighted ht0 (by linarith)
                (div_nonneg (Real.rpow_pos_of_pos hp_pos _).le hS1.le)
                (div_nonneg (Real.rpow_pos_of_pos hp_pos _).le hS2.le) (by ring)
          _ = t * (∑ j : Fin q, (p : ℝ) ^ (-(lam₁ * ((d j).factorization p : ℝ))) / S₁) +
              (1 - t) * (∑ j : Fin q, (p : ℝ) ^ (-(lam₂ * ((d j).factorization p : ℝ))) / S₂) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = t * (S₁ / S₁) + (1 - t) * (S₂ / S₂) := by
              rw [← Finset.sum_div, ← Finset.sum_div]
          _ = 1 := by rw [div_self hS1.ne', div_self hS2.ne']; ring
      have hden_pos : 0 < S₁ ^ t * S₂ ^ (1 - t) :=
        mul_pos (Real.rpow_pos_of_pos hS1 _) (Real.rpow_pos_of_pos hS2 _)
      exact (div_le_one hden_pos).mp hdiv_le
    have hlog := Real.log_le_log hSt hholder
    rw [Real.log_mul (Real.rpow_pos_of_pos hS1 _).ne' (Real.rpow_pos_of_pos hS2 _).ne',
      Real.log_rpow hS1, Real.log_rpow hS2] at hlog
    unfold matrixLocalLoss
    rw [Real.log_div hq_pos.ne' hS1.ne', Real.log_div hq_pos.ne' hS2.ne',
      Real.log_div hq_pos.ne' hSt.ne']
    nlinarith
  -- 4. Nonincreasing slope `L(λ) / λ` on `(0, ∞)` from concavity + `L(0) = 0`
  have hslope : ∀ lam₁ lam₂, 0 < lam₁ → lam₁ ≤ lam₂ →
      matrixLocalLoss d p lam₂ / lam₂ ≤ matrixLocalLoss d p lam₁ / lam₁ := by
    intro lam₁ lam₂ h1 h12
    have h2 : 0 < lam₂ := lt_of_lt_of_le h1 h12
    have ht0 : 0 ≤ lam₁ / lam₂ := div_nonneg h1.le h2.le
    have ht1 : lam₁ / lam₂ ≤ 1 := (div_le_one h2).mpr h12
    have hc := hconc lam₂ 0 (lam₁ / lam₂) ht0 ht1
    rw [hL0, mul_zero, add_zero, div_mul_cancel₀ _ h2.ne', add_zero] at hc
    rw [div_le_div_iff₀ h2 h1]
    have hmul := mul_le_mul_of_nonneg_right hc h2.le
    have hcancel : lam₁ / lam₂ * matrixLocalLoss d p lam₂ * lam₂ =
        lam₁ * matrixLocalLoss d p lam₂ := by field_simp [h2.ne']
    linarith
  exact ⟨hL0, hnonneg, fun l1 l2 _ h => hmono l1 l2 h, hconc, hslope⟩

/-! ### 3. OpenAI ERH §2.1 Multi-Prime Vandermonde Determinant Inequality
    (OpenAI Paper 5: `The-extended-Riemann-hypothesis`, Dec 11, 2026, Eq. `r:vandermonde-bound`) -/

/-- Exact Vandermonde integer product `∏_{0 ≤ i < j ≤ M} (y j - y i)`. -/
def vandermondeProd (M : ℕ) (y : Fin (M + 1) → ℤ) : ℤ :=
  ∏ i : Fin (M + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j), (y j - y i)

/-- Combinatorial lower bound: for any `m` elements distributed into `p ≥ 1` buckets
(`∑_{r < p} c r = m`), the number of same-bucket unordered pairs `∑_{r < p} c r * (c r - 1) / 2`
is at least `∑_{j ∈ range m} (j / p)`. -/
lemma sum_choose_two_ge_sum_div (p : ℕ) (hp : 1 ≤ p) :
    ∀ m : ℕ, ∀ c : Fin p → ℕ, (∑ r : Fin p, c r) = m →
      ∑ j ∈ Finset.range m, (j / p) ≤ ∑ r : Fin p, (c r).choose 2 := by
  intro m
  induction m with
  | zero =>
    intro c _
    simp
  | succ m ih =>
    intro c hsum
    -- Pick a bucket `r₀` attaining the maximum of `c r`
    have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ c hne
    have hr₀_ge : m / p + 1 ≤ c r₀ := by
      have hle : m + 1 ≤ p * c r₀ := by
        calc
          m + 1 = ∑ r : Fin p, c r := hsum.symm
          _ ≤ ∑ _r : Fin p, c r₀ := Finset.sum_le_sum fun r _ => hr₀_max r (Finset.mem_univ r)
          _ = p * c r₀ := by simp
      have hdiv : m / p < c r₀ := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
      omega
    have hr₀_pos : 1 ≤ c r₀ := le_trans (Nat.le_add_left 1 (m / p)) hr₀_ge
    let c' : Fin p → ℕ := Function.update c r₀ (c r₀ - 1)
    have hsum' : ∑ r : Fin p, c' r = m := by
      have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ r₀)
      have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ r₀)
      have hrest : ∑ r ∈ Finset.univ.erase r₀, c' r = ∑ r ∈ Finset.univ.erase r₀, c r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ c
      have hc'r0 : c' r₀ = c r₀ - 1 := Function.update_self r₀ _ c
      rw [hc'r0, hrest] at h2
      omega
    have hih := ih c' hsum'
    rw [Finset.sum_range_succ]
    have hdiff : ∑ r : Fin p, (c r).choose 2 = (∑ r : Fin p, (c' r).choose 2) + (c r₀ - 1) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun r => (c r).choose 2) (Finset.mem_univ r₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun r => (c' r).choose 2) (Finset.mem_univ r₀)
      have hrest : ∑ r ∈ Finset.univ.erase r₀, (c' r).choose 2 =
          ∑ r ∈ Finset.univ.erase r₀, (c r).choose 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        dsimp only [c']
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr) _ c]
      have hc'r0 : c' r₀ = c r₀ - 1 := Function.update_self r₀ _ c
      have hstep : (c r₀).choose 2 = (c r₀ - 1).choose 2 + (c r₀ - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c r₀ ≠ 0)
        rw [hk, Nat.succ_sub_one, Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.add_comm k (k.choose 2)
      rw [hc'r0, hrest] at h2
      omega
    omega

/-- **Theorem 13.7 (100% Unconditional ERH Core — Exact Multi-Prime Vandermonde Divisibility,
OpenAI `The-extended-Riemann-hypothesis`, Dec 11, 2026, §2.1)**:
For EVERY `M ≥ 0`, EVERY sequence of `M + 1` integers `y : Fin (M + 1) → ℤ`, and EVERY prime `p`:
`p ^ (∑_{j=1}^M ⌊j / p⌋) ∣ ∏_{0 ≤ i < j ≤ M} (y j - y i)`. -/
theorem erh_vandermonde_prime_pow_dvd (M : ℕ) (y : Fin (M + 1) → ℤ) {p : ℕ} (hp : p.Prime) :
    ((p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p)) ∣ vandermondeProd M y := by
  -- Map each index `i` to its residue bucket `((y i % p).toNat) : Fin p`
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  let bucket : Fin (M + 1) → Fin p := fun i =>
    ⟨(y i % (p : ℤ)).toNat, by
      have h0 : 0 ≤ y i % (p : ℤ) := Int.emod_nonneg (y i) hp_pos.ne'
      have hlt : y i % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos (y i) hp_pos
      omega⟩
  have hsame_dvd : ∀ i j : Fin (M + 1), bucket i = bucket j → (p : ℤ) ∣ (y j - y i) := by
    intro i j heq
    have hval : (y i % (p : ℤ)).toNat = (y j % (p : ℤ)).toNat := congrArg Fin.val heq
    have hi0 : 0 ≤ y i % (p : ℤ) := Int.emod_nonneg _ hp_pos.ne'
    have hj0 : 0 ≤ y j % (p : ℤ) := Int.emod_nonneg _ hp_pos.ne'
    have hmod : y i % (p : ℤ) = y j % (p : ℤ) := by omega
    exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  -- Count pairs `(i, j)` with `i < j` and `bucket i = bucket j`
  let pairs : Finset (Fin (M + 1) × Fin (M + 1)) :=
    Finset.univ.filter fun q => q.1 < q.2
  let goodPairs : Finset (Fin (M + 1) × Fin (M + 1)) :=
    pairs.filter fun q => bucket q.1 = bucket q.2
  have hprod_eq : vandermondeProd M y = ∏ q ∈ pairs, (y q.2 - y q.1) := by
    unfold vandermondeProd pairs
    rw [Finset.prod_filter]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_filter]
  have hdvd_good : ((p : ℤ) ^ goodPairs.card) ∣ ∏ q ∈ goodPairs, (y q.2 - y q.1) := by
    calc
      (p : ℤ) ^ goodPairs.card = ∏ _q ∈ goodPairs, (p : ℤ) := by simp
      _ ∣ ∏ q ∈ goodPairs, (y q.2 - y q.1) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
          hsame_dvd q.1 q.2 (Finset.mem_filter.mp hq).2
  have hdvd_pairs : (∏ q ∈ goodPairs, (y q.2 - y q.1)) ∣ ∏ q ∈ pairs, (y q.2 - y q.1) :=
    Finset.prod_dvd_prod_of_subset goodPairs pairs _ (Finset.filter_subset _ _)
  -- Count `goodPairs.card = ∑ r : Fin p, (bucket_set r).card.choose 2`
  let c : Fin p → ℕ := fun r => (Finset.univ.filter fun i : Fin (M + 1) => bucket i = r).card
  have hsum_c : ∑ r : Fin p, c r = M + 1 := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := bucket) (s := (Finset.univ : Finset (Fin (M + 1))))
      (t := (Finset.univ : Finset (Fin p))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart.symm
  have hgood_card : goodPairs.card = ∑ r : Fin p, (c r).choose 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun q : Fin (M + 1) × Fin (M + 1) => bucket q.1)
      (s := goodPairs) (t := (Finset.univ : Finset (Fin p))) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ => ?_
    set Br : Finset (Fin (M + 1)) := Finset.univ.filter fun i => bucket i = r
    have hbij : (goodPairs.filter fun q => bucket q.1 = r).card = (Br.offDiag.filter fun q => q.1 < q.2).card := by
      congr 1
      ext ⟨i, j⟩
      simp only [goodPairs, pairs, Br, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hij, hbij⟩, hbi⟩
        exact ⟨⟨hbi, hbij.symm.trans hbi, ne_of_lt hij⟩, hij⟩
      · rintro ⟨⟨hbi, hbj, _⟩, hij⟩
        exact ⟨⟨hij, hbi.trans hbj.symm⟩, hbi⟩
    rw [hbij]
    -- `|{q ∈ Br ×ˢ Br : q.1 < q.2}| = Br.card.choose 2`
    have h2 : 2 * (Br.offDiag.filter fun q => q.1 < q.2).card = Br.card * (Br.card - 1) := by
      have hdisj : Disjoint (Br.offDiag.filter fun q => q.1 < q.2)
          (Br.offDiag.filter fun q => q.2 < q.1) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        exact lt_asymm a b
      have hunion : (Br.offDiag.filter fun q => q.1 < q.2) ∪
          (Br.offDiag.filter fun q => q.2 < q.1) = Br.offDiag := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · rintro ⟨hi, hj, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨hi, hj, hne⟩, hlt⟩
          · exact Or.inr ⟨⟨hi, hj, hne⟩, hgt⟩
      have hswap : (Br.offDiag.filter fun q => q.2 < q.1).card =
          (Br.offDiag.filter fun q => q.1 < q.2).card := by
        refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
        · intro ⟨i, j⟩ h
          simp only [Finset.mem_filter, Finset.mem_offDiag] at h ⊢
          exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩
        · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro ⟨i, j⟩ h
          simp only [Finset.mem_filter, Finset.mem_offDiag] at h ⊢
          exact ⟨(j, i), ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩, rfl⟩
      have hcard_off : Br.offDiag.card = Br.card * Br.card - Br.card :=
        Finset.offDiag_card Br
      have hcard_sum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hswap, hcard_off] at hcard_sum
      have hmul_sub : Br.card * (Br.card - 1) = Br.card * Br.card - Br.card := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hch : Br.card.choose 2 = Br.card * (Br.card - 1) / 2 := Nat.choose_two_right Br.card
    rw [show c r = Br.card from rfl, hch]
    omega
  have hbound : ∑ j ∈ Finset.Icc 1 M, j / p ≤ goodPairs.card := by
    rw [hgood_card]
    have hrange : ∑ j ∈ Finset.Icc 1 M, j / p = ∑ j ∈ Finset.range (M + 1), j / p := by
      have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rw [hrange]
    exact sum_choose_two_ge_sum_div p hp.pos (M + 1) c hsum_c
  rw [hprod_eq]
  exact dvd_trans (pow_dvd_pow (p : ℤ) hbound) (dvd_trans hdvd_good hdvd_pairs)

/-- **Theorem 13.8 (100% Unconditional ERH Core — OpenAI's "One Determinant for All Primes"
Inequality, `The-extended-Riemann-hypothesis`, Dec 11, 2026, §2.1 Eq. `r:vandermonde-bound`)**:
For every `M ≥ 1`, `H ≥ 1`, and pairwise distinct integers `y : Fin (M + 1) → ℤ` in `[0, H]`,
`∑_{p ≤ M, p prime} (∑_{j=1}^M ⌊j / p⌋) * log p ≤ log |∏_{0 ≤ i < j ≤ M} (y j - y i)| ≤ C(M + 1, 2) * log H`. -/
theorem erh_vandermonde_all_primes_log_bound (M H : ℕ) (_hH : 1 ≤ H)
    (y : Fin (M + 1) → ℤ) (hinj : Function.Injective y)
    (hy0 : ∀ i, 0 ≤ y i) (hyH : ∀ i, y i ≤ (H : ℤ)) :
    (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
        ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      Real.log (|(vandermondeProd M y : ℝ)|) ∧
    Real.log (|(vandermondeProd M y : ℝ)|) ≤
      ((M + 1).choose 2 : ℝ) * Real.log (H : ℝ) := by
  -- Nonvanishing of the Vandermonde product
  have hv_ne : vandermondeProd M y ≠ 0 := by
    unfold vandermondeProd
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    exact sub_ne_zero.mpr fun heq => (ne_of_lt hlt) (hinj heq.symm)
  have hv_abs_pos : (0 : ℝ) < |(vandermondeProd M y : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr hv_ne)
  constructor
  · -- Lower bound: coprime product of prime powers divides `vandermondeProd M y`
    set Pset := (Finset.Icc 1 M).filter Nat.Prime
    have hcop : Set.Pairwise (Pset : Set ℕ) fun p₁ p₂ =>
        IsCoprime ((p₁ : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p₁))
                  ((p₂ : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p₂)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      have h1 : p₁.Prime := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.Prime := (Finset.mem_filter.mp hp₂).2
      have hnc : Nat.Coprime p₁ p₂ :=
        h1.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp hd)
      have hic : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hnc)
      exact hic.pow
    have hdvd_all : (∏ p ∈ Pset, (p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p)) ∣ vandermondeProd M y :=
      Finset.prod_dvd_of_coprime hcop fun p hp =>
        erh_vandermonde_prime_pow_dvd M y (Finset.mem_filter.mp hp).2
    have hle_int : (∏ p ∈ Pset, (p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p)) ≤ |vandermondeProd M y| := by
      have hdvd_abs : (∏ p ∈ Pset, (p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p)) ∣ |vandermondeProd M y| := by
        rcases le_or_gt 0 (vandermondeProd M y) with hnn | hneg
        · rwa [abs_of_nonneg hnn]
        · rw [abs_of_neg hneg]; exact dvd_neg.mpr hdvd_all
      exact Int.le_of_dvd (abs_pos.mpr hv_ne) hdvd_abs
    have hpos_prod_R : (0 : ℝ) < ((∏ p ∈ Pset, (p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p) : ℤ) : ℝ) := by
      push_cast
      exact Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos) _
    have hlog := Real.log_le_log hpos_prod_R (by exact_mod_cast hle_int :
      ((∏ p ∈ Pset, (p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p) : ℤ) : ℝ) ≤ |(vandermondeProd M y : ℝ)|)
    have hlhs : Real.log ((∏ p ∈ Pset, (p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p) : ℤ) : ℝ) =
        ∑ p ∈ Pset, ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      push_cast
      rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      rfl
    linarith
  · -- Upper bound: every factor `|y j - y i| ≤ H` and there are `(M + 1).choose 2` pairs
    have habs_le : |(vandermondeProd M y : ℝ)| ≤ (H : ℝ) ^ ((M + 1).choose 2) := by
      have hcard_pairs : (∑ i : Fin (M + 1), (Finset.univ.filter (fun j : Fin (M + 1) => i < j)).card) =
          (M + 1).choose 2 := by
        have hstep : ∀ i : Fin (M + 1),
            (Finset.univ.filter (fun j : Fin (M + 1) => i < j)).card = M - i.1 := by
          intro i
          rw [← Finset.card_range (M - i.1)]
          refine Finset.card_bij (fun (j : Fin (M + 1)) _ => j.1 - (i.1 + 1)) ?_ ?_ ?_
          · intro j hj
            have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          · intro j1 hj1 j2 hj2 heq
            have h1 : i.1 < j1.1 := (Finset.mem_filter.mp hj1).2
            have h2 : i.1 < j2.1 := (Finset.mem_filter.mp hj2).2
            apply Fin.ext; omega
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            exact ⟨⟨i.1 + 1 + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              show i.1 < i.1 + 1 + t; omega⟩, by dsimp; omega⟩
        simp_rw [hstep]
        rw [Fin.sum_univ_eq_sum_range (fun k => M - k)]
        have hrev : ∑ k ∈ Finset.range (M + 1), (M - k) = ∑ k ∈ Finset.range (M + 1), k := by
          have := Finset.sum_range_reflect (fun k => k) (M + 1)
          simpa using this
        rw [hrev, Finset.sum_range_id, Nat.choose_two_right]
      have hnat_le : (vandermondeProd M y).natAbs ≤ H ^ ((M + 1).choose 2) := by
        calc
          (vandermondeProd M y).natAbs
            = ∏ i : Fin (M + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j),
                (y j - y i).natAbs := by
              unfold vandermondeProd
              change Int.natAbsHom (∏ i : Fin (M + 1),
                ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j), (y j - y i)) = _
              rw [map_prod Int.natAbsHom]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [map_prod Int.natAbsHom]
              rfl
          _ ≤ ∏ i : Fin (M + 1), ∏ _j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j),
                H := by
              refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => ?_
              have hi0 := hy0 i
              have hj0 := hy0 j
              have hiH := hyH i
              have hjH := hyH j
              omega
          _ = ∏ i : Fin (M + 1), H ^ (Finset.univ.filter (fun j : Fin (M + 1) => i < j)).card := by
              refine Finset.prod_congr rfl fun i _ => by simp
          _ = H ^ (∑ i : Fin (M + 1), (Finset.univ.filter (fun j : Fin (M + 1) => i < j)).card) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = H ^ ((M + 1).choose 2) := by rw [hcard_pairs]
      have hcast_abs : |(vandermondeProd M y : ℝ)| = ((vandermondeProd M y).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        simp
      rw [hcast_abs]
      exact_mod_cast hnat_le
    have hlog := Real.log_le_log hv_abs_pos habs_le
    rw [Real.log_pow] at hlog
    exact hlog

/-! ### 4. OpenAI Family 385 Two-Layer Spectral Gain Function `b_T(c, d)`
    (OpenAI Paper 7: `Absolute-spectral-height-inequalities-on-the-projective-line`, Dec 14, 2026,
    Theorem `thm:opening`) -/

/-- OpenAI's exact two-layer Fontaine `A_inf/(ξ²)` spectral gain function (`thm:opening`):
`b_T(c, d) = d - (max(√(T * max(d, 0)) - √(2c - d), 0))² / (T - 1)`. -/
noncomputable def spectralTwoLayerGain (T c d : ℝ) : ℝ :=
  d - (max (Real.sqrt (T * max d 0) - Real.sqrt (2 * c - d)) 0) ^ 2 / (T - 1)

/-- **Theorem 13.9 (100% Unconditional Family 385 Core — Exact Properties of `b_T(c, d)`)**:
1. **Simple-prime vanishing (`v_p = 1 ⟹ d = 0`)**: `b_T(c, 0) = 0` for all `T > 1, c ≥ 0`.
2. **Exact saturation criterion**: for `T > 1`, `0 ≤ d ≤ c`, `b_T(c, d) = d ↔ (T + 1) * d ≤ 2 * c`.
3. **Exact full gain on double and triple primes**:
   `b_2(2 log p, log p) = log p`, `b_3(2 log p, log p) = log p`, and `b_2(3 log p, 2 log p) = 2 log p`.
4. **Strict positivity for EVERY multiplicity `m ≥ 2`** at `T = 2`:
   `0 < b_2(m * log p, (m - 1) * log p) ≤ (m - 1) * log p` for every prime `p` and `m ≥ 2`. -/
theorem spectralTwoLayerGain_properties :
    (∀ T c : ℝ, 1 < T → 0 ≤ c → spectralTwoLayerGain T c 0 = 0) ∧
    (∀ T c d : ℝ, 1 < T → 0 ≤ d → d ≤ c →
      (spectralTwoLayerGain T c d = d ↔ (T + 1) * d ≤ 2 * c)) ∧
    (∀ p : ℕ, p.Prime →
      spectralTwoLayerGain 2 (2 * Real.log (p : ℝ)) (Real.log (p : ℝ)) = Real.log (p : ℝ) ∧
      spectralTwoLayerGain 3 (2 * Real.log (p : ℝ)) (Real.log (p : ℝ)) = Real.log (p : ℝ) ∧
      spectralTwoLayerGain 2 (3 * Real.log (p : ℝ)) (2 * Real.log (p : ℝ)) = 2 * Real.log (p : ℝ)) ∧
    (∀ p m : ℕ, p.Prime → 2 ≤ m →
      0 < spectralTwoLayerGain 2 ((m : ℝ) * Real.log (p : ℝ)) (((m - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ∧
      spectralTwoLayerGain 2 ((m : ℝ) * Real.log (p : ℝ)) (((m - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
  -- Part 1: simple-prime vanishing
  have h1 : ∀ T c : ℝ, 1 < T → 0 ≤ c → spectralTwoLayerGain T c 0 = 0 := by
    intro T c hT hc
    unfold spectralTwoLayerGain
    have hsub : Real.sqrt (T * max (0 : ℝ) 0) - Real.sqrt (2 * c - 0) ≤ 0 := by
      simp only [max_self, mul_zero, Real.sqrt_zero, sub_zero, zero_sub, Left.neg_nonpos_iff]
      exact Real.sqrt_nonneg _
    rw [max_eq_right hsub]
    simp
  -- Part 2: exact saturation criterion
  have h2 : ∀ T c d : ℝ, 1 < T → 0 ≤ d → d ≤ c →
      (spectralTwoLayerGain T c d = d ↔ (T + 1) * d ≤ 2 * c) := by
    intro T c d hT hd hdc
    unfold spectralTwoLayerGain
    have hT1 : 0 < T - 1 := by linarith
    rw [max_eq_left hd]
    constructor
    · intro heq
      have hdiv0 : (max (Real.sqrt (T * d) - Real.sqrt (2 * c - d)) 0) ^ 2 / (T - 1) = 0 := by
        linarith
      have hsq0 : (max (Real.sqrt (T * d) - Real.sqrt (2 * c - d)) 0) ^ 2 = 0 := by
        rwa [div_eq_zero_iff, or_iff_left hT1.ne'] at hdiv0
      have hmax0 : max (Real.sqrt (T * d) - Real.sqrt (2 * c - d)) 0 = 0 :=
        sq_eq_zero_iff.mp hsq0
      have hle_sqrt : Real.sqrt (T * d) ≤ Real.sqrt (2 * c - d) := by
        have := le_max_left (Real.sqrt (T * d) - Real.sqrt (2 * c - d)) 0
        linarith
      have hsq_le := (Real.sqrt_le_sqrt_iff (by linarith : 0 ≤ 2 * c - d)).mp hle_sqrt
      linarith
    · intro hle
      have hsq_le : Real.sqrt (T * d) ≤ Real.sqrt (2 * c - d) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [max_eq_right (by linarith : Real.sqrt (T * d) - Real.sqrt (2 * c - d) ≤ 0)]
      simp
  -- Part 3: exact double and triple prime saturation
  have h3 : ∀ p : ℕ, p.Prime →
      spectralTwoLayerGain 2 (2 * Real.log (p : ℝ)) (Real.log (p : ℝ)) = Real.log (p : ℝ) ∧
      spectralTwoLayerGain 3 (2 * Real.log (p : ℝ)) (Real.log (p : ℝ)) = Real.log (p : ℝ) ∧
      spectralTwoLayerGain 2 (3 * Real.log (p : ℝ)) (2 * Real.log (p : ℝ)) = 2 * Real.log (p : ℝ) := by
    intro p hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    refine ⟨(h2 2 _ _ (by norm_num) hlp.le (by linarith)).mpr (by linarith),
            (h2 3 _ _ (by norm_num) hlp.le (by linarith)).mpr (by linarith),
            (h2 2 _ _ (by norm_num) (by linarith) (by linarith)).mpr (by linarith)⟩
  -- Part 4: strict positivity at `T = 2` for all `m ≥ 2`
  have h4 : ∀ p m : ℕ, p.Prime → 2 ≤ m →
      0 < spectralTwoLayerGain 2 ((m : ℝ) * Real.log (p : ℝ)) (((m - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ∧
      spectralTwoLayerGain 2 ((m : ℝ) * Real.log (p : ℝ)) (((m - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p m hp hm
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    set L : ℝ := Real.log (p : ℝ)
    set d : ℝ := ((m - 1 : ℕ) : ℝ) * L
    set c : ℝ := (m : ℝ) * L
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      simp
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hd_pos : 0 < d := by
      have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by rw [hm1_cast]; linarith
      exact mul_pos (by linarith) hlp
    have hdc : d ≤ c := by
      simp only [d, c, hm1_cast]; nlinarith
    have hupper : spectralTwoLayerGain 2 c d ≤ d := by
      unfold spectralTwoLayerGain
      have : 0 ≤ (max (Real.sqrt (2 * max d 0) - Real.sqrt (2 * c - d)) 0) ^ 2 / (2 - 1) := by
        positivity
      linarith
    refine ⟨?_, hupper⟩
    by_cases hsat : (2 + 1) * d ≤ 2 * c
    · rw [(h2 2 c d (by norm_num) hd_pos.le hdc).mpr hsat]
      exact hd_pos
    · push Not at hsat
      unfold spectralTwoLayerGain
      rw [max_eq_left hd_pos.le]
      have hpos_diff : 0 ≤ Real.sqrt (2 * d) - Real.sqrt (2 * c - d) := by
        have : 2 * c - d ≤ 2 * d := by linarith
        linarith [Real.sqrt_le_sqrt this]
      rw [max_eq_left hpos_diff]
      norm_num
      have h2cd_nonneg : 0 ≤ 2 * c - d := by linarith
      have h2d_nonneg : 0 ≤ 2 * d := by linarith
      have hexp : (Real.sqrt (2 * d) - Real.sqrt (2 * c - d)) ^ 2 =
          2 * d + (2 * c - d) - 2 * Real.sqrt (2 * d * (2 * c - d)) := by
        rw [sub_sq, Real.sq_sqrt h2d_nonneg, Real.sq_sqrt h2cd_nonneg,
          Real.sqrt_mul h2d_nonneg]
        ring
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hexp]
      have hquad : c ^ 2 < 2 * d * (2 * c - d) := by
        simp only [c, d, hm1_cast]
        have hdiff : 2 * (((m : ℝ) - 1) * L) * (2 * ((m : ℝ) * L) - ((m : ℝ) - 1) * L) -
            ((m : ℝ) * L) ^ 2 = (((m : ℝ) ^ 2 - 2) * L ^ 2) := by ring
        have hpos_m : (0 : ℝ) < (m : ℝ) ^ 2 - 2 := by nlinarith
        have hpos_L2 : 0 < L ^ 2 := sq_pos_of_pos hlp
        nlinarith [mul_pos hpos_m hpos_L2]
      have hsqrt_gt : c < Real.sqrt (2 * d * (2 * c - d)) := by
        rw [Real.lt_sqrt (by positivity : 0 ≤ c)]
        exact hquad
      linarith
  exact ⟨h1, h2, h3, h4⟩

end CoreATGEngines

/-! ============================================================================
    PART II: 100% PURE-MATHLIB UNCONDITIONAL NEW BREAKTHROUGHS ON ERDŐS #677
    ============================================================================ -/

section UnconditionalErdos677Breakthroughs

open ATGBreakthroughs.Path11 ATGBreakthroughs.Path12

/-! ### 5. Exact Block-Excess Prime-Valuation Formula, Exact Divisibility Sandwich
    `blockCofactor n k ∣ blockLcm 0 k / k`, and Periodicity mod `L_k` -/

/-- Exact count of multiples of `d ≥ 1` in the consecutive block `Icc (n + 1) (n + k)`. -/
lemma card_Icc_dvd_eq (n k : ℕ) {d : ℕ} (_hd : 1 ≤ d) :
    ((Finset.Icc (n + 1) (n + k)).filter (fun x => d ∣ x)).card = (n + k) / d - n / d := by
  induction k with
  | zero =>
    have hempty : Finset.Icc (n + 1) (n + 0) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty]
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (n + 1) (n + (k + 1)) =
        insert (n + k + 1) (Finset.Icc (n + 1) (n + k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + k + 1 ∉ Finset.Icc (n + 1) (n + k) := by
      simp only [Finset.mem_Icc]; omega
    have hdiv_step : (n + (k + 1)) / d = (n + k) / d + if d ∣ (n + k + 1) then 1 else 0 := by
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      exact Nat.succ_div
    have hdiv_le : n / d ≤ (n + k) / d := Nat.div_le_div_right (Nat.le_add_right n k)
    rw [hsplit, Finset.filter_insert]
    by_cases hdv : d ∣ (n + k + 1)
    · simp only [hdv, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1),
        ih, hdiv_step]
      simp only [hdv, ↓reduceIte]
      omega
    · simp only [hdv, ↓reduceIte]
      rw [ih, hdiv_step]
      simp only [hdv, ↓reduceIte]
      omega

/-- Prime-power counting representation of `x.factorization p` for any `x ≥ 1` and `R ≥ log_p x`. -/
lemma factorization_eq_card_Icc_pow_dvd {p x R : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hR : x.factorization p ≤ R) :
    x.factorization p = ((Finset.Icc 1 R).filter (fun r => p ^ r ∣ x)).card := by
  have hset : (Finset.Icc 1 R).filter (fun r => p ^ r ∣ x) =
      Finset.Icc 1 (x.factorization p) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hx]
    omega
  rw [hset, Nat.card_Icc]
  omega

/-- **Theorem 13.10 (100% Unconditional — Exact Prime-Valuation Formula for Block Defect `D(n, k)`)**:
For EVERY `n ≥ 0`, EVERY `k ≥ 1`, and EVERY prime `p`:
`(blockDefect n k).factorization p = ∑ r ∈ Icc 1 (Nat.log p k), (((n + k) / p^r - n / p^r) - 1)`.
Every term is strictly nonnegative (since `p^r ≤ k ⟹ (n + k) / p^r - n / p^r ≥ k / p^r ≥ 1`),
and every `p^r > k` contributes identically zero. -/
theorem erdos677_blockDefect_factorization_exact (n : ℕ) {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    (blockDefect n k).factorization p =
      ∑ r ∈ Finset.Icc 1 (Nat.log p k), (((n + k) / p ^ r - n / p ^ r) - 1) := by
  set R : ℕ := max (Nat.log p (n + k)) (Nat.log p k)
  have hM_ne : blockLcm n k ≠ 0 := (blockLcm_pos n k).ne'
  have hP_ne : blockProd n k ≠ 0 := (blockProd_pos n k).ne'
  have hD_ne : blockDefect n k ≠ 0 := (blockDefect_pos n k).ne'
  -- Step 1: `(blockProd n k).factorization p = ∑ r ∈ Icc 1 R, ((n + k)/p^r - n/p^r)`
  have hP_fact : (blockProd n k).factorization p =
      ∑ r ∈ Finset.Icc 1 R, ((n + k) / p ^ r - n / p ^ r) := by
    have hprod_sum : (blockProd n k).factorization p =
        ∑ x ∈ Finset.Icc (n + 1) (n + k), x.factorization p := by
      unfold blockProd
      rw [Nat.factorization_prod (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega)]
      simp [Finsupp.finsetSum_apply]
    rw [hprod_sum]
    have hterm : ∀ x ∈ Finset.Icc (n + 1) (n + k),
        x.factorization p = ∑ r ∈ Finset.Icc 1 R, if p ^ r ∣ x then 1 else 0 := by
      intro x hx
      have hx_b := Finset.mem_Icc.mp hx
      have hx_ne : x ≠ 0 := by omega
      have hfx_le : x.factorization p ≤ R := by
        have hpow_le : p ^ (x.factorization p) ≤ n + k :=
          le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x p)) hx_b.2
        have hpow_lt : p ^ (x.factorization p) < p ^ (Nat.log p (n + k) + 1) :=
          lt_of_le_of_lt hpow_le (Nat.lt_pow_succ_log_self hp.one_lt (n + k))
        have hlt : x.factorization p < Nat.log p (n + k) + 1 :=
          (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
        exact le_trans (Nat.lt_succ_iff.mp hlt) (le_max_left _ _)
      rw [factorization_eq_card_Icc_pow_dvd hp hx_ne hfx_le, Finset.card_filter]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.card_filter, card_Icc_dvd_eq n k (pow_pos hp.pos r)]
  -- Step 2: `(blockLcm n k).factorization p = ∑ r ∈ Icc 1 R, if 1 ≤ (n+k)/p^r - n/p^r then 1 else 0`
  have hM_fact : (blockLcm n k).factorization p =
      ∑ r ∈ Finset.Icc 1 R, if 1 ≤ (n + k) / p ^ r - n / p ^ r then 1 else 0 := by
    obtain ⟨i₀, hi₀_mem, hi₀_eq, _⟩ := exists_max_factorization_blockLcm (n := n) hk hp
    have hi₀_b := Finset.mem_Icc.mp hi₀_mem
    have hM_le_R : (blockLcm n k).factorization p ≤ R := by
      rw [hi₀_eq]
      have hpow_le : p ^ (i₀.factorization p) ≤ n + k :=
        le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i₀ p)) hi₀_b.2
      have hpow_lt : p ^ (i₀.factorization p) < p ^ (Nat.log p (n + k) + 1) :=
        lt_of_le_of_lt hpow_le (Nat.lt_pow_succ_log_self hp.one_lt (n + k))
      have hlt : i₀.factorization p < Nat.log p (n + k) + 1 :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
      exact le_trans (Nat.lt_succ_iff.mp hlt) (le_max_left _ _)
    rw [factorization_eq_card_Icc_pow_dvd hp hM_ne hM_le_R, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : p ^ r ∣ blockLcm n k ↔ 1 ≤ (n + k) / p ^ r - n / p ^ r := by
      rw [← card_Icc_dvd_eq n k (pow_pos hp.pos r), Finset.one_le_card]
      constructor
      · intro hdvd
        have hle_M : r ≤ (blockLcm n k).factorization p :=
          (hp.pow_dvd_iff_le_factorization hM_ne).mp hdvd
        rw [hi₀_eq] at hle_M
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_mem,
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle_M⟩⟩
      · rintro ⟨x, hx⟩
        have hx' := Finset.mem_filter.mp hx
        exact dvd_trans hx'.2 (Finset.dvd_lcm hx'.1)
    simp [hiff]
  -- Step 3: Subtract `hM_fact` from `hP_fact` term by term
  have hmul := blockLcm_mul_blockDefect n k
  have hadd : (blockLcm n k).factorization p + (blockDefect n k).factorization p =
      (blockProd n k).factorization p := by
    have h := congrArg (fun m => m.factorization p) hmul
    rw [Nat.factorization_mul hM_ne hD_ne] at h
    simpa using h
  have hterm_le : ∀ r ∈ Finset.Icc 1 R,
      (if 1 ≤ (n + k) / p ^ r - n / p ^ r then 1 else 0) ≤ (n + k) / p ^ r - n / p ^ r := by
    intro r _; split_ifs <;> omega
  have hsub_sum : (blockDefect n k).factorization p =
      ∑ r ∈ Finset.Icc 1 R, (((n + k) / p ^ r - n / p ^ r) - 1) := by
    have h1 : (blockDefect n k).factorization p =
        (blockProd n k).factorization p - (blockLcm n k).factorization p := by omega
    rw [h1, hP_fact, hM_fact, ← Finset.sum_tsub_distrib _ hterm_le]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> omega
  rw [hsub_sum]
  -- Step 4: Terms with `r > Nat.log p k` vanish since `p^r > k ⟹ (n + k)/p^r - n/p^r ≤ 1`
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) ?_
  intro r hr hnot
  have hr_b := Finset.mem_Icc.mp hr
  have hgt_log : Nat.log p k < r := by
    simp only [Finset.mem_Icc] at hnot
    omega
  have hpow_gt : k < p ^ r := by
    have h1 : k < p ^ (Nat.log p k + 1) := Nat.lt_pow_succ_log_self hp.one_lt k
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.pos (by omega))
  -- `(n + k) / p^r ≤ n / p^r + 1` since `n + k < (n / p^r + 2) * p^r`
  have hdiv_le1 : (n + k) / p ^ r ≤ n / p ^ r + 1 := by
    have hq : n < (n / p ^ r + 1) * p ^ r := by
      have hdm := Nat.div_add_mod n (p ^ r)
      have hmod := Nat.mod_lt n (pow_pos hp.pos r)
      nlinarith
    have hnk : n + k < (n / p ^ r + 2) * p ^ r := by nlinarith
    have hlt2 : (n + k) / p ^ r < n / p ^ r + 2 :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr hnk
    omega
  omega

/-- **Theorem 13.11 (100% Unconditional — Exact Sharp Divisibility Sandwich & Periodicity)**:
For EVERY `n ≥ 0` and EVERY `k ≥ 1`:
1. `blockDefect 0 k ∣ blockDefect n k` (the defect at `n = 0` divides EVERY shifted defect!).
2. `k ∣ blockLcm 0 k` and `blockCofactor 0 k = blockLcm 0 k / k`.
3. **Sharp Co-Factor Divisibility**: `blockCofactor n k ∣ blockLcm 0 k / k` (strictly sharpening
   Path 12's `blockLcm 0 (k - 1)` by up to a factor of `k`, and exact at `n = 0`!).
4. **Exact Periodicity**: `blockDefect (n + blockLcm 0 k) k = blockDefect n k`. -/
theorem erdos677_blockDefect_exact_sandwich_and_periodicity (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockDefect 0 k ∣ blockDefect n k ∧
    k ∣ blockLcm 0 k ∧
    blockCofactor 0 k = blockLcm 0 k / k ∧
    blockCofactor n k ∣ blockLcm 0 k / k ∧
    blockDefect (n + blockLcm 0 k) k = blockDefect n k := by
  have hD0_ne : blockDefect 0 k ≠ 0 := (blockDefect_pos 0 k).ne'
  have hDn_ne : blockDefect n k ≠ 0 := (blockDefect_pos n k).ne'
  -- 1. `blockDefect 0 k ∣ blockDefect n k` via `k / p^r ≤ (n + k) / p^r - n / p^r`
  have hD0_dvd : blockDefect 0 k ∣ blockDefect n k := by
    rw [← Nat.factorization_le_iff_dvd hD0_ne hDn_ne]
    intro p
    by_cases hp : p.Prime
    · rw [erdos677_blockDefect_factorization_exact 0 hk hp,
          erdos677_blockDefect_factorization_exact n hk hp]
      refine Finset.sum_le_sum fun r _ => ?_
      have hadd : n / p ^ r + k / p ^ r ≤ (n + k) / p ^ r := Nat.div_add_div_le_add_div
      simp only [zero_add, Nat.zero_div, tsub_zero]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  -- 2. `k ∣ blockLcm 0 k`
  have hk_dvd : k ∣ blockLcm 0 k := by
    unfold blockLcm
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  -- 3. `blockCofactor 0 k = blockLcm 0 k / k`
  have hC0_eq : blockCofactor 0 k = blockLcm 0 k / k := by
    have hP0_eq : blockProd 0 k = k.factorial := by
      clear hk hD0_dvd hk_dvd hD0_ne hDn_ne
      induction k with
      | zero => simp [blockProd_eq_range]
      | succ r ih =>
        rw [blockProd_eq_range, Finset.prod_range_succ, ← blockProd_eq_range, ih,
          Nat.factorial_succ]
        ring
    have h1 := blockLcm_mul_blockDefect 0 k
    rw [hP0_eq] at h1
    have h2 := blockDefect_mul_blockCofactor 0 hk
    have hfact : k * (k - 1).factorial = k.factorial := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.factorial_succ]
    -- `k * blockDefect 0 k * blockCofactor 0 k = k * (k - 1)! = k! = blockLcm 0 k * blockDefect 0 k`
    -- `= (k * (blockLcm 0 k / k)) * blockDefect 0 k`
    have hdiv_eq : k * (blockLcm 0 k / k) = blockLcm 0 k := Nat.mul_div_cancel' hk_dvd
    have hcancel : (k * blockDefect 0 k) * blockCofactor 0 k =
        (k * blockDefect 0 k) * (blockLcm 0 k / k) := by
      calc
        (k * blockDefect 0 k) * blockCofactor 0 k
          = k * (blockDefect 0 k * blockCofactor 0 k) := by ring
        _ = k * (k - 1).factorial := by rw [h2]
        _ = k.factorial := hfact
        _ = blockLcm 0 k * blockDefect 0 k := h1.symm
        _ = (k * (blockLcm 0 k / k)) * blockDefect 0 k := by rw [hdiv_eq]
        _ = (k * blockDefect 0 k) * (blockLcm 0 k / k) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (blockDefect_pos 0 k)) hcancel
  -- 4. `blockCofactor n k ∣ blockLcm 0 k / k` from `D(0, k) ∣ D(n, k)` and `D * C = (k - 1)!`
  have hCn_dvd : blockCofactor n k ∣ blockLcm 0 k / k := by
    rw [← hC0_eq]
    rcases hD0_dvd with ⟨q, hq⟩
    have h1 := blockDefect_mul_blockCofactor 0 hk
    have h2 := blockDefect_mul_blockCofactor n hk
    have hmul : blockDefect 0 k * (q * blockCofactor n k) =
        blockDefect 0 k * blockCofactor 0 k := by
      calc
        blockDefect 0 k * (q * blockCofactor n k)
          = (blockDefect 0 k * q) * blockCofactor n k := by ring
        _ = blockDefect n k * blockCofactor n k := by rw [← hq]
        _ = (k - 1).factorial := h2
        _ = blockDefect 0 k * blockCofactor 0 k := h1.symm
    have hqeq : q * blockCofactor n k = blockCofactor 0 k :=
      Nat.eq_of_mul_eq_mul_left (blockDefect_pos 0 k) hmul
    exact ⟨q, by rw [mul_comm]; exact hqeq.symm⟩
  -- 5. Exact periodicity `blockDefect (n + blockLcm 0 k) k = blockDefect n k`
  have hper : blockDefect (n + blockLcm 0 k) k = blockDefect n k := by
    apply Nat.eq_of_factorization_eq (blockDefect_pos _ _).ne' hDn_ne
    intro p
    by_cases hp : p.Prime
    · rw [erdos677_blockDefect_factorization_exact (n + blockLcm 0 k) hk hp,
          erdos677_blockDefect_factorization_exact n hk hp]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ Nat.log p k := (Finset.mem_Icc.mp hr).2
      have hpr_dvd : p ^ r ∣ blockLcm 0 k := by
        rw [hp.pow_dvd_iff_le_factorization (blockLcm_pos 0 k).ne',
            factorization_blockLcm_zero hp hk]
        exact hr_le
      rcases hpr_dvd with ⟨t, ht⟩
      have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
      have h1 : (n + blockLcm 0 k + k) / p ^ r = (n + k) / p ^ r + t := by
        rw [show n + blockLcm 0 k + k = (n + k) + p ^ r * t by rw [ht]; ring]
        rw [Nat.add_mul_div_left _ _ hpr_pos]
      have h2 : (n + blockLcm 0 k) / p ^ r = n / p ^ r + t := by
        rw [ht, Nat.add_mul_div_left _ _ hpr_pos]
      rw [h1, h2]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact ⟨hD0_dvd, hk_dvd, hC0_eq, hCn_dvd, hper⟩

/-! ### 6. Master Quotient Divisibility Theorem (`A * B ∣ L_k / k`), Sharp Upper Bound,
    and Exact 4-Curve Classification for `k = 6` -/

/-- **Theorem 13.12 (100% Unconditional — Master Quotient Divisibility Theorem for Erdős #677,
ALL `k ≥ 1`)**:
Whenever `M(n, k) = M(m, k)` with `n < m` and `k ≥ 1`, there exist positive coprime integers
`A, B` (`1 ≤ A < B`, `Nat.Coprime A B`) such that:
1. `A * B ∣ blockLcm 0 k / k` (sharp exact divisor constraint!),
2. `A * blockProd m k = B * blockProd n k`,
3. `(m + 1) ^ k < (blockLcm 0 k / k) * (n + k) ^ k` (sharp upper bound beating `4^k`!). -/
theorem erdos677_master_quotient_divisibility {n m k : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    (heq : blockLcm n k = blockLcm m k) :
    ∃ A B : ℕ, 1 ≤ A ∧ A < B ∧ Nat.Coprime A B ∧
      A * B ∣ blockLcm 0 k / k ∧
      A * blockProd m k = B * blockProd n k ∧
      (m + 1) ^ k < (blockLcm 0 k / k) * (n + k) ^ k := by
  have hCn_pos : 0 < blockCofactor n k := blockCofactor_pos n hk
  have hCm_pos : 0 < blockCofactor m k := blockCofactor_pos m hk
  have hCn_dvd : blockCofactor n k ∣ blockLcm 0 k / k :=
    (erdos677_blockDefect_exact_sandwich_and_periodicity n hk).2.2.2.1
  have hCm_dvd : blockCofactor m k ∣ blockLcm 0 k / k :=
    (erdos677_blockDefect_exact_sandwich_and_periodicity m hk).2.2.2.1
  -- Fundamental identity: `C(m, k) * P(m, k) = C(n, k) * P(n, k)`
  have hCP_eq : blockCofactor m k * blockProd m k = blockCofactor n k * blockProd n k := by
    have h1 := blockLcm_mul_blockDefect n k
    have h2 := blockLcm_mul_blockDefect m k
    have h3 := blockDefect_mul_blockCofactor n hk
    have h4 := blockDefect_mul_blockCofactor m hk
    calc
      blockCofactor m k * blockProd m k
        = blockCofactor m k * (blockLcm m k * blockDefect m k) := by rw [h2]
      _ = blockLcm m k * (blockDefect m k * blockCofactor m k) := by ring
      _ = blockLcm n k * (k - 1).factorial := by rw [heq, h4]
      _ = blockLcm n k * (blockDefect n k * blockCofactor n k) := by rw [← h3]
      _ = blockCofactor n k * (blockLcm n k * blockDefect n k) := by ring
      _ = blockCofactor n k * blockProd n k := by rw [h1]
  -- Reduce `C(m, k)` and `C(n, k)` by their gcd `g`
  set g : ℕ := Nat.gcd (blockCofactor m k) (blockCofactor n k)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hCm_pos
  set A : ℕ := blockCofactor m k / g
  set B : ℕ := blockCofactor n k / g
  have hAg : g * A = blockCofactor m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hBg : g * B = blockCofactor n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hAg; exact hCm_pos.ne' hAg.symm
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hBg; exact hCn_pos.ne' hBg.symm
  have hcop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hAB_eq : A * blockProd m k = B * blockProd n k := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (A * blockProd m k) = (g * A) * blockProd m k := by ring
      _ = blockCofactor m k * blockProd m k := by rw [hAg]
      _ = blockCofactor n k * blockProd n k := hCP_eq
      _ = (g * B) * blockProd n k := by rw [hBg]
      _ = g * (B * blockProd n k) := by ring
  have hP_lt : blockProd n k < blockProd m k := blockProd_strictMono hk hnm
  have hA_lt_B : A < B := by
    by_contra hge
    have hBA : B ≤ A := not_lt.mp hge
    have : B * blockProd n k < A * blockProd m k := by
      calc
        B * blockProd n k ≤ A * blockProd n k := Nat.mul_le_mul_right _ hBA
        _ < A * blockProd m k := Nat.mul_lt_mul_of_pos_left hP_lt (by omega)
    omega
  have hA_dvd : A ∣ blockLcm 0 k / k := dvd_trans ⟨g, by rw [mul_comm]; exact hAg.symm⟩ hCm_dvd
  have hB_dvd : B ∣ blockLcm 0 k / k := dvd_trans ⟨g, by rw [mul_comm]; exact hBg.symm⟩ hCn_dvd
  have hAB_dvd : A * B ∣ blockLcm 0 k / k := hcop.mul_dvd_of_dvd_of_dvd hA_dvd hB_dvd
  -- Sharp upper bound `(m + 1)^k < (L_k / k) * (n + k)^k`
  have hL_pos : 0 < blockLcm 0 k / k := Nat.pos_of_ne_zero fun h0 => by
    have hk_dvd := (erdos677_blockDefect_exact_sandwich_and_periodicity n hk).2.1
    have hmul := Nat.mul_div_cancel' hk_dvd
    rw [h0, mul_zero] at hmul
    exact (blockLcm_pos 0 k).ne' hmul.symm
  have hB_le : B ≤ blockLcm 0 k / k := Nat.le_of_dvd hL_pos hB_dvd
  have hPn_lt : blockProd n k < (n + k) ^ k ∨ k = 1 := by
    by_cases hk1 : k = 1
    · exact Or.inr hk1
    · left
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hsplit : Finset.Icc (n + 1) (n + (r + 1)) =
          insert (n + 1) (Finset.Icc (n + 2) (n + (r + 1))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc (n + 2) (n + (r + 1)) := by
        simp only [Finset.mem_Icc]; omega
      have hrest_le : ∏ i ∈ Finset.Icc (n + 2) (n + (r + 1)), i ≤ (n + (r + 1)) ^ r := by
        calc
          ∏ i ∈ Finset.Icc (n + 2) (n + (r + 1)), i
            ≤ ∏ _i ∈ Finset.Icc (n + 2) (n + (r + 1)), (n + (r + 1)) :=
              Finset.prod_le_prod fun i hi => (Finset.mem_Icc.mp hi).2
          _ = (n + (r + 1)) ^ (Finset.Icc (n + 2) (n + (r + 1))).card := by simp
          _ = (n + (r + 1)) ^ r := by rw [Nat.card_Icc]; congr 1; omega
      have hfirst_lt : n + 1 < n + (r + 1) := by omega
      have hrest_pos : 0 < (n + (r + 1)) ^ r := pow_pos (by omega) r
      unfold blockProd
      rw [hsplit, Finset.prod_insert hnotmem, pow_succ']
      calc
        (n + 1) * ∏ i ∈ Finset.Icc (n + 2) (n + (r + 1)), i
          ≤ (n + 1) * (n + (r + 1)) ^ r := Nat.mul_le_mul_left _ hrest_le
        _ < (n + (r + 1)) * (n + (r + 1)) ^ r := Nat.mul_lt_mul_of_pos_right hfirst_lt hrest_pos
  have hbound : (m + 1) ^ k < (blockLcm 0 k / k) * (n + k) ^ k := by
    rcases hPn_lt with hPn_lt | rfl
    · calc
        (m + 1) ^ k ≤ blockProd m k := pow_le_blockProd m k
        _ ≤ A * blockProd m k := Nat.le_mul_of_pos_left _ hA_pos
        _ = B * blockProd n k := hAB_eq
        _ < B * (n + k) ^ k := Nat.mul_lt_mul_of_pos_left hPn_lt hB_pos
        _ ≤ (blockLcm 0 k / k) * (n + k) ^ k := Nat.mul_le_mul_right _ hB_le
    · have hL1 : blockLcm 0 1 / 1 = 1 := by decide
      rw [hL1] at hAB_dvd
      have hAB1 : A * B = 1 := Nat.eq_one_of_dvd_one hAB_dvd
      have hA1 : A = 1 := Nat.eq_one_of_mul_eq_one_right hAB1
      have hB1 : B = 1 := Nat.eq_one_of_mul_eq_one_left hAB1
      omega
  exact ⟨A, B, hA_pos, hA_lt_B, hcop, hAB_dvd, hAB_eq, hbound⟩

/-- **Corollary 13.13 (100% Unconditional — Exact 4-Curve Classification for `k = 6`)**:
Because `blockLcm 0 6 / 6 = 10`, EVERY Erdős #677 collision `M(n, 6) = M(m, 6)` with `n < m`
satisfies `A * P(m, 6) = B * P(n, 6)` for one of ONLY FOUR coprime pairs
`(A, B) ∈ {(1, 2), (1, 5), (1, 10), (2, 5)}`! -/
theorem erdos677_k6_four_curves_classification {n m : ℕ} (hnm : n < m)
    (heq : blockLcm n 6 = blockLcm m 6) :
    blockProd m 6 = 2 * blockProd n 6 ∨
    blockProd m 6 = 5 * blockProd n 6 ∨
    blockProd m 6 = 10 * blockProd n 6 ∨
    2 * blockProd m 6 = 5 * blockProd n 6 := by
  obtain ⟨A, B, hA, hAB_lt, hcop, hAB_dvd, hP_eq, _⟩ :=
    erdos677_master_quotient_divisibility (k := 6) (by omega) hnm heq
  have h10 : blockLcm 0 6 / 6 = 10 := by decide
  rw [h10] at hAB_dvd
  have hAB_le : A * B ≤ 10 := Nat.le_of_dvd (by omega) hAB_dvd
  have hA_le : A ≤ 3 := by nlinarith
  have hB_le : B ≤ 10 := by nlinarith
  have hcases : (A = 1 ∧ B = 2) ∨ (A = 1 ∧ B = 5) ∨ (A = 1 ∧ B = 10) ∨ (A = 2 ∧ B = 5) := by
    interval_cases A <;> interval_cases B <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (by simpa using hP_eq)
  · exact Or.inr (Or.inl (by simpa using hP_eq))
  · exact Or.inr (Or.inr (Or.inl (by simpa using hP_eq)))
  · exact Or.inr (Or.inr (Or.inr hP_eq))

/-! ### 7. Universal Difference-Block Divisibility & Uniform-in-`k` Gap Lower Bound -/

/-- **Theorem 13.14 (100% Unconditional — Universal Difference-Block Divisibility for ALL `k, ℓ ≥ 1`)**:
For EVERY `n, m, k, ℓ ≥ 1` with disjoint blocks (`n + k ≤ m`) and `blockLcm n k = blockLcm m ℓ`,
EVERY prime power dividing `M(n, k)` divides some `n + i` and some `m + j`, hence divides
`(m + j) - (n + i) ∈ [m - n - k + 1, m - n + ℓ - 1]`, and therefore:
`blockLcm n k ∣ blockLcm (m - n - k) (k + ℓ - 1)`! -/
theorem erdos677_difference_block_divisibility {n m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdisj : n + k ≤ m) (heq : blockLcm n k = blockLcm m l) :
    blockLcm n k ∣ blockLcm (m - n - k) (k + l - 1) := by
  have hMn_ne : blockLcm n k ≠ 0 := (blockLcm_pos n k).ne'
  have hMd_ne : blockLcm (m - n - k) (k + l - 1) ≠ 0 := (blockLcm_pos _ _).ne'
  rw [← Nat.factorization_le_iff_dvd hMn_ne hMd_ne]
  intro p
  by_cases hp : p.Prime
  · set e : ℕ := (blockLcm n k).factorization p
    by_cases he0 : e = 0
    · simp [e, he0]
    · obtain ⟨i₀, hi₀_mem, hi₀_eq, _⟩ := exists_max_factorization_blockLcm (n := n) hk hp
      obtain ⟨j₀, hj₀_mem, hj₀_eq, _⟩ := exists_max_factorization_blockLcm (n := m) hl hp
      have hi₀_b := Finset.mem_Icc.mp hi₀_mem
      have hj₀_b := Finset.mem_Icc.mp hj₀_mem
      have hpe_i : p ^ e ∣ i₀ :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by rw [← hi₀_eq])
      have hpe_j : p ^ e ∣ j₀ :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by rw [← hj₀_eq, ← heq])
      have hpe_diff : p ^ e ∣ j₀ - i₀ := Nat.dvd_sub hpe_j hpe_i
      have hdiff_mem : j₀ - i₀ ∈ Finset.Icc ((m - n - k) + 1) ((m - n - k) + (k + l - 1)) := by
        rw [Finset.mem_Icc]
        omega
      have hpe_lcm : p ^ e ∣ blockLcm (m - n - k) (k + l - 1) :=
        dvd_trans hpe_diff (Finset.dvd_lcm hdiff_mem)
      exact (hp.pow_dvd_iff_le_factorization hMd_ne).mp hpe_lcm
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Corollary 13.15 (100% Unconditional — Uniform-in-`k` Gap Lower Bound)**:
For EVERY `n, m, k ≥ 1` with `n + k ≤ m` and `blockLcm n k = blockLcm m k`:
`(n + 1)^k ≤ (k - 1)! * (m - n + k - 1)^(2k - 1)`.
Unlike fixed-`k` rational-ratio gap bounds (which decay exponentially as `L_k^(-1/2)`),
this forces `m - n + k - 1 ≥ ((n + 1)^k / (k - 1)!)^(1 / (2k - 1)) ≫ √(n / k)` uniformly
even when `k` grows arbitrarily with `n`! -/
theorem erdos677_uniform_gap_lower_bound {n m k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (heq : blockLcm n k = blockLcm m k) :
    (n + 1) ^ k ≤ (k - 1).factorial * (m - n + k - 1) ^ (2 * k - 1) := by
  have hdvd : blockLcm n k ∣ blockLcm (m - n - k) (2 * k - 1) := by
    simpa [two_mul] using erdos677_difference_block_divisibility hk hk hdisj heq
  have hle_lcm : blockLcm n k ≤ blockLcm (m - n - k) (2 * k - 1) :=
    Nat.le_of_dvd (blockLcm_pos _ _) hdvd
  have hle_prod : blockLcm (m - n - k) (2 * k - 1) ≤ blockProd (m - n - k) (2 * k - 1) :=
    Nat.le_of_dvd (blockProd_pos _ _) (blockLcm_dvd_blockProd _ _)
  have hprod_le_pow : blockProd (m - n - k) (2 * k - 1) ≤ (m - n + k - 1) ^ (2 * k - 1) := by
    rw [blockProd_eq_range]
    calc
      ∏ j ∈ Finset.range (2 * k - 1), ((m - n - k) + 1 + j)
        ≤ ∏ _j ∈ Finset.range (2 * k - 1), (m - n + k - 1) := by
          refine Finset.prod_le_prod fun j hj => ?_
          have := Finset.mem_range.mp hj
          omega
      _ = (m - n + k - 1) ^ (2 * k - 1) := by simp
  have hD_le : blockDefect n k ≤ (k - 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial n hk)
  calc
    (n + 1) ^ k ≤ blockProd n k := pow_le_blockProd n k
    _ = blockLcm n k * blockDefect n k := (blockLcm_mul_blockDefect n k).symm
    _ ≤ blockLcm n k * (k - 1).factorial := Nat.mul_le_mul_left _ hD_le
    _ = (k - 1).factorial * blockLcm n k := by ring
    _ ≤ (k - 1).factorial * (m - n + k - 1) ^ (2 * k - 1) :=
      Nat.mul_le_mul_left _ (le_trans hle_lcm (le_trans hle_prod hprod_le_pow))

/-! ### 8. Prime-Power Exclusion & Bertrand Length Barrier (`k < m`) -/

/-- **Theorem 13.16 (100% Unconditional — Prime-Power Exclusion in Upper Block)**:
If `M(n, k) = M(m, l)` with `1 ≤ k`, then NO prime power `p^a > n + k` (`p` prime, `a ≥ 1`)
can lie in the upper block `(m, m + l]`. -/
theorem erdos677_no_prime_power_gt_upper {n m k l p a : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpa_gt : n + k < p ^ a) (hpa_lo : m < p ^ a) (hpa_hi : p ^ a ≤ m + l)
    (heq : blockLcm n k = blockLcm m l) : False := by
  have hmem : p ^ a ∈ Finset.Icc (m + 1) (m + l) := Finset.mem_Icc.mpr ⟨by omega, hpa_hi⟩
  have hdvd_m : p ^ a ∣ blockLcm m l := Finset.dvd_lcm hmem
  rw [← heq] at hdvd_m
  obtain ⟨i₀, hi₀_mem, hi₀_eq, _⟩ := exists_max_factorization_blockLcm (n := n) hk hp
  have hi₀_b := Finset.mem_Icc.mp hi₀_mem
  have ha_le : a ≤ i₀.factorization p := by
    rw [← hi₀_eq]
    exact (hp.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mp hdvd_m
  have hpa_dvd : p ^ a ∣ i₀ := (hp.pow_dvd_iff_le_factorization (by omega)).mpr ha_le
  have hpa_le : p ^ a ≤ i₀ := Nat.le_of_dvd (by omega) hpa_dvd
  omega

/-- **Theorem 13.17 (100% Unconditional — Bertrand Length Barrier `k < m`)**:
For EVERY `n, m, k ≥ 1` with `n + k ≤ m` and `M(n, k) = M(m, k)`, we MUST have `k < m`
(proved directly via Bertrand's postulate: if `m ≤ k`, then `(m, 2m] ⊆ (m, m + k]` contains a
prime `p > m ≥ n + k`, impossible). -/
theorem erdos677_bertrand_length_bound {n m k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (heq : blockLcm n k = blockLcm m k) : k < m := by
  by_contra hle
  have hmk : m ≤ k := not_lt.mp hle
  obtain ⟨p, hp, hm_lt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  exact erdos677_no_prime_power_gt_upper (a := 1) hk hp
    (by simpa using (by omega : n + k < p))
    (by simpa using hm_lt)
    (by simpa using (by omega : p ≤ m + k))
    heq

/-! ### 9. Exact Elliptic & Jacobian Geometry for `k = 3` and `k = 4` (BSD / Rank Connection) -/

/-- **Theorem 13.18 (100% Unconditional — Exact Birational Weierstrass Embedding for `k = 3`)**:
Every Erdős #677 solution `M(n, 3) = M(m, 3)` with `n < m` produces a non-degenerate rational
point `(W, V) ∈ E₃(ℚ)` on the smooth short Weierstrass elliptic curve
`E₃ : V² = W³ - 12 W + 20` (discriminant `Δ = -16 (4 (-12)³ + 27 · 20²) = -62208 = -2⁸ · 3⁵`),
explicitly via `t = (m + 2) - 2(n + 2) ≠ 0`, `W = 6(n + 2)/t + 4`, `V = 6/t`. -/
theorem erdos677_k3_weierstrass_embedding {n m : ℕ} (hnm : n < m)
    (heq : blockLcm n 3 = blockLcm m 3) :
    let t : ℚ := (m + 2 : ℚ) - 2 * (n + 2 : ℚ)
    let W : ℚ := 6 * (n + 2 : ℚ) / t + 4
    let V : ℚ := 6 / t
    t ≠ 0 ∧ V ^ 2 = W ^ 3 - 12 * W + 20 := by
  obtain ⟨A, B, hA, hAB_lt, _, hAB_dvd, hP_eq, _⟩ :=
    erdos677_master_quotient_divisibility (k := 3) (by omega) hnm heq
  have hL3 : blockLcm 0 3 / 3 = 2 := by decide
  rw [hL3] at hAB_dvd
  have hAB_le : A * B ≤ 2 := Nat.le_of_dvd (by omega) hAB_dvd
  have hA1 : A = 1 := by nlinarith
  have hB2 : B = 2 := by nlinarith
  rw [hA1, hB2, one_mul] at hP_eq
  have hPm : blockProd m 3 = (m + 1) * (m + 2) * (m + 3) := by
    rw [blockProd_eq_range, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
  have hPn : blockProd n 3 = (n + 1) * (n + 2) * (n + 3) := by
    rw [blockProd_eq_range, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
  rw [hPm, hPn] at hP_eq
  have hcubic : ((m + 2 : ℚ) ^ 3 - (m + 2 : ℚ)) = 2 * ((n + 2 : ℚ) ^ 3 - (n + 2 : ℚ)) := by
    have hq : ((m + 1 : ℚ) * (m + 2 : ℚ) * (m + 3 : ℚ)) =
        2 * ((n + 1 : ℚ) * (n + 2 : ℚ) * (n + 3 : ℚ)) := by exact_mod_cast hP_eq
    linarith [show (m + 1 : ℚ) * (m + 2 : ℚ) * (m + 3 : ℚ) = (m + 2 : ℚ) ^ 3 - (m + 2 : ℚ) by ring,
              show (n + 1 : ℚ) * (n + 2 : ℚ) * (n + 3 : ℚ) = (n + 2 : ℚ) ^ 3 - (n + 2 : ℚ) by ring]
  intro t W V
  have ht_ne : t ≠ 0 := by
    intro ht0
    have hmeq : (m + 2 : ℚ) = 2 * (n + 2 : ℚ) := sub_eq_zero.mp ht0
    rw [hmeq] at hcubic
    have hX : (n + 2 : ℚ) ^ 3 = 0 := by linarith
    have hXpos : (0 : ℚ) < (n + 2 : ℚ) := by positivity
    nlinarith [pow_pos hXpos 3]
  refine ⟨ht_ne, ?_⟩
  have hmeq : (m + 2 : ℚ) = 2 * (n + 2 : ℚ) + t := by simp only [t]; ring
  rw [hmeq] at hcubic
  have hrel : 6 * (n + 2 : ℚ) ^ 3 + 12 * (n + 2 : ℚ) ^ 2 * t + 6 * (n + 2 : ℚ) * t ^ 2 + t ^ 3 = t := by
    linarith
  simp only [W, V]
  field_simp [ht_ne]
  nlinarith

/-- **Theorem 13.19 (100% Unconditional — Exact Three-Elliptic-Quotient Fiber Product for `k = 4`)**:
Every Erdős #677 solution `M(n, 4) = M(m, 4)` with `n < m` satisfies `v² - 3 u² = -2` for
`u = n² + 5n + 5 > 1`, `v = m² + 5m + 5`, and rational parameter `t = (v - 1) / (u - 1) ∈ ℚ`
producing simultaneous rational points on ALL THREE elliptic quotients of the genus-3 curve `C₄`:
- `E_{4,1} : Y₁² = (t² - 3)(9t² - 8t - 3)`,
- `E_{4,2} : Y₂² = (t² - 3)(t² + 24t - 27)`,
- `E_{4,3} : Y₃² = (9t² - 8t - 3)(t² + 24t - 27)`.
(Matching our Jacobian rank obstruction `rank Jac(C₄) = ∑ rank E_{4,i} ≥ 6 > g(C₄) = 3`.) -/
theorem erdos677_k4_three_elliptic_quotients {n m : ℕ} (hnm : n < m)
    (heq : blockLcm n 4 = blockLcm m 4) :
    let u : ℚ := (n : ℚ) ^ 2 + 5 * (n : ℚ) + 5
    let v : ℚ := (m : ℚ) ^ 2 + 5 * (m : ℚ) + 5
    let t : ℚ := (v - 1) / (u - 1)
    let a : ℚ := 2 * (n : ℚ) + 5
    let b : ℚ := 2 * (m : ℚ) + 5
    v ^ 2 - 3 * u ^ 2 = -2 ∧
    t ^ 2 - 3 ≠ 0 ∧
    (a * (t ^ 2 - 3)) ^ 2 = (t ^ 2 - 3) * (9 * t ^ 2 - 8 * t - 3) ∧
    (b * (t ^ 2 - 3)) ^ 2 = (t ^ 2 - 3) * (t ^ 2 + 24 * t - 27) ∧
    (a * b * (t ^ 2 - 3)) ^ 2 = (9 * t ^ 2 - 8 * t - 3) * (t ^ 2 + 24 * t - 27) := by
  obtain ⟨A, B, hA, hAB_lt, _, hAB_dvd, hP_eq, _⟩ :=
    erdos677_master_quotient_divisibility (k := 4) (by omega) hnm heq
  have hL4 : blockLcm 0 4 / 4 = 3 := by decide
  rw [hL4] at hAB_dvd
  have hAB_le : A * B ≤ 3 := Nat.le_of_dvd (by omega) hAB_dvd
  have hA1 : A = 1 := by nlinarith
  rw [hA1, one_mul] at hAB_dvd hP_eq
  have hB_le3 : B ≤ 3 := Nat.le_of_dvd (by omega) hAB_dvd
  have hB3 : B = 3 := by
    interval_cases B
    · omega
    · omega
    · norm_num at hAB_dvd
    · rfl
  rw [hB3] at hP_eq
  have hPm : blockProd m 4 = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    rw [blockProd_eq_range, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
  have hPn : blockProd n 4 = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
    rw [blockProd_eq_range, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
  rw [hPm, hPn] at hP_eq
  intro u v t a b
  have hpell : v ^ 2 - 3 * u ^ 2 = -2 := by
    have hq : ((m + 1 : ℚ) * (m + 2 : ℚ) * (m + 3 : ℚ) * (m + 4 : ℚ)) =
        3 * ((n + 1 : ℚ) * (n + 2 : ℚ) * (n + 3 : ℚ) * (n + 4 : ℚ)) := by exact_mod_cast hP_eq
    have hv_id : v ^ 2 - 1 = (m + 1 : ℚ) * (m + 2 : ℚ) * (m + 3 : ℚ) * (m + 4 : ℚ) := by
      simp only [v]; ring
    have hu_id : u ^ 2 - 1 = (n + 1 : ℚ) * (n + 2 : ℚ) * (n + 3 : ℚ) * (n + 4 : ℚ) := by
      simp only [u]; ring
    linarith
  have hu_gt1 : 1 < u := by
    simp only [u]
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℚ)]
  have hu1_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu_gt1.ne'
  have hv_eq : v - 1 = t * (u - 1) := by
    simp only [t]; exact (div_mul_cancel₀ _ hu1_ne).symm
  have hquad_u : (t ^ 2 - 3) * (u - 1) = 6 - 2 * t := by
    have hfac : (v - 1) * (v + 1) = 3 * (u - 1) * (u + 1) := by linarith
    have hv1 : v + 1 = t * (u - 1) + 2 := by linarith
    have hu1 : u + 1 = (u - 1) + 2 := by ring
    rw [hv_eq, hv1, hu1] at hfac
    have hmul : (u - 1) * ((t ^ 2 - 3) * (u - 1) - (6 - 2 * t)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hu1_ne
    · linarith
  have ht2_ne : t ^ 2 - 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hquad_u
    have ht3 : t = 3 := by linarith
    rw [ht3] at h0
    norm_num at h0
  have hu_param : (t ^ 2 - 3) * u = t ^ 2 - 2 * t + 3 := by linarith
  have hv_param : (t ^ 2 - 3) * v = -t ^ 2 + 6 * t - 3 := by
    have : (t ^ 2 - 3) * (v - 1) = t * ((t ^ 2 - 3) * (u - 1)) := by rw [hv_eq]; ring
    rw [hquad_u] at this
    linarith
  have ha_sq : a ^ 2 = 4 * u + 5 := by simp only [a, u]; ring
  have hb_sq : b ^ 2 = 4 * v + 5 := by simp only [b, v]; ring
  have h1 : (a * (t ^ 2 - 3)) ^ 2 = (t ^ 2 - 3) * (9 * t ^ 2 - 8 * t - 3) := by
    calc
      (a * (t ^ 2 - 3)) ^ 2 = a ^ 2 * (t ^ 2 - 3) ^ 2 := by ring
      _ = (4 * u + 5) * (t ^ 2 - 3) ^ 2 := by rw [ha_sq]
      _ = (t ^ 2 - 3) * (4 * ((t ^ 2 - 3) * u) + 5 * (t ^ 2 - 3)) := by ring
      _ = (t ^ 2 - 3) * (9 * t ^ 2 - 8 * t - 3) := by rw [hu_param]; ring
  have h2 : (b * (t ^ 2 - 3)) ^ 2 = (t ^ 2 - 3) * (t ^ 2 + 24 * t - 27) := by
    calc
      (b * (t ^ 2 - 3)) ^ 2 = b ^ 2 * (t ^ 2 - 3) ^ 2 := by ring
      _ = (4 * v + 5) * (t ^ 2 - 3) ^ 2 := by rw [hb_sq]
      _ = (t ^ 2 - 3) * (4 * ((t ^ 2 - 3) * v) + 5 * (t ^ 2 - 3)) := by ring
      _ = (t ^ 2 - 3) * (t ^ 2 + 24 * t - 27) := by rw [hv_param]; ring
  have h3 : (a * b * (t ^ 2 - 3)) ^ 2 = (9 * t ^ 2 - 8 * t - 3) * (t ^ 2 + 24 * t - 27) := by
    have hmul : (t ^ 2 - 3) ^ 2 * (a * b * (t ^ 2 - 3)) ^ 2 =
        (t ^ 2 - 3) ^ 2 * ((9 * t ^ 2 - 8 * t - 3) * (t ^ 2 + 24 * t - 27)) := by
      calc
        (t ^ 2 - 3) ^ 2 * (a * b * (t ^ 2 - 3)) ^ 2
          = (a * (t ^ 2 - 3)) ^ 2 * (b * (t ^ 2 - 3)) ^ 2 := by ring
        _ = ((t ^ 2 - 3) * (9 * t ^ 2 - 8 * t - 3)) * ((t ^ 2 - 3) * (t ^ 2 + 24 * t - 27)) := by
            rw [h1, h2]
        _ = (t ^ 2 - 3) ^ 2 * ((9 * t ^ 2 - 8 * t - 3) * (t ^ 2 + 24 * t - 27)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 ht2_ne) hmul
  exact ⟨hpell, ht2_ne, h1, h2, h3⟩

/-! ### 10. Complete 100% Unconditional Polynomial Erdős #677 Theorem (ALL `k ≥ 2`)
    via the General Separable Critical-Value Obstruction -/

/-- The falling/rising consecutive block polynomial `f_k(x) = ∏_{i=1}^k (x + i)` over `ℂ`. -/
noncomputable def blockPolyC (k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))

lemma blockPolyC_monic (k : ℕ) : (blockPolyC k).Monic := by
  unfold blockPolyC
  exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _

lemma blockPolyC_natDegree (k : ℕ) : (blockPolyC k).natDegree = k := by
  unfold blockPolyC
  rw [Polynomial.natDegree_prod _ _ (fun i _ => (Polynomial.monic_X_add_C _).ne_zero)]
  rw [Finset.sum_congr rfl (fun i _ => Polynomial.natDegree_X_add_C _)]
  simp

/-- Helper: over `ℂ` (`CharZero`), any nonconstant polynomial `p` (`1 ≤ p.natDegree`) has
`derivative p ≠ 0` and `(derivative p).natDegree = p.natDegree - 1`. -/
lemma natDegree_derivative_eq_sub_one_C {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) :
    Polynomial.derivative p ≠ 0 ∧ (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
  have hlead_ne : p.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp; omega
  have hcoeff_ne : (Polynomial.derivative p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := by omega
    have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by exact_mod_cast hsub
    rw [hsub, hcast, ← Polynomial.leadingCoeff]
    have hnat_ne : ((p.natDegree : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlead_ne hnat_ne
  have hne : Polynomial.derivative p ≠ 0 := fun h0 => hcoeff_ne (by rw [h0]; simp)
  have hle : (Polynomial.derivative p).natDegree ≤ p.natDegree - 1 :=
    Polynomial.natDegree_derivative_le p
  have hge : p.natDegree - 1 ≤ (Polynomial.derivative p).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  exact ⟨hne, le_antisymm hle hge⟩

/-- **Theorem 13.20 (100% Unconditional — Master Separable Critical-Value Obstruction for
Polynomial Collisions `f(A) = g(B)`)**:
Let `f, g ∈ ℂ[X]` have `natDegree f = k ≥ 2` and `natDegree g = ℓ ≥ 2`, and suppose
`f.comp A = g.comp B` for nonconstant `A, B ∈ ℂ[t]` (`1 ≤ A.natDegree`, `1 ≤ B.natDegree`).
Let `S : Finset ℂ` be ANY finite set of critical points of `f` (`∀ c ∈ S, (derivative f).eval c = 0`)
whose critical values are NOT critical values of `g` (`∀ c ∈ S, IsCoprime (g - C (f.eval c)) (derivative g)`).
Then:
1. `(∏ c ∈ S, (A - C c)) ∣ derivative B`, and
2. **`S.card * ℓ < k`**! -/
theorem poly_critical_value_obstruction {f g A B : Polynomial ℂ}
    (_hf_deg : 2 ≤ f.natDegree) (hg_deg : 2 ≤ g.natDegree)
    (hA_deg : 1 ≤ A.natDegree) (hB_deg : 1 ≤ B.natDegree)
    (heq : f.comp A = g.comp B)
    (S : Finset ℂ)
    (hcrit : ∀ c ∈ S, (Polynomial.derivative f).eval c = 0)
    (hsep : ∀ c ∈ S, IsCoprime (g - Polynomial.C (f.eval c)) (Polynomial.derivative g)) :
    (∏ c ∈ S, (A - Polynomial.C c)) ∣ Polynomial.derivative B ∧
    S.card * g.natDegree < f.natDegree := by
  -- Step 1: Every `c ∈ S` gives `(A - C c) ∣ derivative B`
  have hdvd_one : ∀ c ∈ S, (A - Polynomial.C c) ∣ Polynomial.derivative B := by
    intro c hc
    set v : ℂ := f.eval c
    have hroot1 : (Polynomial.X - Polynomial.C c) ∣ (f - Polynomial.C v) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp [Polynomial.IsRoot, v]
    rcases hroot1 with ⟨q, hq⟩
    have hderiv_eq : Polynomial.derivative (f - Polynomial.C v) =
        q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative q := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    have hq_root : q.eval c = 0 := by
      have h0 := congrArg (fun p => p.eval c) hderiv_eq
      simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero] at h0
      rw [hcrit c hc] at h0
      exact h0.symm
    have hroot2 : (Polynomial.X - Polynomial.C c) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr hq_root
    rcases hroot2 with ⟨r, hr⟩
    have hsq_dvd_f : (Polynomial.X - Polynomial.C c) ^ 2 ∣ (f - Polynomial.C v) := by
      refine ⟨r, ?_⟩
      rw [hq, hr]; ring
    rcases hsq_dvd_f with ⟨r, hr⟩
    have hcomp_eq : (g - Polynomial.C v).comp B = (A - Polynomial.C c) ^ 2 * r.comp A := by
      calc
        (g - Polynomial.C v).comp B = g.comp B - Polynomial.C v := by simp
        _ = f.comp A - Polynomial.C v := by rw [heq]
        _ = (f - Polynomial.C v).comp A := by simp
        _ = ((Polynomial.X - Polynomial.C c) ^ 2 * r).comp A := by rw [hr]
        _ = (A - Polynomial.C c) ^ 2 * r.comp A := by simp [Polynomial.pow_comp]
    have hdiff_eq : (Polynomial.derivative g).comp B * Polynomial.derivative B =
        (A - Polynomial.C c) *
          (2 * Polynomial.derivative A * r.comp A +
           (A - Polynomial.C c) * Polynomial.derivative (r.comp A)) := by
      have h1 := congrArg Polynomial.derivative hcomp_eq
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero] at h1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat] at h1
      linear_combination h1
    have hdvd_mul : (A - Polynomial.C c) ∣ (Polynomial.derivative g).comp B * Polynomial.derivative B :=
      ⟨_, hdiff_eq⟩
    obtain ⟨U, W, hUW⟩ := hsep c hc
    have hcop_comp : IsCoprime ((g - Polynomial.C v).comp B) ((Polynomial.derivative g).comp B) := by
      refine ⟨U.comp B, W.comp B, ?_⟩
      have hcomp1 := congrArg (fun p => p.comp B) hUW
      simpa using hcomp1
    have hAc_dvd_gB : (A - Polynomial.C c) ∣ (g - Polynomial.C v).comp B :=
      ⟨(A - Polynomial.C c) * r.comp A, by rw [hcomp_eq]; ring⟩
    have hcop_Ac : IsCoprime (A - Polynomial.C c) ((Polynomial.derivative g).comp B) := by
      rcases hAc_dvd_gB with ⟨k, hk⟩
      rcases hcop_comp with ⟨u, w, huw⟩
      exact ⟨u * k, w, by linear_combination huw - u * hk⟩
    exact hcop_Ac.dvd_of_dvd_mul_left hdvd_mul
  -- Step 2: Pairwise coprimality of `{A - C c : c ∈ S}` gives product divisibility
  have hpair : Set.Pairwise (S : Set ℂ) fun c₁ c₂ =>
      IsCoprime (A - Polynomial.C c₁) (A - Polynomial.C c₂) := by
    intro c₁ _ c₂ _ hne
    have hsub_ne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨Polynomial.C (c₂ - c₁)⁻¹, -Polynomial.C (c₂ - c₁)⁻¹, ?_⟩
    have h1 : Polynomial.C (c₂ - c₁)⁻¹ * (A - Polynomial.C c₁) +
        (-Polynomial.C (c₂ - c₁)⁻¹) * (A - Polynomial.C c₂) =
        Polynomial.C ((c₂ - c₁)⁻¹ * (c₂ - c₁)) := by
      simp only [map_mul, map_sub]
      ring
    rw [h1, inv_mul_cancel₀ hsub_ne, map_one]
  have hprod_dvd : (∏ c ∈ S, (A - Polynomial.C c)) ∣ Polynomial.derivative B :=
    Finset.prod_dvd_of_coprime hpair hdvd_one
  refine ⟨hprod_dvd, ?_⟩
  -- Step 3: Compare degrees: `S.card * deg A ≤ deg B - 1`, and `deg f * deg A = deg g * deg B`
  obtain ⟨hB'_ne, hB'_deg⟩ := natDegree_derivative_eq_sub_one_C hB_deg
  have hprod_deg : (∏ c ∈ S, (A - Polynomial.C c)).natDegree = S.card * A.natDegree := by
    have hne : ∀ c ∈ S, A - Polynomial.C c ≠ 0 := by
      intro c _ h0
      have hd : (A - Polynomial.C c).natDegree = A.natDegree := Polynomial.natDegree_sub_C
      rw [h0, Polynomial.natDegree_zero] at hd
      omega
    rw [Polynomial.natDegree_prod S _ hne]
    calc
      ∑ c ∈ S, (A - Polynomial.C c).natDegree
        = ∑ _c ∈ S, A.natDegree := Finset.sum_congr rfl fun c _ => Polynomial.natDegree_sub_C
      _ = S.card * A.natDegree := by simp
  have hdeg_le : S.card * A.natDegree ≤ (Polynomial.derivative B).natDegree := by
    rw [← hprod_deg]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hB'_ne
  have hcomp_deg : f.natDegree * A.natDegree = g.natDegree * B.natDegree := by
    have h1 := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_comp] at h1
    exact h1
  have hstrict : S.card * A.natDegree < B.natDegree := by omega
  have hmul_lt : S.card * g.natDegree * A.natDegree < f.natDegree * A.natDegree := by
    calc
      S.card * g.natDegree * A.natDegree
        = g.natDegree * (S.card * A.natDegree) := by ring
      _ < g.natDegree * B.natDegree := Nat.mul_lt_mul_of_pos_left hstrict (by omega)
      _ = f.natDegree * A.natDegree := hcomp_deg.symm
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **Theorem 13.21 (100% Unconditional — Complete Polynomial Erdős #677 Theorem for ALL `k ≥ 2`)**:
For EVERY `k ≥ 2` and EVERY nonzero complex multiplier `λ ∈ ℂ` with `‖λ‖ ≠ 1` (in particular,
for EVERY rational ratio `λ = B / A` with `B > A ≥ 1` arising from integer Erdős #677!),
the polynomial Erdős #677 equation
`∏_{i=1}^k (B(t) + i) = λ * ∏_{i=1}^k (A(t) + i)`
has **ZERO** nonconstant polynomial solutions `A, B ∈ ℂ[t]`! -/
theorem poly_erdos677_no_nonconstant {k : ℕ} (hk : 2 ≤ k) {lam : ℂ}
    (hlam0 : lam ≠ 0) (hlam_norm : ‖lam‖ ≠ 1) {A B : Polynomial ℂ}
    (hA_deg : 1 ≤ A.natDegree) (hB_deg : 1 ≤ B.natDegree)
    (heq : (blockPolyC k).comp B = Polynomial.C lam * (blockPolyC k).comp A) : False := by
  suffices hmain : ∀ {μ : ℂ} {P Q : Polynomial ℂ},
      1 < ‖μ‖ → 1 ≤ P.natDegree → 1 ≤ Q.natDegree →
      (blockPolyC k).comp Q = Polynomial.C μ * (blockPolyC k).comp P → False by
    rcases lt_or_gt_of_ne hlam_norm with hlt | hgt
    · have hinv_gt : 1 < ‖lam⁻¹‖ := by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hlam0)).mpr hlt
      have heq_swap : (blockPolyC k).comp A = Polynomial.C lam⁻¹ * (blockPolyC k).comp B := by
        rw [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam0, map_one, one_mul]
      exact hmain hinv_gt hB_deg hA_deg heq_swap
    · exact hmain hgt hA_deg hB_deg heq
  intro μ P Q hμ_gt hP_deg hQ_deg hPQ
  have hμ0 : μ ≠ 0 := by intro h0; rw [h0, norm_zero] at hμ_gt; linarith
  set f : Polynomial ℂ := blockPolyC k
  have hf_deg : f.natDegree = k := blockPolyC_natDegree k
  obtain ⟨hf'_ne, hf_deriv_deg_raw⟩ := natDegree_derivative_eq_sub_one_C (by omega : 1 ≤ f.natDegree)
  have hf_deriv_deg : (Polynomial.derivative f).natDegree = k - 1 := by
    rw [hf_deriv_deg_raw, hf_deg]
  have hf'_nonconst : 1 ≤ (Polynomial.derivative f).natDegree := by omega
  -- `f` is squarefree / separable: no root of `f` is a root of `derivative f`
  have hno_common_root : ∀ z : ℂ, f.eval z = 0 → (Polynomial.derivative f).eval z ≠ 0 := by
    intro z hfz
    unfold f blockPolyC at hfz
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hfz
    obtain ⟨j, hj_mem, hj_zero⟩ := hfz
    have hz_eq : z = -((j + 1 : ℕ) : ℂ) := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hj_zero
      linear_combination hj_zero
    have hfac : f = (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℂ)) *
        ∏ i ∈ (Finset.range k).erase j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ)) := by
      unfold f blockPolyC
      exact (Finset.mul_prod_erase _ _ hj_mem).symm
    have hderiv_val : (Polynomial.derivative f).eval z =
        ∏ i ∈ (Finset.range k).erase j, (z + ((i + 1 : ℕ) : ℂ)) := by
      rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hz_eq, neg_add_cancel,
        zero_mul, add_zero, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hderiv_val, Finset.prod_ne_zero_iff]
    intro i hi
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    rw [hz_eq]
    intro hsum0
    have heq_C : ((i + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by linear_combination hsum0
    have heq_N : i + 1 = j + 1 := Nat.cast_injective heq_C
    omega
  -- Pick a critical point `c*` of `f` maximizing `‖f.eval c‖` over `(derivative f).roots.toFinset`
  have hroots_ne : (Polynomial.derivative f).roots.toFinset.Nonempty := by
    have hne_deg : (Polynomial.derivative f).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hf'_ne]
      exact_mod_cast (by omega : (Polynomial.derivative f).natDegree ≠ 0)
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_root (Polynomial.derivative f) hne_deg
    exact ⟨c₀, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf'_ne).mpr hc₀)⟩
  obtain ⟨cstar, hcstar_mem, hcstar_max⟩ :=
    Finset.exists_max_image _ (fun c => ‖f.eval c‖) hroots_ne
  have hcstar_crit : (Polynomial.derivative f).eval cstar = 0 :=
    (Polynomial.mem_roots hf'_ne).mp (Multiset.mem_toFinset.mp hcstar_mem)
  have hf_cstar_ne : f.eval cstar ≠ 0 := fun h0 => hno_common_root cstar h0 hcstar_crit
  have hmax_pos : 0 < ‖f.eval cstar‖ := norm_pos_iff.mpr hf_cstar_ne
  set F : Polynomial ℂ := Polynomial.C μ * f
  have hF_deg : F.natDegree = k := by
    rw [Polynomial.natDegree_C_mul hμ0, hf_deg]
  have hF_eq : F.comp P = f.comp Q := by
    simp only [F, Polynomial.mul_comp, Polynomial.C_comp]
    exact hPQ.symm
  have hF_crit : (Polynomial.derivative F).eval cstar = 0 := by
    simp only [F, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hcstar_crit, mul_zero]
  have hsep : IsCoprime (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f) := by
    have hno_root : ∀ z : ℂ, (f - Polynomial.C (F.eval cstar)).eval z = 0 →
        (Polynomial.derivative f).eval z ≠ 0 := by
      intro z hz1 hz2
      have hz_mem : z ∈ (Polynomial.derivative f).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf'_ne).mpr hz2)
      have hle_max : ‖f.eval z‖ ≤ ‖f.eval cstar‖ := hcstar_max z hz_mem
      have hfz_eq : f.eval z = μ * f.eval cstar := by
        simp only [F, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul] at hz1
        linear_combination hz1
      have hnorm_gt : ‖f.eval cstar‖ < ‖f.eval z‖ := by
        rw [hfz_eq, norm_mul]
        nlinarith
      linarith
    set d := EuclideanDomain.gcd (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f)
    have hd_deg0 : d.degree = 0 := by
      by_contra hne0
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hne0
      have hz1 : (f - Polynomial.C (F.eval cstar)).eval z = 0 := by
        rcases EuclideanDomain.gcd_dvd_left (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f) with ⟨u, hu⟩
        rw [hu, Polynomial.eval_mul, hz, zero_mul]
      have hz2 : (Polynomial.derivative f).eval z = 0 := by
        rcases EuclideanDomain.gcd_dvd_right (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f) with ⟨u, hu⟩
        rw [hu, Polynomial.eval_mul, hz, zero_mul]
      exact hno_root z hz1 hz2
    have hd_unit : IsUnit d := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact hd_deg0
    obtain ⟨u, hu⟩ := hd_unit.exists_left_inv
    refine ⟨u * EuclideanDomain.gcdA (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f),
      u * EuclideanDomain.gcdB (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f)
    calc
      u * EuclideanDomain.gcdA (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f) *
            (f - Polynomial.C (F.eval cstar)) +
          u * EuclideanDomain.gcdB (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f) *
            Polynomial.derivative f
        = u * ((f - Polynomial.C (F.eval cstar)) *
            EuclideanDomain.gcdA (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f) +
          Polynomial.derivative f *
            EuclideanDomain.gcdB (f - Polynomial.C (F.eval cstar)) (Polynomial.derivative f)) := by ring
      _ = u * d := by rw [← hbez]
      _ = 1 := hu
  have hobs := poly_critical_value_obstruction
    (f := F) (g := f) (A := P) (B := Q)
    (by omega) (by omega) hP_deg hQ_deg hF_eq {cstar}
    (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact hF_crit)
    (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact hsep)
  have hlt := hobs.2
  rw [Finset.card_singleton, one_mul, hf_deg, hF_deg] at hlt
  omega

/-- **Proposition 13.22 (100% Unconditional — Sharpness Witness for Cross-Length `(4, 2)`)**:
Unlike equal-length polynomial Erdős #677 (which has ZERO nonconstant solutions for all `k ≥ 2`),
the cross-length equation `4 * f₂(B) = f₄(A)` admits the infinite polynomial family
`B = (A² + 5A + 2) / 2`, sharply attaining the boundary `|S| · ℓ = 1 · 2 < 4 = k` of
Theorem 13.20! -/
theorem poly_erdos677_cross_length_4_2_family (A : Polynomial ℂ) :
    let B : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) * (A ^ 2 + Polynomial.C 5 * A + Polynomial.C 2)
    Polynomial.C 4 * (blockPolyC 2).comp B = (blockPolyC 4).comp A := by
  intro B
  have hf2 : blockPolyC 2 = (Polynomial.X + 1) * (Polynomial.X + 2) := by
    unfold blockPolyC
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
    exact Or.inl (map_ofNat Polynomial.C 2)
  have hf4 : blockPolyC 4 =
      (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X + 3) * (Polynomial.X + 4) := by
    unfold blockPolyC
    simp [Finset.prod_range_succ]; ring
  rw [hf2, hf4]
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.ofNat_comp]
  have hhalf : 2 * Polynomial.C (1 / 2 : ℂ) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul]
    norm_num
  have h1 : 2 * (B + 1) = A ^ 2 + 5 * A + 4 := by
    dsimp only [B]
    simp only [map_ofNat]
    linear_combination (A ^ 2 + 5 * A + 2) * hhalf
  have h2 : 2 * (B + 2) = A ^ 2 + 5 * A + 6 := by
    dsimp only [B]
    simp only [map_ofNat]
    linear_combination (A ^ 2 + 5 * A + 2) * hhalf
  calc
    Polynomial.C 4 * ((B + 1) * (B + 2))
      = (2 * (B + 1)) * (2 * (B + 2)) := by simp only [map_ofNat]; ring
    _ = (A ^ 2 + 5 * A + 4) * (A ^ 2 + 5 * A + 6) := by rw [h1, h2]
    _ = (A + 1) * (A + 2) * (A + 3) * (A + 4) := by ring

end UnconditionalErdos677Breakthroughs

/-! ============================================================================
    PART III: EXPLICIT OPENAI FAMILY 385 (DEC 14) & FAMILY 384 (DEC 11)
    TRANSFERS TO INTEGER ERDŐS #677 (EXPLICITLY PARAMETERIZED)
    ============================================================================ -/

namespace OpenAIATGTransfers

open ATGBreakthroughs.Path11 ATGBreakthroughs.Path12

/-- Product of all simple prime factors `P(m) = ∏_{p ∥ m} p` (Definition 15.1 of OpenAI's
Dec 14, 2026 `Erdős–Mollin–Walsh` manuscript). -/
def simplePrimePart (m : ℕ) : ℕ :=
  (m.primeFactors.filter fun p => m.factorization p = 1).prod id

/-- Primorial `k# = ∏_{p ≤ k, p prime} p`. -/
def primorial (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter Nat.Prime).prod id

/-- The `> k`-rough simple prime part of `m`: `∏_{p > k, p ∥ m} p`. -/
def roughSimplePrimePart (k m : ℕ) : ℕ :=
  (m.primeFactors.filter fun p => k < p ∧ m.factorization p = 1).prod id

lemma simplePrimePart_pos (m : ℕ) : 0 < simplePrimePart m := by
  unfold simplePrimePart
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma primorial_pos (k : ℕ) : 0 < primorial k := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma roughSimplePrimePart_pos (k m : ℕ) : 0 < roughSimplePrimePart k m := by
  unfold roughSimplePrimePart
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma roughSimplePrimePart_dvd (k m : ℕ) (hm : m ≠ 0) : roughSimplePrimePart k m ∣ m := by
  unfold roughSimplePrimePart
  set S := m.primeFactors.filter fun p => k < p ∧ m.factorization p = 1
  have hS_ne : (S.prod id) ≠ 0 := (roughSimplePrimePart_pos k m).ne'
  rw [← Nat.factorization_le_iff_dvd hS_ne hm]
  intro q
  change (∏ p ∈ S, p).factorization q ≤ m.factorization q
  rw [Nat.factorization_prod (fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero),
      Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    simp only [hpr.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ S
  · simp only [Finset.sum_ite_eq', hq, ↓reduceIte]
    have h1 := (Finset.mem_filter.mp hq).2.2
    omega
  · simp [Finset.sum_ite_eq', hq]

/-- Exact statement of OpenAI's Dec 14, 2026 Family 385 Theorem `I:gap(ii)`
(`The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026.tex`,
proved via Simultaneous Adelic Comparison + Degree-12 cover of `ℙ¹` + Frequency-Interval
Product Formula):
for EVERY integer `N ≥ 2`, `P(N - 1) P(N) P(N + 1) > N^(5/3 - √(5/2)) / 1173`.
Note: TINY explicit constant `1173`, ZERO `tow_6`! -/
def OpenAI_Family385_EMW_SimplePrimeGap : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ((N : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) / 1173 <
      ((simplePrimePart (N - 1) * simplePrimePart N * simplePrimePart (N + 1) : ℕ) : ℝ)

/-- Every simple prime `p > k` dividing an entry `x ∈ Icc (n + 1) (n + k)` divides `blockLcm n k`
to exact multiplicity `1` (since `p > k` can divide at most one entry of the block!). -/
lemma simple_rough_prime_of_mem_block {n k x p : ℕ} (hx : x ∈ Finset.Icc (n + 1) (n + k))
    (hp : p.Prime) (hpk : k < p) (hpx : x.factorization p = 1) :
    p ∈ (blockLcm n k).primeFactors.filter (fun q => k < q ∧ (blockLcm n k).factorization q = 1) := by
  have hx_b := Finset.mem_Icc.mp hx
  have hk : 1 ≤ k := by omega
  have hM_ne : blockLcm n k ≠ 0 := (blockLcm_pos n k).ne'
  obtain ⟨i₀, hi₀_mem, hi₀_eq, _⟩ := exists_max_factorization_blockLcm (n := n) hk hp
  have hi₀_b := Finset.mem_Icc.mp hi₀_mem
  have hpx_dvd : p ∣ x := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
  have hM_ge1 : 1 ≤ (blockLcm n k).factorization p :=
    (hp.dvd_iff_one_le_factorization hM_ne).mp (dvd_trans hpx_dvd (Finset.dvd_lcm hx))
  have hi₀_dvd : p ∣ i₀ := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by rw [← hi₀_eq]; omega)
  have hi₀_x : i₀ = x := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : p ∣ x - i₀ := Nat.dvd_sub hpx_dvd hi₀_dvd
      have hle : p ≤ x - i₀ := Nat.le_of_dvd (by omega) hsub
      omega
    · have hsub : p ∣ i₀ - x := Nat.dvd_sub hi₀_dvd hpx_dvd
      have hle : p ≤ i₀ - x := Nat.le_of_dvd (by omega) hsub
      omega
  have hM_eq1 : (blockLcm n k).factorization p = 1 := by
    rw [hi₀_eq, hi₀_x, hpx]
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  exact ⟨⟨hp, (hp.dvd_iff_one_le_factorization hM_ne).mpr (by omega), hM_ne⟩, hpk, hM_eq1⟩

/-- For any `N` with `N - 1, N, N + 1 ∈ Icc (n + 1) (n + k)`, the product
`P(N - 1) * P(N) * P(N + 1)` divides `primorial k ^ 3 * roughSimplePrimePart k (blockLcm n k)`
(in fact, `P(x) ∣ primorial k * (∏_{p > k, p ∥ x} p)` for each `x`). -/
lemma simplePrimePart_dvd_primorial_mul_rough (k x : ℕ) :
    simplePrimePart x ∣
      primorial k * (x.primeFactors.filter fun p => k < p ∧ x.factorization p = 1).prod id := by
  unfold simplePrimePart primorial
  set S := x.primeFactors.filter fun p => x.factorization p = 1
  set S_lo := S.filter fun p => p ≤ k
  set S_hi := S.filter fun p => k < p
  have hpart : S = S_lo ∪ S_hi := by
    ext p; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases hle : p ≤ k; exact Or.inl ⟨hp, hle⟩; exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hS_hi_eq : S_hi = x.primeFactors.filter fun p => k < p ∧ x.factorization p = 1 := by
    ext p; simp only [S_hi, S, Finset.mem_filter]; tauto
  have hlo_sub : S_lo ⊆ (Finset.Icc 1 k).filter Nat.Prime := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp hp).1
    have hpk := (Finset.mem_filter.mp hp).2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hpk⟩, hpr⟩
  rw [hpart, Finset.prod_union hdisj, hS_hi_eq]
  exact mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ hlo_sub) (dvd_refl _)

/-- **Theorem 13.23 (Family 385 Transfer — Explicit Exponential-in-`k` / Polynomial-in-`n`
Simple-Prime-Core Lower Bound for EVERY Block `M(n, k)`, ZERO `tow_6`)**:
Assuming OpenAI's Dec 14, 2026 Family 385 Theorem `I:gap(ii)` (`OpenAI_Family385_EMW_SimplePrimeGap`),
for EVERY `n ≥ 0` and EVERY `k ≥ 3`, splitting `(n, n + k]` into `r = k / 3` disjoint consecutive
triples proves that the `> k`-rough simple-prime core of `M(n, k)` satisfies
`∏_{t=0}^{k/3 - 1} ((n + 3t + 2)^(5/3 - √(5/2)) / (1173 * (primorial k)^3)) < roughSimplePrimePart k (blockLcm n k)`! -/
theorem erdos677_family385_rough_simple_core_bound
    (hEMW : OpenAI_Family385_EMW_SimplePrimeGap) (n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (∏ t ∈ Finset.range (k / 3),
        ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) <
      ((1173 * (primorial k) ^ 3 : ℝ) ^ (k / 3)) * (roughSimplePrimePart k (blockLcm n k) : ℝ) := by
  let entrySet (x : ℕ) : Finset ℕ :=
    x.primeFactors.filter fun p => k < p ∧ x.factorization p = 1
  have hdisj_entries : ∀ x₁ ∈ Finset.Icc (n + 1) (n + k), ∀ x₂ ∈ Finset.Icc (n + 1) (n + k),
      x₁ ≠ x₂ → Disjoint (entrySet x₁) (entrySet x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hx1_b := Finset.mem_Icc.mp hx₁
    have hx2_b := Finset.mem_Icc.mp hx₂
    have hpk : k < p := (Finset.mem_filter.mp hp₁).2.1
    have hd1 : p ∣ x₁ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1
    have hd2 : p ∣ x₂ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd2 hd1)
      omega
    · have hle := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd1 hd2)
      omega
  let tripleSet (t : ℕ) : Finset ℕ :=
    entrySet (n + 3 * t + 1) ∪ entrySet (n + 3 * t + 2) ∪ entrySet (n + 3 * t + 3)
  set fullSet : Finset ℕ :=
    (blockLcm n k).primeFactors.filter fun p => k < p ∧ (blockLcm n k).factorization p = 1
  have hsub_full : ∀ t ∈ Finset.range (k / 3), tripleSet t ⊆ fullSet := by
    intro t ht p hp
    have ht' := Finset.mem_range.mp ht
    have h3t : 3 * t + 3 ≤ k := by omega
    simp only [tripleSet, Finset.mem_union] at hp
    rcases hp with (h1 | h2) | h3
    · have h' := Finset.mem_filter.mp h1
      exact simple_rough_prime_of_mem_block (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Nat.prime_of_mem_primeFactors h'.1) h'.2.1 h'.2.2
    · have h' := Finset.mem_filter.mp h2
      exact simple_rough_prime_of_mem_block (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Nat.prime_of_mem_primeFactors h'.1) h'.2.1 h'.2.2
    · have h' := Finset.mem_filter.mp h3
      exact simple_rough_prime_of_mem_block (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Nat.prime_of_mem_primeFactors h'.1) h'.2.1 h'.2.2
  have hdisj_triples : Set.Pairwise ((Finset.range (k / 3)) : Set ℕ) fun t₁ t₂ =>
      Disjoint (tripleSet t₁) (tripleSet t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    have h1 := Finset.mem_range.mp ht₁
    have h2 := Finset.mem_range.mp ht₂
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [tripleSet, Finset.mem_union] at hp1 hp2
    have hd : ∀ a b, a ∈ Finset.Icc (n + 1) (n + k) → b ∈ Finset.Icc (n + 1) (n + k) →
        a ≠ b → p ∈ entrySet a → p ∈ entrySet b → False :=
      fun a b ha hb hab hpa hpb => Finset.disjoint_left.mp (hdisj_entries a ha b hb hab) hpa hpb
    rcases hp1 with (h1a | h1b) | h1c <;> rcases hp2 with (h2a | h2b) | h2c
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1a h2a
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1a h2b
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1a h2c
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1b h2a
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1b h2b
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1b h2c
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1c h2a
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1c h2b
    · exact hd _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) h1c h2c
  have htriple_prod_eq : ∀ t ∈ Finset.range (k / 3),
      (tripleSet t).prod id =
        (entrySet (n + 3 * t + 1)).prod id * (entrySet (n + 3 * t + 2)).prod id *
          (entrySet (n + 3 * t + 3)).prod id := by
    intro t ht
    have h1 := Finset.mem_range.mp ht
    have hd12 : Disjoint (entrySet (n + 3 * t + 1)) (entrySet (n + 3 * t + 2)) :=
      hdisj_entries _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have hd13 : Disjoint (entrySet (n + 3 * t + 1)) (entrySet (n + 3 * t + 3)) :=
      hdisj_entries _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have hd23 : Disjoint (entrySet (n + 3 * t + 2)) (entrySet (n + 3 * t + 3)) :=
      hdisj_entries _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    simp only [tripleSet]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), Finset.prod_union hd12]
  have hprod_dvd_full : (∏ t ∈ Finset.range (k / 3), (tripleSet t).prod id) ∣
      roughSimplePrimePart k (blockLcm n k) := by
    rw [← Finset.prod_biUnion hdisj_triples]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.biUnion_subset.mpr hsub_full)
  have hprod_le_full : (∏ t ∈ Finset.range (k / 3), (tripleSet t).prod id) ≤
      roughSimplePrimePart k (blockLcm n k) :=
    Nat.le_of_dvd (roughSimplePrimePart_pos _ _) hprod_dvd_full
  have hstep : ∀ t ∈ Finset.range (k / 3),
      ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) <
        (1173 * (primorial k : ℝ) ^ 3) * (((tripleSet t).prod id : ℕ) : ℝ) := by
    intro t ht
    have hN2 : 2 ≤ n + 3 * t + 2 := by omega
    have hemw := hEMW (n + 3 * t + 2) hN2
    have hNm1 : (n + 3 * t + 2) - 1 = n + 3 * t + 1 := by omega
    have hNp1 : (n + 3 * t + 2) + 1 = n + 3 * t + 3 := by omega
    rw [hNm1, hNp1] at hemw
    have hdvd1 := simplePrimePart_dvd_primorial_mul_rough k (n + 3 * t + 1)
    have hdvd2 := simplePrimePart_dvd_primorial_mul_rough k (n + 3 * t + 2)
    have hdvd3 := simplePrimePart_dvd_primorial_mul_rough k (n + 3 * t + 3)
    have hprod_pos_3 : 0 < (primorial k) ^ 3 * (tripleSet t).prod id := by
      have hpos_e : ∀ x, 0 < (entrySet x).prod id := fun x =>
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      rw [htriple_prod_eq t ht]
      exact Nat.mul_pos (pow_pos (primorial_pos k) 3) (Nat.mul_pos (Nat.mul_pos (hpos_e _) (hpos_e _)) (hpos_e _))
    have hdvd_triple :
        simplePrimePart (n + 3 * t + 1) * simplePrimePart (n + 3 * t + 2) *
          simplePrimePart (n + 3 * t + 3) ∣
        (primorial k) ^ 3 * (tripleSet t).prod id := by
      rw [htriple_prod_eq t ht]
      have hmul := mul_dvd_mul (mul_dvd_mul hdvd1 hdvd2) hdvd3
      convert hmul using 1
      ring
    have hle_nat := Nat.le_of_dvd hprod_pos_3 hdvd_triple
    have hle_R : ((simplePrimePart (n + 3 * t + 1) * simplePrimePart (n + 3 * t + 2) *
          simplePrimePart (n + 3 * t + 3) : ℕ) : ℝ) ≤
        ((primorial k : ℝ) ^ 3) * (((tripleSet t).prod id : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    have hlt_1173 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1173)).mp hemw
    nlinarith
  -- Multiply the strict positive inequalities over `range (k / 3)` (`k / 3 ≥ 1`) by induction
  have hkr_pos : 1 ≤ k / 3 := by omega
  have hprod_lt :
      (∏ t ∈ Finset.range (k / 3), ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) <
      ∏ t ∈ Finset.range (k / 3), ((1173 * (primorial k : ℝ) ^ 3) * (((tripleSet t).prod id : ℕ) : ℝ)) := by
    have hpos_lhs : ∀ t, 0 < ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) :=
      fun t => Real.rpow_pos_of_pos (by positivity) _
    have hgen : ∀ r : ℕ, 1 ≤ r → r ≤ k / 3 →
        (∏ t ∈ Finset.range r, ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) <
        ∏ t ∈ Finset.range r, ((1173 * (primorial k : ℝ) ^ 3) * (((tripleSet t).prod id : ℕ) : ℝ)) := by
      intro r hr1 hrle
      induction r with
      | zero => omega
      | succ r ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hlast := hstep r (Finset.mem_range.mpr (by omega))
        by_cases hr0 : r = 0
        · subst hr0; simpa using hlast
        · have hprev := ih (by omega) (by omega)
          have hpos_r : 0 < ∏ t ∈ Finset.range r,
              ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) :=
            Finset.prod_pos fun t _ => hpos_lhs t
          have hpos_last : 0 < ((n + 3 * r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) :=
            hpos_lhs r
          exact mul_lt_mul'' hprev hlast hpos_r.le hpos_last.le
    exact hgen (k / 3) hkr_pos le_rfl
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod_lt
  have hcast_prod : (∏ t ∈ Finset.range (k / 3), (((tripleSet t).prod id : ℕ) : ℝ)) =
      ((∏ t ∈ Finset.range (k / 3), (tripleSet t).prod id : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast_prod] at hprod_lt
  have hfull_R : ((∏ t ∈ Finset.range (k / 3), (tripleSet t).prod id : ℕ) : ℝ) ≤
      (roughSimplePrimePart k (blockLcm n k) : ℝ) := by exact_mod_cast hprod_le_full
  have hconst_nonneg : 0 ≤ (1173 * (primorial k : ℝ) ^ 3) ^ (k / 3) := by positivity
  exact lt_of_lt_of_le hprod_lt (mul_le_mul_of_nonneg_left hfull_R hconst_nonneg)

/-- **Corollary 13.24 (Family 385 Transfer — Explicit Polynomial-Size Impossibility of
`> k`-Rough Powerful Blocks, ZERO `tow_6`)**:
Under OpenAI's Family 385 Theorem `I:gap(ii)`, if EVERY prime `p > k` dividing `M(n, k)` occurs
to order `≥ 2` (so `roughSimplePrimePart k (blockLcm n k) = 1`), then `n` satisfies the explicit
polynomial-size upper bound `(n + 2)^(5/3 - √(5/2)) < 1173 * (primorial k)^3`! -/
theorem erdos677_family385_no_powerful_rough_block
    (hEMW : OpenAI_Family385_EMW_SimplePrimeGap) (n : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (hpow : ∀ p, p.Prime → k < p → p ∣ blockLcm n k → 2 ≤ (blockLcm n k).factorization p) :
    ((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) < 1173 * (primorial k : ℝ) ^ 3 := by
  have hrough1 : roughSimplePrimePart k (blockLcm n k) = 1 := by
    unfold roughSimplePrimePart
    have hempty : (blockLcm n k).primeFactors.filter
        (fun p => k < p ∧ (blockLcm n k).factorization p = 1) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
      intro hp hpk h1
      have h2 := hpow p hp.1 hpk hp.2.1
      omega
    rw [hempty, Finset.prod_empty]
  have hbound := erdos677_family385_rough_simple_core_bound hEMW n hk
  rw [hrough1, Nat.cast_one, mul_one] at hbound
  have hchi_pos : 0 < (5 : ℝ) / 3 - Real.sqrt (5 / 2) := by
    have hsq : (5 : ℝ) / 2 < ((5 : ℝ) / 3) ^ 2 := by norm_num
    have hlt : Real.sqrt (5 / 2) < 5 / 3 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 3)]
      exact hsq
    linarith
  have hlhs_ge :
      (((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) ^ (k / 3) ≤
        ∏ t ∈ Finset.range (k / 3),
          ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) := by
    have hgen : ∀ r : ℕ,
        (((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) ^ r ≤
          ∏ t ∈ Finset.range r,
            ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hstep_le :
            ((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) ≤
              ((n + 3 * r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast (by omega : n + 2 ≤ n + 3 * r + 2)) hchi_pos.le
        exact mul_le_mul ih hstep_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact hgen (k / 3)
  have hpow_lt :
      (((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) ^ (k / 3) <
        (1173 * (primorial k : ℝ) ^ 3) ^ (k / 3) :=
    lt_of_le_of_lt hlhs_ge hbound
  by_contra hge
  have hle' : 1173 * (primorial k : ℝ) ^ 3 ≤ ((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2)) :=
    not_lt.mp hge
  have hpow_ge := pow_le_pow_left₀ (by positivity : 0 ≤ 1173 * (primorial k : ℝ) ^ 3) hle' (k / 3)
  linarith

/-- **Corollary 13.25 (Family 385 + Unconditional Difference-Block Synergy)**:
Combining OpenAI's Family 385 Theorem `I:gap(ii)` with our 100%-unconditional
`erdos677_difference_block_divisibility` (`M(n, k) ∣ M(m - n - k, 2k - 1)`):
for EVERY disjoint Erdős #677 collision `M(n, k) = M(m, k)` (`k ≥ 3`, `n + k ≤ m`), the
difference block `M(m - n - k, 2k - 1)` is divisible by `roughSimplePrimePart k (blockLcm n k)`
and therefore strictly satisfies the explicit Family 385 lower bound:
`∏_{t=0}^{k/3 - 1} (n + 3t + 2)^(5/3 - √(5/2)) < (1173 * (primorial k)^3)^(k/3) * M(m - n - k, 2k - 1)`. -/
theorem erdos677_family385_difference_block_simple_core
    (hEMW : OpenAI_Family385_EMW_SimplePrimeGap) {n m k : ℕ} (hk : 3 ≤ k) (hdisj : n + k ≤ m)
    (heq : blockLcm n k = blockLcm m k) :
    roughSimplePrimePart k (blockLcm n k) ∣ blockLcm (m - n - k) (2 * k - 1) ∧
    (∏ t ∈ Finset.range (k / 3),
        ((n + 3 * t + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 3 - Real.sqrt (5 / 2))) <
      ((1173 * (primorial k) ^ 3 : ℝ) ^ (k / 3)) *
        (blockLcm (m - n - k) (2 * k - 1) : ℝ) := by
  have hdvd1 : roughSimplePrimePart k (blockLcm n k) ∣ blockLcm n k :=
    roughSimplePrimePart_dvd k (blockLcm n k) (blockLcm_pos n k).ne'
  have hdvd2 : blockLcm n k ∣ blockLcm (m - n - k) (2 * k - 1) := by
    simpa [two_mul] using erdos677_difference_block_divisibility (by omega) (by omega) hdisj heq
  have hdvd : roughSimplePrimePart k (blockLcm n k) ∣ blockLcm (m - n - k) (2 * k - 1) :=
    dvd_trans hdvd1 hdvd2
  refine ⟨hdvd, ?_⟩
  have hle : (roughSimplePrimePart k (blockLcm n k) : ℝ) ≤ (blockLcm (m - n - k) (2 * k - 1) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (blockLcm_pos _ _) hdvd
  have hbase := erdos677_family385_rough_simple_core_bound hEMW n hk
  exact lt_of_lt_of_le hbase (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Short-interval prime bound implied by OpenAI's Dec 11, 2026 Family 384
`The-extended-Riemann-hypothesis` (Cramér–Schoenfeld–Dudek RH gap bound):
for every integer `m ≥ 4`, there is a prime `p` with `m < p ≤ m + C √m log m`. -/
def OpenAI_Family384_ERH_ShortIntervalPrime (C : ℝ) : Prop :=
  0 < C ∧ ∀ m : ℕ, 4 ≤ m →
    ∃ p : ℕ, p.Prime ∧ m < p ∧ (p : ℝ) ≤ (m : ℝ) + C * Real.sqrt (m : ℝ) * Real.log (m : ℝ)

/-- **Theorem 13.26 (Family 384 `ERH` Transfer — Square-Root Length Barrier for Erdős #677)**:
Assuming OpenAI's Dec 11, 2026 ERH short-interval prime bound with constant `C > 0`,
EVERY disjoint Erdős #677 collision `M(n, k) = M(m, k)` (`k ≥ 1`, `n + k ≤ m`, `m ≥ 4`)
MUST satisfy `k < C * √m * log m` (closing the entire large-`k` regime `k ≥ C √m log m`)! -/
theorem erdos677_family384_erh_sqrt_length_barrier {C : ℝ}
    (hERH : OpenAI_Family384_ERH_ShortIntervalPrime C)
    {n m k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) (hm4 : 4 ≤ m)
    (heq : blockLcm n k = blockLcm m k) :
    (k : ℝ) < C * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by
  by_contra hge
  have hle : C * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤ (k : ℝ) := not_lt.mp hge
  obtain ⟨p, hp, hm_lt, hp_le⟩ := hERH.2 m hm4
  have hp_le_mk_R : (p : ℝ) ≤ ((m + k : ℕ) : ℝ) := by
    push_cast; linarith
  have hp_le_mk : p ≤ m + k := by exact_mod_cast hp_le_mk_R
  exact erdos677_no_prime_power_gt_upper (a := 1) hk hp
    (by simpa using (by omega : n + k < p))
    (by simpa using hm_lt)
    (by simpa using hp_le_mk)
    heq

end OpenAIATGTransfers

end ATGBreakthroughs.Path13
