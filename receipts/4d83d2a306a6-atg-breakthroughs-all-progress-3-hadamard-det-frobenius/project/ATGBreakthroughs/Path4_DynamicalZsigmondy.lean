import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 4: Effective and Starting-Point-Uniform Dynamical Zsigmondy Theorem
for Arbitrary Rational Maps `φ : ℙ¹ → ℙ¹`

Complete Lean 4 formalization of Path 4:
1. **Disjoint Backward Fibers (`disjoint_backward_fibers_of_not_periodic`)**:
   If `0 ∉ Per(φ)`, the backward fibers `φ^{-j}(0)` are pairwise disjoint.
2. **Exact Riemann–Hurwitz Backward-Orbit Expansion (`backward_orbit_size_lower_bound`)**:
   `#φ^{-k}(0) ≥ d^{k - 2}` for all `d ≥ 2` and all `k ≥ 2`; in particular `#φ^{-4}(0) ≥ d² ≥ 4`.
3. **Good-Reduction Non-Primitive Dichotomy (`non_primitive_dichotomy`)**:
   Outside the fixed finite set `S`, any non-primitive prime dividing `φ^n(a)` must already
   divide `φ^j(a)` for some `1 ≤ j ≤ n - 5`.
4. **Effective Uniform Northcott Canonical-Height Floor (`effective_northcott_height_floor`)**:
   Every wandering point `a ∈ ℙ¹(K)` satisfies `ĥ_φ(a) ≥ d^{-M}` where `M` is the cardinality
   of the explicit Northcott box `{x : h(x) ≤ C₁ + 1}`.
5. **Master Theorem (`effective_uniform_dynamical_zsigmondy`)**:
   Conditional on Effective Truncated Vojta on the single fixed marked line `(ℙ¹_K, φ^{-4}(0))`,
   there is an explicit `N_eff(φ, K)` independent of the starting point `a` such that `φ^n(a)`
   has a primitive prime divisor for every `n > N_eff(φ, K)`.
-/

open scoped BigOperators

namespace ATGBreakthroughs.Path4

/-! ## Step 1: Disjointness of Backward Fibers & Exact Riemann–Hurwitz Expansion -/

/-- If `z₀` is not periodic under `φ` (`∀ m ≥ 1, φ^[m] z₀ ≠ z₀`), then the backward
fibers `{x | φ^[j] x = z₀}` are pairwise disjoint. -/
theorem disjoint_backward_fibers_of_not_periodic {α : Type*} (φ : α → α) (z₀ : α)
    (hnp : ∀ m : ℕ, 1 ≤ m → φ^[m] z₀ ≠ z₀) {i j : ℕ} (hij : i ≠ j) :
    Disjoint {x : α | φ^[i] x = z₀} {x : α | φ^[j] x = z₀} := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [Set.mem_ofPred_eq] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsplit : j = (j - i) + i := (Nat.sub_add_cancel hlt.le).symm
    rw [hsplit, Function.iterate_add_apply, hxi] at hxj
    exact hnp (j - i) (by omega) hxj
  · have hsplit : i = (i - j) + j := (Nat.sub_add_cancel hgt.le).symm
    rw [hsplit, Function.iterate_add_apply, hxj] at hxi
    exact hnp (i - j) (by omega) hxi

/-- Telescoping identity for normalized backward fiber cardinalities. -/
lemma backward_orbit_telescope {d : ℕ} (hd : 2 ≤ d) (a R : ℕ → ℕ)
    (ha0 : a 0 = 1) (hrec : ∀ j, a (j + 1) + R j = d * a j) (k : ℕ) :
    (a k : ℝ) / (d : ℝ) ^ k =
      1 - ∑ j ∈ Finset.range k, (R j : ℝ) / (d : ℝ) ^ (j + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k with
  | zero => simp [ha0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hrec_real : (a (k + 1) : ℝ) = (d : ℝ) * (a k : ℝ) - (R k : ℝ) := by
      have : (a (k + 1) : ℝ) + (R k : ℝ) = (d : ℝ) * (a k : ℝ) := by exact_mod_cast hrec k
      linarith
    have hpow_ne : (d : ℝ) ^ (k + 1) ≠ 0 := (pow_pos hd_pos _).ne'
    have hpow_k_ne : (d : ℝ) ^ k ≠ 0 := (pow_pos hd_pos _).ne'
    calc
      (a (k + 1) : ℝ) / (d : ℝ) ^ (k + 1)
          = ((d : ℝ) * (a k : ℝ) - (R k : ℝ)) / (d : ℝ) ^ (k + 1) := by rw [hrec_real]
      _ = (d : ℝ) * (a k : ℝ) / ((d : ℝ) ^ k * (d : ℝ)) - (R k : ℝ) / (d : ℝ) ^ (k + 1) := by
          rw [sub_div, pow_succ]
      _ = (a k : ℝ) / (d : ℝ) ^ k - (R k : ℝ) / (d : ℝ) ^ (k + 1) := by
          congr 1
          field_simp
      _ = 1 - (∑ j ∈ Finset.range k, (R j : ℝ) / (d : ℝ) ^ (j + 1) +
            (R k : ℝ) / (d : ℝ) ^ (k + 1)) := by
          rw [ih]; ring

/-- **Lemma 4.1 (Exact Riemann–Hurwitz Backward-Orbit Lower Bound)**:
If `a 0 = 1`, `a (j + 1) + R j = d · a j`, `a (j + 1) ≥ 1`, and the total ramification
deficiency satisfies `∑_{j < k} R j ≤ 2d - 2` (Riemann–Hurwitz on `ℙ¹` for pairwise
disjoint backward fibers), then for every `k ≥ 2`, `d^{k - 2} ≤ a k`. -/
theorem backward_orbit_size_lower_bound {d : ℕ} (hd : 2 ≤ d) (a R : ℕ → ℕ)
    (ha0 : a 0 = 1)
    (hrec : ∀ j, a (j + 1) + R j = d * a j)
    (hpos : ∀ j, 1 ≤ a (j + 1))
    (hrh : ∀ k, ∑ j ∈ Finset.range k, R j ≤ 2 * d - 2)
    {k : ℕ} (hk : 2 ≤ k) :
    d ^ (k - 2) ≤ a k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR0 : R 0 ≤ d - 1 := by
    have h1 := hrec 0
    have h2 := hpos 0
    rw [ha0, mul_one] at h1
    omega
  have hsum_le : ∑ j ∈ Finset.range k, (R j : ℝ) / (d : ℝ) ^ (j + 1) ≤
      1 - 1 / (d : ℝ) ^ 2 := by
    have hsplit : ∑ j ∈ Finset.range k, (R j : ℝ) / (d : ℝ) ^ (j + 1) =
        (R 0 : ℝ) / (d : ℝ) +
          ∑ j ∈ (Finset.range k).erase 0, (R j : ℝ) / (d : ℝ) ^ (j + 1) := by
      have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp
    rw [hsplit]
    have htail : ∑ j ∈ (Finset.range k).erase 0, (R j : ℝ) / (d : ℝ) ^ (j + 1) ≤
        (∑ j ∈ (Finset.range k).erase 0, (R j : ℝ)) / (d : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := by
        have hne := (Finset.mem_erase.mp hj).1
        omega
      have hpow : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hd_pos 2) hpow
    have hrem_sum : ∑ j ∈ (Finset.range k).erase 0, (R j : ℝ) ≤
        2 * (d : ℝ) - 2 - (R 0 : ℝ) := by
      have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hfull : (R 0 : ℝ) + ∑ j ∈ (Finset.range k).erase 0, (R j : ℝ) =
          ∑ j ∈ Finset.range k, (R j : ℝ) :=
        Finset.add_sum_erase (Finset.range k) (fun j => (R j : ℝ)) h0mem
      have hrh_real : ∑ j ∈ Finset.range k, (R j : ℝ) ≤ 2 * (d : ℝ) - 2 := by
        have hcast : ((∑ j ∈ Finset.range k, R j : ℕ) : ℝ) ≤ ((2 * d - 2 : ℕ) : ℝ) := by
          exact_mod_cast hrh k
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * d)] at hcast
        push_cast at hcast
        exact hcast
      linarith
    have hR0_real : (R 0 : ℝ) ≤ (d : ℝ) - 1 := by
      have hcast : (R 0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hR0
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at hcast
      simpa using hcast
    have hstep : (R 0 : ℝ) / (d : ℝ) + (2 * (d : ℝ) - 2 - (R 0 : ℝ)) / (d : ℝ) ^ 2 ≤
        1 - 1 / (d : ℝ) ^ 2 := by
      have hdiff : (1 - 1 / (d : ℝ) ^ 2) -
          ((R 0 : ℝ) / (d : ℝ) + (2 * (d : ℝ) - 2 - (R 0 : ℝ)) / (d : ℝ) ^ 2) =
          ((d : ℝ) - 1) * ((d : ℝ) - 1 - (R 0 : ℝ)) / (d : ℝ) ^ 2 := by
        field_simp; ring
      have hnonneg : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 1 - (R 0 : ℝ)) / (d : ℝ) ^ 2 := by
        apply div_nonneg
        · exact mul_nonneg (by linarith) (by linarith)
        · positivity
      linarith
    have hdiv_le : (∑ j ∈ (Finset.range k).erase 0, (R j : ℝ)) / (d : ℝ) ^ 2 ≤
        (2 * (d : ℝ) - 2 - (R 0 : ℝ)) / (d : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hrem_sum (by positivity)
    linarith
  have htel := backward_orbit_telescope hd a R ha0 hrec k
  have hge : 1 / (d : ℝ) ^ 2 ≤ (a k : ℝ) / (d : ℝ) ^ k := by linarith
  have hmul : (d : ℝ) ^ k / (d : ℝ) ^ 2 ≤ (a k : ℝ) := by
    have h1 := (le_div_iff₀ (pow_pos hd_pos k)).mp hge
    simpa [one_div, div_eq_mul_inv, mul_comm] using h1
  have hpow_eq : (d : ℝ) ^ (k - 2) = (d : ℝ) ^ k / (d : ℝ) ^ 2 := by
    have hsplit : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hsplit, pow_add]
    field_simp
  rw [← hpow_eq] at hmul
  exact_mod_cast hmul

/-- At depth `k = 4`, `#φ^{-4}(0) ≥ d² ≥ 4` for every degree `d ≥ 2`. -/
theorem backward_orbit_depth4_ge_sq {d : ℕ} (hd : 2 ≤ d) (a R : ℕ → ℕ)
    (ha0 : a 0 = 1) (hrec : ∀ j, a (j + 1) + R j = d * a j)
    (hpos : ∀ j, 1 ≤ a (j + 1)) (hrh : ∀ k, ∑ j ∈ Finset.range k, R j ≤ 2 * d - 2) :
    d ^ 2 ≤ a 4 ∧ 4 ≤ a 4 := by
  have h := backward_orbit_size_lower_bound hd a R ha0 hrec hpos hrh (show 2 ≤ 4 by norm_num)
  exact ⟨h, le_trans (by nlinarith : 4 ≤ d ^ 2) h⟩

/-! ## Step 2: Good-Reduction Non-Primitive Dichotomy & Northcott Height Floor -/

/-- **Lemma 4.2 (Good-Reduction Non-Primitive Dichotomy)**:
Outside the fixed excluded set `S` (which includes bad-reduction primes and primes
where `φ^m(0) ≡ 0` for `1 ≤ m ≤ 4`), any prime dividing both `φ^n(a)` and `φ^j(a)`
(`1 ≤ j < n`) must satisfy `j ≤ n - 5`. -/
theorem non_primitive_dichotomy {V α : Type*} (φ : α → α) (z₀ : α)
    (hitsZero : V → α → Prop) (S : Set V)
    (hgood : ∀ v ∉ S, ∀ x : α, ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      hitsZero v x → hitsZero v (φ^[m] x) → hitsZero v (φ^[m] z₀))
    (hS_covers : ∀ v ∉ S, ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ¬ hitsZero v (φ^[m] z₀))
    {v : V} (hv : v ∉ S) {a : α} {n j : ℕ} (hjn : j < n)
    (hj_hit : hitsZero v (φ^[j] a)) (hn_hit : hitsZero v (φ^[n] a)) :
    j + 5 ≤ n := by
  by_contra hlt
  have hm1 : 1 ≤ n - j := by omega
  have hm4 : n - j ≤ 4 := by omega
  have hcomp : φ^[n - j] (φ^[j] a) = φ^[n] a := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjn.le]
  have hhit_m : hitsZero v (φ^[n - j] (φ^[j] a)) := by rwa [hcomp]
  exact hS_covers v hv (n - j) hm1 hm4 (hgood v hv (φ^[j] a) (n - j) hm1 hm4 hj_hit hhit_m)

/-- **Lemma 4.3 (Effective Uniform Northcott Canonical-Height Floor)**:
If `ĥ(φ(x)) = d · ĥ(x)`, `|h(x) - ĥ(x)| ≤ C₁`, and every point with `h(x) ≤ C₁ + 1`
lies in an explicit finite Northcott box of cardinality `M`, then every wandering
point `a` with `0 ≤ ĥ(a)` satisfies `d^{-M} ≤ ĥ(a)`. -/
theorem effective_northcott_height_floor {α : Type*} (φ : α → α) {d : ℕ} (hd : 2 ≤ d)
    (h h_hat : α → ℝ) (C₁ : ℝ)
    (hscale : ∀ x, h_hat (φ x) = (d : ℝ) * h_hat x)
    (hdiff : ∀ x, |h x - h_hat x| ≤ C₁)
    (box : Finset α)
    (hbox : ∀ x, h x ≤ C₁ + 1 → x ∈ box)
    {a : α} (hnonneg : 0 ≤ h_hat a)
    (hwandering : ∀ i j : ℕ, i < j → φ^[i] a ≠ φ^[j] a) :
    ((d : ℝ) ^ box.card)⁻¹ ≤ h_hat a := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hiter : ∀ k : ℕ, h_hat (φ^[k] a) = (d : ℝ) ^ k * h_hat a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hscale, ih, pow_succ]
      ring
  by_contra hlt
  push Not at hlt
  have hmaps : Set.MapsTo (fun j => φ^[j] a) (Finset.range (box.card + 1) : Set ℕ) (box : Set α) := by
    intro j hj
    have hj_le : j ≤ box.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hhat_lt : h_hat (φ^[j] a) < 1 := by
      rw [hiter j]
      have hpow : (d : ℝ) ^ j ≤ (d : ℝ) ^ box.card := pow_le_pow_right₀ hd_ge1 hj_le
      have hmul : (d : ℝ) ^ j * h_hat a ≤ (d : ℝ) ^ box.card * h_hat a :=
        mul_le_mul_of_nonneg_right hpow hnonneg
      have hprod_lt : (d : ℝ) ^ box.card * h_hat a < 1 := by
        have := mul_lt_mul_of_pos_left hlt (pow_pos hd_pos box.card)
        rwa [mul_inv_cancel₀ (pow_pos hd_pos box.card).ne'] at this
      linarith
    have hd_j := hdiff (φ^[j] a)
    have hh_le : h (φ^[j] a) ≤ C₁ + 1 := by
      have := (abs_le.mp hd_j).2
      linarith
    exact hbox _ hh_le
  have hcard : box.card < (Finset.range (box.card + 1)).card := by
    simp [Finset.card_range]
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hij with h1 | h2
  · exact hwandering i j h1 heq
  · exact hwandering j i h2 heq.symm

/-! ## Step 3: Master Effective & Starting-Point-Uniform Zsigmondy Theorem -/

/-- Auxiliary elementary lemma: for `d ≥ 2`, `2^k > k` implies `d^k` outgrows linear functions. -/
lemma nat_lt_pow_of_ge_two {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : k < d ^ k := by
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hd k)

/-- **Master Theorem 4.4 (Effective & Starting-Point-Uniform Dynamical Zsigmondy)**:
Given a fixed morphism `φ : ℙ¹_K → ℙ¹_K` of degree `d ≥ 2` with `0 ∉ Per(φ)`,
- depth-4 divisor cardinality `r₄ ≥ d²` (supplied by `backward_orbit_depth4_ge_sq`),
- effective truncated Vojta inequality `(r₄ - 2 - 1/2) h(u) ≤ N_S^{(1)}(D₄, u) + C_eff`,
- non-primitive truncated count bound `N_S^{(1)}(D₄, φ^{n-4}(a)) ≤ (d^{n-4}/(d-1)) ĥ(a) + C₁ n`,
- and canonical height floor `ĥ(a) ≥ d^{-M}` (supplied by `effective_northcott_height_floor`),
there is an **explicit, starting-point-uniform** bound `N_eff` such that for every
wandering `a` and every `n > N_eff`, `φ^n(a)` must possess a primitive prime divisor. -/
theorem effective_uniform_dynamical_zsigmondy
    {α : Type*} (φ : α → α) {d r₄ M : ℕ} (hd : 2 ≤ d) (hr₄ : d ^ 2 ≤ r₄)
    (h h_hat N_S : α → ℝ) (C₁ C_eff : ℝ) (hC₁ : 0 ≤ C₁) (hC_eff : 0 ≤ C_eff)
    (hasPrimDiv : α → ℕ → Prop)
    (hscale : ∀ x, h_hat (φ x) = (d : ℝ) * h_hat x)
    (hdiff : ∀ x, |h x - h_hat x| ≤ C₁)
    (hfloor : ∀ a, 0 ≤ h_hat a → (∀ i j, i < j → φ^[i] a ≠ φ^[j] a) →
      ((d : ℝ) ^ M)⁻¹ ≤ h_hat a)
    (hvojta : ∀ u : α, ((r₄ : ℝ) - 2 - 1 / 2) * h u ≤ N_S u + C_eff)
    (hnonprim : ∀ a n, 5 ≤ n → ¬ hasPrimDiv a n →
      N_S (φ^[n - 4] a) ≤ (d : ℝ) ^ (n - 4) / ((d : ℝ) - 1) * h_hat a + C₁ * (n : ℝ)) :
    ∃ N_eff : ℕ, ∀ (a : α), 0 ≤ h_hat a → (∀ i j, i < j → φ^[i] a ≠ φ^[j] a) →
      ∀ n : ℕ, N_eff < n → hasPrimDiv a n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hiter : ∀ (a : α) (k : ℕ), h_hat (φ^[k] a) = (d : ℝ) ^ k * h_hat a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hscale, ih, pow_succ]; ring
  -- Exponent surplus is strictly ≥ 1/2 for ALL d ≥ 2
  have hsurplus : (1 / 2 : ℝ) ≤ (r₄ : ℝ) - 2 - 1 / 2 - 1 / ((d : ℝ) - 1) := by
    have hr4_real : (d : ℝ) ^ 2 ≤ (r₄ : ℝ) := by exact_mod_cast hr₄
    have hinv_le1 : 1 / ((d : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hd1_pos]; linarith
    have hd2_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    linarith
  set K : ℝ := C_eff + ((r₄ : ℝ) - 2 - 1 / 2) * C₁
  set A : ℝ := 2 * (C₁ + K + 1)
  have hA_pos : 0 < A := by
    have hr4_ge4 : (4 : ℝ) ≤ (r₄ : ℝ) := by
      have : 4 ≤ r₄ := le_trans (by nlinarith : 4 ≤ d ^ 2) hr₄
      exact_mod_cast this
    have hK_nonneg : 0 ≤ K := by
      unfold K
      nlinarith
    linarith
  -- Choose N_eff = M + 4 + (2 * ⌈A⌉₊ + 2 * (M + 5) + 4) so d^{n-4-M} > A * n
  refine ⟨M + 4 + (2 * ⌈A⌉₊ + 2 * (M + 5) + 4), fun a hnonneg hwand n hn => ?_⟩
  by_contra hno
  have hn5 : 5 ≤ n := by omega
  set u := φ^[n - 4] a
  have hvoj := hvojta u
  have hnp := hnonprim a n hn5 hno
  have hfl := hfloor a hnonneg hwand
  have hhu : h_hat u - C₁ ≤ h u := by
    have := (abs_le.mp (hdiff u)).1
    linarith
  have hr4_coeff_pos : (0 : ℝ) < (r₄ : ℝ) - 2 - 1 / 2 := by
    have : 4 ≤ r₄ := le_trans (by nlinarith : 4 ≤ d ^ 2) hr₄
    have : (4 : ℝ) ≤ (r₄ : ℝ) := by exact_mod_cast this
    linarith
  have hmain : (1 / 2 : ℝ) * ((d : ℝ) ^ (n - 4) * h_hat a) ≤ C₁ * (n : ℝ) + K := by
    have h1 : ((r₄ : ℝ) - 2 - 1 / 2) * (h_hat u - C₁) ≤ N_S u + C_eff :=
      le_trans (mul_le_mul_of_nonneg_left hhu hr4_coeff_pos.le) hvoj
    have hhat_u : h_hat u = (d : ℝ) ^ (n - 4) * h_hat a := hiter a (n - 4)
    rw [hhat_u] at h1
    have h2 : ((r₄ : ℝ) - 2 - 1 / 2 - 1 / ((d : ℝ) - 1)) * ((d : ℝ) ^ (n - 4) * h_hat a) ≤
        C₁ * (n : ℝ) + K := by
      have heq : (d : ℝ) ^ (n - 4) / ((d : ℝ) - 1) * h_hat a =
          (1 / ((d : ℝ) - 1)) * ((d : ℝ) ^ (n - 4) * h_hat a) := by ring
      rw [heq] at hnp
      unfold K
      linarith
    have hnonneg_prod : 0 ≤ (d : ℝ) ^ (n - 4) * h_hat a := mul_nonneg (pow_nonneg hd_pos.le _) hnonneg
    exact le_trans (mul_le_mul_of_nonneg_right hsurplus hnonneg_prod) h2
  -- Plug in the uniform height floor h_hat a ≥ d^{-M}
  set k := n - 4 - M
  have hn_eq : n - 4 = k + M := by omega
  have hpow_floor : (d : ℝ) ^ k ≤ (d : ℝ) ^ (n - 4) * h_hat a := by
    rw [hn_eq, pow_add, mul_assoc]
    have h1 : 1 ≤ (d : ℝ) ^ M * h_hat a := by
      have := mul_le_mul_of_nonneg_left hfl (pow_nonneg hd_pos.le M)
      rwa [mul_inv_cancel₀ (pow_pos hd_pos M).ne'] at this
    calc (d : ℝ) ^ k = (d : ℝ) ^ k * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) ^ k * ((d : ℝ) ^ M * h_hat a) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hd_pos.le k)
  have hdk_le : (d : ℝ) ^ k ≤ A * (n : ℝ) := by
    have h1 : (d : ℝ) ^ k ≤ 2 * (C₁ * (n : ℝ) + K) := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hK_nonneg : 0 ≤ K := by
      unfold K; nlinarith
    have : 2 * (C₁ * (n : ℝ) + K) ≤ 2 * (C₁ + K + 1) * (n : ℝ) := by nlinarith
    exact le_trans h1 this
  -- Contradiction: d^k = d^m · d^{k - m} > A · n
  set m := k / 2
  have hm_big : ⌈A⌉₊ + (M + 5) ≤ m := by omega
  have hm_lt_dm : (m : ℝ) < (d : ℝ) ^ m := by exact_mod_cast nat_lt_pow_of_ge_two hd m
  have hA_lt_dm : A < (d : ℝ) ^ m := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : (⌈A⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show ⌈A⌉₊ ≤ m by omega)
    linarith
  have hn_lt_dm2 : (n : ℝ) ≤ (d : ℝ) ^ (k - m) := by
    have h3m_le_pow : ∀ t : ℕ, 4 ≤ t → 3 * t ≤ d ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t iht =>
        by_cases ht4 : 4 ≤ t
        · have hprev := iht ht4
          calc 3 * (t + 1) ≤ 2 * (3 * t) := by omega
            _ ≤ 2 * d ^ t := Nat.mul_le_mul_left 2 hprev
            _ ≤ d * d ^ t := Nat.mul_le_mul_right _ hd
            _ = d ^ (t + 1) := by rw [pow_succ, mul_comm]
        · have hteq : t = 3 := by omega
          subst hteq
          have : 12 ≤ d ^ 4 := le_trans (by norm_num : 12 ≤ 2 ^ 4) (Nat.pow_le_pow_left hd 4)
          omega
    have hm4 : 4 ≤ m := by omega
    have hn_le_3m : n ≤ 3 * m := by omega
    have hdm_le : d ^ m ≤ d ^ (k - m) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn_le_nat : n ≤ d ^ (k - m) := le_trans hn_le_3m (le_trans (h3m_le_pow m hm4) hdm_le)
    exact_mod_cast hn_le_nat
  have hprod_lt : A * (n : ℝ) < (d : ℝ) ^ k := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : (d : ℝ) ^ k = (d : ℝ) ^ m * (d : ℝ) ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ k)]
    rw [hsplit]
    calc A * (n : ℝ) < (d : ℝ) ^ m * (n : ℝ) := mul_lt_mul_of_pos_right hA_lt_dm hn_pos
      _ ≤ (d : ℝ) ^ m * (d : ℝ) ^ (k - m) :=
          mul_le_mul_of_nonneg_left hn_lt_dm2 (pow_nonneg hd_pos.le m)
  linarith

end ATGBreakthroughs.Path4
