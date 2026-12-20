import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path1_LocalRoots
import ATGBreakthroughs.Path1_SieveBridge

/-!
# Path 1 (Part 5): Euler Product, Strict Positivity of `sqfreeDensity f`, and Infinitude

Closes the final mathematical subtlety in Path 1: proves directly from `rho_mul_of_coprime`,
`rho_prime_pow_le_good`, and `sqfreeDensity_summable_and_tail` that:
1. **`sqfreeEulerPartial_eq_sum_powerset`**: For every finite set `P` of primes,
   `∏ p ∈ P, (1 - ρ_f(p²)/p²) = ∑ s ∈ P.powerset, sqfreeDensityTerm f (s.prod id)`.
2. **`sqfreeEulerPartial_approx_sqfreeDensity`**: Quantitative Euler-product convergence
   `|sqfreeEulerPartial f N - sqfreeDensity f| ≤ C_euler / √N`, hence
   `Tendsto (sqfreeEulerPartial f) atTop (nhds (sqfreeDensity f))`.
3. **`sqfreeDensity_pos_of_no_fixed_sq_divisor`**: Whenever `f` is `ℚ`-squarefree and has no
   fixed square prime divisor (`∀ p, p.Prime → ∃ n : ℤ, ¬ (p² : ℤ) ∣ f.eval n`),
   `0 < sqfreeDensity f`.
4. **`sqfree_values_positive_density_and_infinite`**: Conditional **ONLY** on `ATGTheoremB_Affine`,
   every `ℚ`-squarefree `f ∈ ℤ[X]` of degree `d ≥ 2` without a fixed square prime divisor takes
   squarefree values on a set of **strictly positive natural density** `c_f > 0` (with power-saving
   error `O(X^{1 - γ/2})`) and in particular takes **infinitely many** squarefree values.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path1

/-- Local Euler factor `1 - ρ_f(p²) / p²` at a prime `p`. -/
noncomputable def sqfreeEulerFactor (f : Polynomial ℤ) (p : ℕ) : ℝ :=
  1 - (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2)

/-- Truncated Euler product `∏_{p ≤ N, p prime} (1 - ρ_f(p²) / p²)`. -/
noncomputable def sqfreeEulerPartial (f : Polynomial ℤ) (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, sqfreeEulerFactor f p

/-! ## Step 1: Finite Euler Product Expansion via CRT Multiplicativity -/

lemma rho_one (f : Polynomial ℤ) : rho f 1 = 1 := by
  unfold rho localRoots
  have h : (Finset.range 1).filter (fun a : ℕ => ((1 : ℕ) : ℤ) ∣ f.eval (a : ℤ)) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.cast_one, one_dvd,
      and_true]
    omega
  rw [h, Finset.card_singleton]

lemma sqfreeDensityTerm_one (f : Polynomial ℤ) : sqfreeDensityTerm f 1 = 1 := by
  unfold sqfreeDensityTerm
  simp [rho_one]

lemma sqfreeDensityTerm_mul_prime (f : Polynomial ℤ) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hcop : Nat.Coprime p m) :
    sqfreeDensityTerm f (p * m) =
      (-(rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2)) * sqfreeDensityTerm f m := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hm0 : m ≠ 0 := by omega
  have hpm0 : p * m ≠ 0 := Nat.mul_ne_zero hp0 hm0
  unfold sqfreeDensityTerm
  simp only [hpm0, hm0, ↓reduceIte]
  have hmu : ArithmeticFunction.moebius (p * m) =
      ArithmeticFunction.moebius p * ArithmeticFunction.moebius m :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hmu_p : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp
  have hrho : rho f ((p * m) ^ 2) = rho f (p ^ 2) * rho f (m ^ 2) := by
    rw [mul_pow]
    exact rho_mul_of_coprime f (Nat.one_le_pow 2 p hp.pos) (Nat.one_le_pow 2 m (by omega))
      (hcop.pow 2 2)
  rw [hmu, hmu_p, hrho]
  push_cast
  ring

/-- For any finite set `P` of primes, the product of local Euler factors equals the sum of
`sqfreeDensityTerm f (s.prod id)` over subsets `s ⊆ P`. -/
lemma prod_sqfreeEulerFactor_eq_sum_powerset (f : Polynomial ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, sqfreeEulerFactor f p =
      ∑ s ∈ P.powerset, sqfreeDensityTerm f (s.prod id) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp [sqfreeDensityTerm_one]
  | @insert p t hp_not ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not, ih ht]
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ s ∈ t.powerset.image (insert p), sqfreeDensityTerm f (s.prod id) =
            ∑ s ∈ t.powerset, sqfreeDensityTerm f ((insert p s).prod id) := by
        refine Finset.sum_image ?_
        intro s₁ hs₁ s₂ hs₂ heq
        have hp1 : p ∉ s₁ := fun h => hp_not (Finset.mem_powerset.mp hs₁ h)
        have hp2 : p ∉ s₂ := fun h => hp_not (Finset.mem_powerset.mp hs₂ h)
        have h1 := congrArg (fun u => u.erase p) heq
        simpa [Finset.erase_insert hp1, Finset.erase_insert hp2] using h1
      rw [himg]
      have hterm :
          ∑ s ∈ t.powerset, sqfreeDensityTerm f ((insert p s).prod id) =
            (-(rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2)) *
              ∑ s ∈ t.powerset, sqfreeDensityTerm f (s.prod id) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hst : s ⊆ t := Finset.mem_powerset.mp hs
        have hps : p ∉ s := fun h => hp_not (hst h)
        rw [Finset.prod_insert hps]
        have hs_pos : 1 ≤ s.prod id :=
          Finset.prod_pos fun q hq => (ht q (hst hq)).pos
        have hcop : Nat.Coprime p (s.prod id) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq' := ht q (hst hq)
          have hne : p ≠ q := fun h => hps (h ▸ hq)
          exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
            hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hdvd)
        exact sqfreeDensityTerm_mul_prime f hp hs_pos hcop
      rw [hterm]
      unfold sqfreeEulerFactor
      ring
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hs2
      have hmem : p ∈ insert p s' := Finset.mem_insert_self p s'
      exact hp_not (Finset.mem_powerset.mp hs1 hmem)

/-- The prime factors of a product of distinct primes recover the exact Finset. -/
lemma primeFactors_prod_id_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (s.prod id).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp_not ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have ht_ne : t.prod id ≠ 0 :=
      (Finset.prod_pos fun q hq => (ht q hq).pos).ne'
    rw [Finset.prod_insert hp_not, id_eq, Nat.primeFactors_mul hp.ne_zero ht_ne,
      hp.primeFactors, ih ht]
    ext q
    simp

/-- For any squarefree `m ≥ 1`, `m.primeFactors.prod id = m`. -/
lemma prod_primeFactors_eq_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.primeFactors.prod id = m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hfac := Nat.prod_primeFactors_pow_factorization hm0
  have h1 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m.primeFactors.prod id := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ m.factorization p := (hp_prime.dvd_iff_one_le_factorization hm0).mp hdvd
    have hnot2 : ¬ p ^ 2 ∣ m := fun h2 => by
      have hunit : IsUnit p := hm p (by simpa [sq] using h2)
      exact hp_prime.ne_one (Nat.isUnit_iff.mp hunit)
    have hlt2 : m.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hnot2 (dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd m p))
    have heq1 : m.factorization p = 1 := by omega
    rw [heq1, pow_one, id_eq]
  rw [← h1]
  exact hfac.symm

/-! ## Step 2: Quantitative Euler-Product Convergence to `sqfreeDensity f` -/

/-- **Theorem E1 (Quantitative Euler-Product Approximation)**:
For any `ℚ`-squarefree `f ∈ ℤ[X]`, there exists `C_euler > 0` such that for every `N ≥ 1`,
`|sqfreeEulerPartial f N - sqfreeDensity f| ≤ C_euler / √N`.
In particular, `sqfreeEulerPartial f N → sqfreeDensity f` as `N → ∞`. -/
theorem sqfreeEulerPartial_approx_sqfreeDensity {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    (∃ C_euler : ℝ, 0 < C_euler ∧ ∀ N : ℕ, 1 ≤ N →
      |sqfreeEulerPartial f N - sqfreeDensity f| ≤ C_euler / Real.sqrt (N : ℝ)) ∧
    Filter.Tendsto (sqfreeEulerPartial f) Filter.atTop (nhds (sqfreeDensity f)) := by
  classical
  obtain ⟨_, C_tail, hCtail_pos, htail⟩ := sqfreeDensity_summable_and_tail hsqf
  obtain ⟨C, hC_pos, hC⟩ := rho_sq_le_rpow hsqf (show (0 : ℝ) < 1 / 2 by norm_num)
  have hterm_le : ∀ m : ℕ, |sqfreeDensityTerm f m| ≤ C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; simp [sqfreeDensityTerm]
    · have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold sqfreeDensityTerm
      simp only [hm0, ↓reduceIte]
      have hrho_abs : |(rho f (m ^ 2) : ℝ)| = (rho f (m ^ 2) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have hm2_abs : |(m : ℝ) ^ 2| = (m : ℝ) ^ 2 :=
        abs_of_nonneg (pow_nonneg hm_pos.le 2)
      rw [abs_div, abs_mul, hrho_abs, hm2_abs]
      have hmu := abs_moebius_le_one m
      have hrho := hC m hm1
      have hnum : |(ArithmeticFunction.moebius m : ℝ)| * (rho f (m ^ 2) : ℝ) ≤
          C * (m : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : |(ArithmeticFunction.moebius m : ℝ)| * (rho f (m ^ 2) : ℝ) ≤
            1 * (rho f (m ^ 2) : ℝ) := mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
        linarith
      have hdiv : |(ArithmeticFunction.moebius m : ℝ)| * (rho f (m ^ 2) : ℝ) / (m : ℝ) ^ 2 ≤
          C * (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hm_pos.le 2)
      have hrpow_eq : C * (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 =
          C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
        have hsplit : (m : ℝ) ^ (2 : ℕ) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_natCast]; norm_num
        rw [hsplit]
        have hne1 : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        have hne2 : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp
      rwa [hrpow_eq] at hdiv
  have hquant : ∀ N : ℕ, 1 ≤ N →
      |sqfreeEulerPartial f N - sqfreeDensity f| ≤ (2 * C + C_tail) / Real.sqrt (N : ℝ) := by
    intro N hN
    set P_N : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
    have hPN_prime : ∀ p ∈ P_N, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    set S_N : Finset ℕ := P_N.powerset.image (fun s => s.prod id)
    have heuler_sum : sqfreeEulerPartial f N = ∑ m ∈ S_N, sqfreeDensityTerm f m := by
      unfold sqfreeEulerPartial
      rw [prod_sqfreeEulerFactor_eq_sum_powerset f P_N hPN_prime]
      symm
      refine Finset.sum_image ?_
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := primeFactors_prod_id_of_primes (fun p hp => hPN_prime p (Finset.mem_powerset.mp hs₁ hp))
      have h2 := primeFactors_prod_id_of_primes (fun p hp => hPN_prime p (Finset.mem_powerset.mp hs₂ hp))
      rw [← h1, ← h2, heq]
    -- Compare S_N with Icc 1 N: terms in (Icc 1 N) \ S_N are non-squarefree (so μ(m) = 0)
    have hdiff_eq :
        ∑ m ∈ S_N, sqfreeDensityTerm f m - ∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m =
          ∑ m ∈ S_N \ Finset.Icc 1 N, sqfreeDensityTerm f m := by
      have hdisj1 : Disjoint (S_N ∩ Finset.Icc 1 N) (S_N \ Finset.Icc 1 N) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hdisj2 : Disjoint (Finset.Icc 1 N ∩ S_N) (Finset.Icc 1 N \ S_N) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hS_split : ∑ m ∈ S_N, sqfreeDensityTerm f m =
          ∑ m ∈ S_N ∩ Finset.Icc 1 N, sqfreeDensityTerm f m +
            ∑ m ∈ S_N \ Finset.Icc 1 N, sqfreeDensityTerm f m := by
        rw [← Finset.sum_union hdisj1]
        congr 1
        ext m; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hI_split : ∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m =
          ∑ m ∈ Finset.Icc 1 N ∩ S_N, sqfreeDensityTerm f m +
            ∑ m ∈ Finset.Icc 1 N \ S_N, sqfreeDensityTerm f m := by
        rw [← Finset.sum_union hdisj2]
        congr 1
        ext m; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hzero_rem : ∑ m ∈ Finset.Icc 1 N \ S_N, sqfreeDensityTerm f m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmI := (Finset.mem_sdiff.mp hm).1
        have hmNotS := (Finset.mem_sdiff.mp hm).2
        have hnot_sqf : ¬ Squarefree m := by
          intro hmsqf
          apply hmNotS
          refine Finset.mem_image.mpr ⟨m.primeFactors, ?_, prod_primeFactors_eq_of_squarefree hmsqf⟩
          rw [Finset.mem_powerset]
          intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.prime_of_mem_primeFactors hp⟩
          · exact (Nat.prime_of_mem_primeFactors hp).one_le
          · have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hmI).1; omega
            exact le_trans (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp))
              (Finset.mem_Icc.mp hmI).2
        have hmu0 : ArithmeticFunction.moebius m = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf
        unfold sqfreeDensityTerm
        split_ifs <;> simp [hmu0]
      rw [hS_split, hI_split, hzero_rem, add_zero, Finset.inter_comm]
      ring
    set M := max N (S_N.sup id)
    have hsub_Ioc : S_N \ Finset.Icc 1 N ⊆ Finset.Ioc N M := by
      intro m hm
      have hmS := (Finset.mem_sdiff.mp hm).1
      have hmNotI := (Finset.mem_sdiff.mp hm).2
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmS
      have hpos : 1 ≤ s.prod id :=
        Finset.prod_pos fun p hp => (hPN_prime p (Finset.mem_powerset.mp hs hp)).pos
      have hgtN : N < s.prod id := by
        by_contra hle
        push Not at hle
        exact hmNotI (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
      have hleM : s.prod id ≤ M :=
        le_trans (Finset.le_sup (f := id) hmS) (le_max_right N _)
      exact Finset.mem_Ioc.mpr ⟨hgtN, hleM⟩
    have hdiff_bound :
        |sqfreeEulerPartial f N - ∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m| ≤
          2 * C / Real.sqrt (N : ℝ) := by
      rw [heuler_sum, hdiff_eq]
      calc
        |∑ m ∈ S_N \ Finset.Icc 1 N, sqfreeDensityTerm f m|
            ≤ ∑ m ∈ S_N \ Finset.Icc 1 N, |sqfreeDensityTerm f m| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc N M, |sqfreeDensityTerm f m| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc (fun _ _ _ => abs_nonneg _)
        _ ≤ ∑ m ∈ Finset.Ioc N M, C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) :=
              Finset.sum_le_sum fun m _ => hterm_le m
        _ = C * ∑ m ∈ Finset.Ioc N M, (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ C * (2 / Real.sqrt (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_inv_rpow_three_halves_le hN) hC_pos.le
        _ = 2 * C / Real.sqrt (N : ℝ) := by ring
    have htail_N := htail N hN
    have htri : |sqfreeEulerPartial f N - sqfreeDensity f| ≤
        |sqfreeEulerPartial f N - ∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m| +
        |sqfreeDensity f - ∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m| := by
      have h1 := abs_sub_le (sqfreeEulerPartial f N)
        (∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m) (sqfreeDensity f)
      rw [abs_sub_comm (∑ m ∈ Finset.Icc 1 N, sqfreeDensityTerm f m) (sqfreeDensity f)] at h1
      exact h1
    have hsum_div : 2 * C / Real.sqrt (N : ℝ) + C_tail / Real.sqrt (N : ℝ) =
        (2 * C + C_tail) / Real.sqrt (N : ℝ) := by ring
    linarith
  refine ⟨⟨2 * C + C_tail, by positivity, hquant⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := 2 * C + C_tail
  have hK_pos : 0 < K := by positivity
  refine ⟨max 1 (⌈(K / ε) ^ 2⌉₊ + 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : ⌈(K / ε) ^ 2⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1 : (K / ε) ^ 2 < (N : ℝ) := by
    have hceil : (K / ε) ^ 2 ≤ (⌈(K / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (⌈(K / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_big
    linarith
  have hsqrt_gt : K / ε < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) h1
  have hdiv_lt : K / Real.sqrt (N : ℝ) < ε := by
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [div_lt_iff₀ hsqrt_pos]
    have h2 := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hquant N hN1) hdiv_lt

/-! ## Step 3: Strict Positivity of `sqfreeDensity f` via Weierstrass Product Inequality -/

/-- Elementary Weierstrass product inequality: for any `u : ℕ → ℝ` with `0 ≤ u i ≤ 1` on `s`,
`1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i)`. -/
lemma one_sub_sum_le_prod_one_sub {s : Finset ℕ} {u : ℕ → ℝ}
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hua0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a t)
    have hua1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ u i := fun i hi => hu0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, u i ≤ 1 := fun i hi => hu1 i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, u i := Finset.sum_nonneg ht0
    have hih := ih ht0 ht1
    have hmul : (1 - u a) * (1 - ∑ i ∈ t, u i) ≤ (1 - u a) * ∏ i ∈ t, (1 - u i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- Telescoping bound: `∑ m ∈ Ioc B N, 1 / m^2 ≤ 1 / B` for all `1 ≤ B`. -/
lemma sum_Ioc_inv_sq_le {B N : ℕ} (hB : 1 ≤ B) :
    ∑ m ∈ Finset.Ioc B N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  by_cases hle : B ≤ N
  · have hstep : ∀ m : ℕ, 2 ≤ m →
        (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hsub : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        field_simp
        linarith
      rw [hsub]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      rw [hcast]
      nlinarith
    have htele : ∀ k : ℕ,
        ∑ m ∈ Finset.Ioc B (B + k), (1 : ℝ) / ((m : ℝ) ^ 2) ≤
          1 / (B : ℝ) - 1 / ((B + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ioc B (B + (k + 1)) =
            insert (B + k + 1) (Finset.Ioc B (B + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnotmem : B + k + 1 ∉ Finset.Ioc B (B + k) := by
          simp only [Finset.mem_Ioc]; omega
        rw [hsplit, Finset.sum_insert hnotmem]
        have hs := hstep (B + k + 1) (by omega)
        have hsub : B + k + 1 - 1 = B + k := by omega
        rw [hsub] at hs
        have hadd : B + (k + 1) = B + k + 1 := by omega
        rw [hadd]
        linarith
    have heq : B + (N - B) = N := Nat.add_sub_of_le hle
    have h1 := heq ▸ htele (N - B)
    have hnonneg : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- If `f` has no fixed square divisor at prime `p` (`∃ n : ℤ, ¬ p² ∣ f(n)`), then
`rho f (p²) < p²`, so the local Euler factor `1 - ρ_f(p²)/p²` is strictly positive. -/
lemma sqfreeEulerFactor_pos_of_not_fixed_sq {f : Polynomial ℤ} {p : ℕ} (hp : p.Prime)
    (hnofix : ∃ n : ℤ, ¬ ((p ^ 2 : ℕ) : ℤ) ∣ f.eval n) :
    0 < sqfreeEulerFactor f p := by
  obtain ⟨n, hn⟩ := hnofix
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hp2Z_pos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := Int.natCast_pos.mpr hp2_pos
  set r : ℕ := (n % ((p ^ 2 : ℕ) : ℤ)).toNat
  have hr_mod_nonneg : 0 ≤ n % ((p ^ 2 : ℕ) : ℤ) := Int.emod_nonneg n hp2Z_pos.ne'
  have hr_cast : (r : ℤ) = n % ((p ^ 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hr_mod_nonneg
  have hr_lt : r < p ^ 2 := by
    have hlt : n % ((p ^ 2 : ℕ) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := Int.emod_lt_of_pos n hp2Z_pos
    exact_mod_cast (hr_cast ▸ hlt)
  have hr_not_dvd : ¬ ((p ^ 2 : ℕ) : ℤ) ∣ f.eval (r : ℤ) := by
    intro hdvd
    apply hn
    have hsub_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ n - (r : ℤ) := by
      refine ⟨n / ((p ^ 2 : ℕ) : ℤ), ?_⟩
      have h := Int.mul_ediv_add_emod n ((p ^ 2 : ℕ) : ℤ)
      linarith
    have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ f.eval n - f.eval (r : ℤ) :=
      dvd_trans hsub_dvd (eval_sub_dvd f n (r : ℤ))
    have hadd := dvd_add hdiff hdvd
    simpa using hadd
  have hssub : localRoots f (p ^ 2) ⊂ Finset.range (p ^ 2) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hmem : r ∈ localRoots f (p ^ 2) := by
      rw [heq]; exact Finset.mem_range.mpr hr_lt
    exact hr_not_dvd (Finset.mem_filter.mp hmem).2
  have hcard_lt : rho f (p ^ 2) < p ^ 2 := by
    unfold rho
    simpa [Finset.card_range] using Finset.card_lt_card hssub
  have hreal_lt : (rho f (p ^ 2) : ℝ) < ((p : ℝ) ^ 2) := by exact_mod_cast hcard_lt
  unfold sqfreeEulerFactor
  have hp2R_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp.pos) 2
  have hdiv_lt : (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2) < 1 := (div_lt_one hp2R_pos).mpr hreal_lt
  linarith

/-- **Theorem E2 (Strict Positivity of the Singular Series `sqfreeDensity f`)**:
For every `ℚ`-squarefree `f ∈ ℤ[X]` with no fixed square prime divisor
(`∀ p, p.Prime → ∃ n : ℤ, ¬ (p² : ℤ) ∣ f.eval n`), `0 < sqfreeDensity f`. -/
theorem sqfreeDensity_pos_of_no_fixed_sq_divisor {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    (hnofix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p ^ 2 : ℕ) : ℤ) ∣ f.eval n) :
    0 < sqfreeDensity f := by
  classical
  have hf_ne : f ≠ 0 := fun h0 => hsqf.ne_zero (by simp [h0])
  have hlc_pos : 1 ≤ f.leadingCoeff.natAbs := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  obtain ⟨R, A, B_bez, hRpos, hbez⟩ := exists_bezout_deriv hsqf
  set B : ℕ := max (R * f.leadingCoeff.natAbs + 1) (2 * f.natDegree + 2)
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpartial_B_pos : 0 < sqfreeEulerPartial f B := by
    unfold sqfreeEulerPartial
    exact Finset.prod_pos fun p hp =>
      sqfreeEulerFactor_pos_of_not_fixed_sq (Finset.mem_filter.mp hp).2
        (hnofix p (Finset.mem_filter.mp hp).2)
  have hlower : ∀ N : ℕ, B ≤ N → sqfreeEulerPartial f B / 2 ≤ sqfreeEulerPartial f N := by
    intro N hBN
    have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
        (Finset.Icc 1 B).filter Nat.Prime ∪ (Finset.Ioc B N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hp1, hpN⟩, hpr⟩
        by_cases hpB : p ≤ B
        · exact Or.inl ⟨⟨hp1, hpB⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hpN⟩, hpr⟩
      · rintro (⟨⟨hp1, hpB⟩, hpr⟩ | ⟨⟨hpB, hpN⟩, hpr⟩)
        · exact ⟨⟨hp1, le_trans hpB hBN⟩, hpr⟩
        · exact ⟨⟨by omega, hpN⟩, hpr⟩
    have hdisj : Disjoint ((Finset.Icc 1 B).filter Nat.Prime) ((Finset.Ioc B N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    have hprod_split : sqfreeEulerPartial f N =
        sqfreeEulerPartial f B *
          ∏ p ∈ (Finset.Ioc B N).filter Nat.Prime, sqfreeEulerFactor f p := by
      unfold sqfreeEulerPartial
      rw [hsplit, Finset.prod_union hdisj]
    rw [hprod_split]
    have htail_ge_half :
        (1 / 2 : ℝ) ≤ ∏ p ∈ (Finset.Ioc B N).filter Nat.Prime, sqfreeEulerFactor f p := by
      set P_tail := (Finset.Ioc B N).filter Nat.Prime
      have hrho_good : ∀ p ∈ P_tail, rho f (p ^ 2) ≤ f.natDegree := by
        intro p hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_gt_Rlc : R * f.leadingCoeff.natAbs < p := by omega
        have hnotR : ¬ p ∣ R := fun hd => by
          have h1 : p ≤ R := Nat.le_of_dvd (by omega) hd
          have h2 : R ≤ R * f.leadingCoeff.natAbs := Nat.le_mul_of_pos_right R hlc_pos
          omega
        have hnotlc : ¬ p ∣ f.leadingCoeff.natAbs := fun hd => by
          have h1 : p ≤ f.leadingCoeff.natAbs := Nat.le_of_dvd hlc_pos hd
          have h2 : f.leadingCoeff.natAbs ≤ R * f.leadingCoeff.natAbs :=
            Nat.le_mul_of_pos_left _ hRpos
          omega
        exact rho_prime_pow_le_good hbez hp_prime hnotR hnotlc (by norm_num)
      have hu0 : ∀ p ∈ P_tail, 0 ≤ (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2) := fun p _ => by positivity
      have hu1 : ∀ p ∈ P_tail, (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
        intro p hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hle_deg : (rho f (p ^ 2) : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hrho_good p hp
        have hdeg_le_p2 : (f.natDegree : ℝ) ≤ (p : ℝ) ^ 2 := by
          have hp_gt2 : 2 * f.natDegree + 2 < p := by omega
          have hnat : f.natDegree ≤ p * p := by nlinarith
          exact_mod_cast (show f.natDegree ≤ p ^ 2 by simpa [sq] using hnat)
        exact (div_le_one (pow_pos (Nat.cast_pos.mpr hp_prime.pos) 2)).mpr (le_trans hle_deg hdeg_le_p2)
      have hweier := one_sub_sum_le_prod_one_sub hu0 hu1
      have hsum_le_half : ∑ p ∈ P_tail, (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
        calc
          ∑ p ∈ P_tail, (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2)
              ≤ ∑ p ∈ P_tail, (f.natDegree : ℝ) / ((p : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun p hp => ?_
                exact div_le_div_of_nonneg_right (by exact_mod_cast hrho_good p hp) (by positivity)
          _ ≤ ∑ m ∈ Finset.Ioc B N, (f.natDegree : ℝ) / ((m : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (f.natDegree : ℝ) * ∑ m ∈ Finset.Ioc B N, (1 : ℝ) / ((m : ℝ) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => by ring
          _ ≤ (f.natDegree : ℝ) * (1 / (B : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hB1) (Nat.cast_nonneg _)
          _ ≤ 1 / 2 := by
                have h2d_le_B : 2 * (f.natDegree : ℝ) ≤ (B : ℝ) := by
                  exact_mod_cast (show 2 * f.natDegree ≤ B by omega)
                rw [mul_one_div, div_le_div_iff₀ hB_pos (by norm_num : (0 : ℝ) < 2)]
                linarith
      have heq_prod : ∏ p ∈ P_tail, sqfreeEulerFactor f p =
          ∏ p ∈ P_tail, (1 - (rho f (p ^ 2) : ℝ) / ((p : ℝ) ^ 2)) := rfl
      rw [heq_prod]
      linarith
    have hmul := mul_le_mul_of_nonneg_left htail_ge_half hpartial_B_pos.le
    linarith
  have htend := (sqfreeEulerPartial_approx_sqfreeDensity hsqf).2
  have hge : sqfreeEulerPartial f B / 2 ≤ sqfreeDensity f :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨B, hlower⟩)
  linarith

/-! ## Step 4: Positive Lower Density & Infinitude of Squarefree Values -/

/-- **Headline Corollary (Path 1 — Strictly Positive Density & Infinitude of Squarefree Values)**:
Conditional **ONLY** on `ATGTheoremB_Affine`, for **every** `ℚ`-squarefree `f ∈ ℤ[X]` of degree
`d ≥ 2` with no fixed square prime divisor (`∀ p, p.Prime → ∃ n : ℤ, ¬ (p² : ℤ) ∣ f.eval n`):
1. `0 < sqfreeDensity f`;
2. `∃ X₁ : ℕ, ∀ X ≥ X₁, (sqfreeDensity f / 2) * X ≤ sqfreeCount f X` (strictly positive density);
3. `{n : ℕ | Squarefree (f.eval (n : ℤ)).natAbs}.Infinite`. -/
theorem sqfree_values_positive_density_and_infinite (hB : ATGTheoremB_Affine)
    {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree)
    (hnofix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p ^ 2 : ℕ) : ℤ) ∣ f.eval n) :
    0 < sqfreeDensity f ∧
    (∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → (sqfreeDensity f / 2) * (X : ℝ) ≤ (sqfreeCount f X : ℝ)) ∧
    {n : ℕ | Squarefree (f.eval (n : ℤ)).natAbs}.Infinite := by
  have hc_pos : 0 < sqfreeDensity f := sqfreeDensity_pos_of_no_fixed_sq_divisor hsqf hnofix
  obtain ⟨X₀, K, hK_pos, hasymp⟩ := sqfree_values_power_saving_asymptotic hB hsqf hd
  set γ := range3Exponent hB f.natDegree
  have hγ_pos : 0 < γ := range3Exponent_pos hB hd
  have hγ_half_pos : 0 < γ / 2 := by positivity
  -- Pick X₁ so that K * X^(1 - γ/2) ≤ (c_f / 2) * X, i.e., (2 K / c_f)^(2 / γ) ≤ X
  set X_cut : ℕ := ⌈(2 * K / sqfreeDensity f) ^ (2 / γ)⌉₊ + 1
  set X₁ : ℕ := max (max 1 X₀) X_cut
  have hpos_dens : ∀ X : ℕ, X₁ ≤ X → (sqfreeDensity f / 2) * (X : ℝ) ≤ (sqfreeCount f X : ℝ) := by
    intro X hX
    have hX1 : 1 ≤ X := le_trans (le_trans (le_max_left 1 X₀) (le_max_left _ _)) hX
    have hXX₀ : X₀ ≤ X := le_trans (le_trans (le_max_right 1 X₀) (le_max_left _ _)) hX
    have hXcut : X_cut ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA := hasymp X hXX₀
    have hlow : sqfreeDensity f * (X : ℝ) - K * (X : ℝ) ^ (1 - γ / 2) ≤ (sqfreeCount f X : ℝ) := by
      have := (abs_le.mp hA).1
      linarith
    have hbase_pos : 0 < 2 * K / sqfreeDensity f := by positivity
    have hX_ge_pow : (2 * K / sqfreeDensity f) ^ (2 / γ) ≤ (X : ℝ) := by
      have h1 : (2 * K / sqfreeDensity f) ^ (2 / γ) ≤ (⌈(2 * K / sqfreeDensity f) ^ (2 / γ)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈(2 * K / sqfreeDensity f) ^ (2 / γ)⌉₊ : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast (show ⌈(2 * K / sqfreeDensity f) ^ (2 / γ)⌉₊ ≤ X by omega)
      linarith
    have hX_rpow_ge : 2 * K / sqfreeDensity f ≤ (X : ℝ) ^ (γ / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_ge_pow hγ_half_pos.le
      rw [← Real.rpow_mul hbase_pos.le] at h1
      have hexp : (2 / γ) * (γ / 2) = 1 := by field_simp
      rw [hexp, Real.rpow_one] at h1
      exact h1
    have hK_le : K * (X : ℝ) ^ (1 - γ / 2) ≤ (sqfreeDensity f / 2) * (X : ℝ) := by
      have hsplit : (X : ℝ) = (X : ℝ) ^ (1 - γ / 2) * (X : ℝ) ^ (γ / 2) := by
        rw [← Real.rpow_add hX_pos]; ring_nf; exact (Real.rpow_one _).symm
      have h1 : K ≤ (sqfreeDensity f / 2) * (X : ℝ) ^ (γ / 2) := by
        have h2 := mul_le_mul_of_nonneg_left hX_rpow_ge (by positivity : 0 ≤ sqfreeDensity f / 2)
        have h3 : sqfreeDensity f / 2 * (2 * K / sqfreeDensity f) = K := by field_simp
        linarith
      calc
        K * (X : ℝ) ^ (1 - γ / 2)
            ≤ ((sqfreeDensity f / 2) * (X : ℝ) ^ (γ / 2)) * (X : ℝ) ^ (1 - γ / 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
        _ = (sqfreeDensity f / 2) * ((X : ℝ) ^ (1 - γ / 2) * (X : ℝ) ^ (γ / 2)) := by ring
        _ = (sqfreeDensity f / 2) * (X : ℝ) := by rw [← hsplit]
    linarith
  refine ⟨hc_pos, ⟨X₁, hpos_dens⟩, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro M
  set X : ℕ := max X₁ (⌈(2 * ((M : ℝ) + 2)) / sqfreeDensity f⌉₊ + 1)
  have hX_ge : X₁ ≤ X := le_max_left _ _
  have hcnt := hpos_dens X hX_ge
  have hcnt_gt : (M : ℝ) < (sqfreeCount f X : ℝ) := by
    have h1 : 2 * ((M : ℝ) + 2) / sqfreeDensity f < (X : ℝ) := by
      have hc1 : 2 * ((M : ℝ) + 2) / sqfreeDensity f ≤
          (⌈2 * ((M : ℝ) + 2) / sqfreeDensity f⌉₊ : ℝ) := Nat.le_ceil _
      have hc2_nat : ⌈(2 * ((M : ℝ) + 2)) / sqfreeDensity f⌉₊ + 1 ≤ X := le_max_right X₁ _
      have hc2 : (⌈(2 * ((M : ℝ) + 2)) / sqfreeDensity f⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast hc2_nat
      linarith
    have h2 : (M : ℝ) + 2 < (sqfreeDensity f / 2) * (X : ℝ) := by
      have h3 := (div_lt_iff₀ hc_pos).mp h1
      linarith
    linarith
  have hcnt_nat : M < sqfreeCount f X := by exact_mod_cast hcnt_gt
  have hex : ∃ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Squarefree (f.eval (n : ℤ)).natAbs), M < n := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => Squarefree (f.eval (n : ℤ)).natAbs) ⊆
        Finset.Icc 1 M := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, hall n hn⟩
    have hcard_eq : sqfreeCount f X =
        ((Finset.Icc 1 X).filter (fun n : ℕ => Squarefree (f.eval (n : ℤ)).natAbs)).card := by
      unfold sqfreeCount
      congr 1
      ext n
      simp
    have hle : sqfreeCount f X ≤ M := by
      rw [hcard_eq]
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    omega
  obtain ⟨n, hn, hgt⟩ := hex
  exact ⟨n, (Finset.mem_filter.mp hn).2, hgt⟩

end ATGBreakthroughs.Path1
