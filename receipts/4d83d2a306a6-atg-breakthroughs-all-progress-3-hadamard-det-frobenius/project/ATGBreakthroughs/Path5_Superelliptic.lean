import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 5: Effective and Uniform-in-Exponent Finiteness of Rational Points on All
Higher-Genus Superelliptic Families `y^m = f(x)`

Complete Lean 4 formalization of Path 5:
1. Exact uniform Riemann–Hurwitz gap: `Δ(d, m) = d - 1 - (d + gcd(d, m)) / m ≥ 1 / 3`
   for all `d ≥ 2` and `≥ 1` for all `d ≥ 3` whenever `g(C_{d,m}) ≥ 2`.
2. Prime-power valuation dichotomy outside primes dividing `f.leadingCoeff`.
3. Uniform height bound `log max(|a|, b) ≤ 6 · (C(d, 1/6) · (1 + h(f)) + 3 h(f) + log(d + 1))`
   conditional on `ATGTheoremB_Proj`, plus explicit exponent bound `m ≤ M(f)` for `y ∉ {0, ±1}`.
4. Specializations to **Rational Lebesgue–Nagell** (`y^m = x² + c`, `m ≥ 5`) and
   **Rational Erdős–Selfridge** (`y^m = ∏_{j=0}^{k-1} (x + j)`).
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path5

/-- The genus condition `g(y^m = f(x)) ≥ 2` for a squarefree degree-`d` polynomial `f`:
by Riemann–Hurwitz, `2g - 2 = (d - 1) m - d - gcd(d, m) > 0`. -/
def SuperellipticGenus2 (d m : ℕ) : Prop :=
  2 ≤ d ∧ 2 ≤ m ∧ d + Nat.gcd d m < (d - 1) * m

/-! ## Step 1: Exact Uniform Riemann–Hurwitz Surplus -/

/-- For every `d ≥ 3` and `m ≥ 2` with `g(C_{d,m}) ≥ 2`, the surplus satisfies `Δ(d, m) ≥ 1`. -/
theorem superelliptic_gap_ge_one {d m : ℕ} (hd : 3 ≤ d) (hg : SuperellipticGenus2 d m) :
    (1 : ℝ) ≤ (d : ℝ) - 1 - ((d : ℝ) + (Nat.gcd d m : ℝ)) / (m : ℝ) := by
  rcases hg with ⟨_, hm, hgt⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices hnat : d + Nat.gcd d m ≤ (d - 2) * m by
    have hreal : ((d : ℝ) + (Nat.gcd d m : ℝ)) ≤ ((d : ℝ) - 2) * (m : ℝ) := by
      have hcast : ((d + Nat.gcd d m : ℕ) : ℝ) ≤ (((d - 2) * m : ℕ) : ℝ) := by exact_mod_cast hnat
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
      push_cast at hcast
      rw [hd2] at hcast
      exact hcast
    have hdiv : ((d : ℝ) + (Nat.gcd d m : ℝ)) / (m : ℝ) ≤ (d : ℝ) - 2 :=
      (div_le_iff₀ hm_pos).mpr hreal
    linarith
  have hgcd_le_d : Nat.gcd d m ≤ d := Nat.gcd_le_left m (by omega)
  have hgcd_le_m : Nat.gcd d m ≤ m := Nat.gcd_le_right d (by omega)
  by_cases hd3 : d = 3
  · subst hd3
    have hgcd3 : Nat.gcd 3 m = 1 ∨ Nat.gcd 3 m = 3 := by
      have hdvd : Nat.gcd 3 m ∣ 3 := Nat.gcd_dvd_left 3 m
      have hle : Nat.gcd 3 m ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < Nat.gcd 3 m := Nat.gcd_pos_of_pos_left m (by norm_num)
      interval_cases h : Nat.gcd 3 m <;> simp_all
    rcases hgcd3 with h1 | h3
    · have hm3 : m ≠ 3 := by rintro rfl; norm_num at h1
      rw [h1] at hgt ⊢; omega
    · rw [h3] at hgt ⊢
      have h3m : 3 ∣ m := h3 ▸ Nat.gcd_dvd_right 3 m
      rcases h3m with ⟨t, rfl⟩
      omega
  · by_cases hd4 : d = 4
    · subst hd4
      by_cases hm3 : m = 3
      · subst hm3; decide
      · by_cases hm2 : m = 2
        · subst hm2; simp at hgt
        · omega
    · by_cases hd5 : d = 5
      · subst hd5
        by_cases hm2 : m = 2
        · subst hm2; decide
        · by_cases hm3 : m = 3
          · subst hm3; decide
          · by_cases hm4 : m = 4
            · subst hm4; decide
            · omega
      · by_cases hm2 : m = 2
        · subst hm2
          have : Nat.gcd d 2 ≤ 2 := hgcd_le_m
          omega
        · have hm3 : 3 ≤ m := by omega
          have h3d : 2 * d ≤ (d - 2) * 3 := by omega
          have hmul : (d - 2) * 3 ≤ (d - 2) * m := Nat.mul_le_mul_left (d - 2) hm3
          omega

/-- **Lemma 5.1 (Uniform Riemann–Hurwitz Gap)**:
For every `d ≥ 2` and `m ≥ 2` with `g(C_{d,m}) ≥ 2`, `Δ(d, m) ≥ 1 / 3`. -/
theorem superelliptic_gap_ge_third {d m : ℕ} (hg : SuperellipticGenus2 d m) :
    (1 / 3 : ℝ) ≤ (d : ℝ) - 1 - ((d : ℝ) + (Nat.gcd d m : ℝ)) / (m : ℝ) := by
  by_cases hd3 : 3 ≤ d
  · linarith [superelliptic_gap_ge_one hd3 hg]
  · rcases hg with ⟨hd2, hm2, hgt⟩
    have hd_eq : d = 2 := by omega
    subst hd_eq
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat : 3 * (2 + Nat.gcd 2 m) ≤ 2 * m := by
      have hgcd2 : Nat.gcd 2 m = 1 ∨ Nat.gcd 2 m = 2 := by
        have hdvd : Nat.gcd 2 m ∣ 2 := Nat.gcd_dvd_left 2 m
        have hle : Nat.gcd 2 m ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hpos : 0 < Nat.gcd 2 m := Nat.gcd_pos_of_pos_left m (by norm_num)
        interval_cases h : Nat.gcd 2 m <;> simp_all
      rcases hgcd2 with h1 | h2
      · rw [h1] at hgt ⊢
        have hodd : ¬ 2 ∣ m := by
          intro h2m
          have : 2 ∣ Nat.gcd 2 m := Nat.dvd_gcd dvd_rfl h2m
          rw [h1] at this; omega
        omega
      · rw [h2] at hgt ⊢
        have heven : 2 ∣ m := h2 ▸ Nat.gcd_dvd_right 2 m
        rcases heven with ⟨t, rfl⟩
        omega
    have hreal : 3 * ((2 : ℝ) + (Nat.gcd 2 m : ℝ)) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
    have hdiv : ((2 : ℝ) + (Nat.gcd 2 m : ℝ)) / (m : ℝ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hm_pos]; linarith
    push_cast
    linarith

/-! ## Step 2: Coprime Homogenization & Prime-Power Valuation Dichotomy -/

lemma prime_dvd_leadingCoeff_of_dvd_denom_and_evalHomog {f : Polynomial ℤ} {a : ℤ} {b p : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime a.natAbs b)
    (hpb : p ∣ b) (hpF : p ∣ (evalHomog f a (b : ℤ)).natAbs) :
    p ∣ f.leadingCoeff.natAbs := by
  set d := f.natDegree
  have hp_int : (p : ℤ) ∣ evalHomog f a (b : ℤ) := Int.natCast_dvd.mpr hpF
  have hpb_int : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
  have hsplit : evalHomog f a (b : ℤ) =
      (∑ i ∈ Finset.range d, f.coeff i * a ^ i * (b : ℤ) ^ (d - i)) +
        f.leadingCoeff * a ^ d := by
    unfold evalHomog
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rfl
  have hlow_dvd : (p : ℤ) ∣ ∑ i ∈ Finset.range d, f.coeff i * a ^ i * (b : ℤ) ^ (d - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hpos : 0 < d - i := by omega
    have hpow : (p : ℤ) ∣ (b : ℤ) ^ (d - i) := dvd_pow hpb_int hpos.ne'
    exact dvd_mul_of_dvd_right hpow _
  have hlead_dvd : (p : ℤ) ∣ f.leadingCoeff * a ^ d := by
    rw [hsplit] at hp_int
    exact (dvd_add_right hlow_dvd).mp hp_int
  have hlead_nat : p ∣ f.leadingCoeff.natAbs * a.natAbs ^ d := by
    have := Int.natCast_dvd.mp hlead_dvd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop_pa : Nat.Coprime p a.natAbs := by
    rw [hp.coprime_iff_not_dvd]
    intro hpa
    have : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hpa hpb
    rw [hcop] at this
    exact hp.not_dvd_one this
  exact (hcop_pa.pow_right d).dvd_of_dvd_mul_right hlead_nat

lemma evalHomog_natAbs_le (f : Polynomial ℤ) (a : ℤ) (b : ℕ) :
    ((evalHomog f a (b : ℤ)).natAbs : ℝ) ≤
      ((f.natDegree + 1) * (1 + polyMaxCoeff f) : ℝ) *
        (max (a.natAbs : ℝ) (b : ℝ)) ^ f.natDegree := by
  set d := f.natDegree
  set M := max a.natAbs b
  have hnat : (evalHomog f a (b : ℤ)).natAbs ≤ (d + 1) * (1 + polyMaxCoeff f) * M ^ d := by
    unfold evalHomog
    calc
      (∑ i ∈ Finset.range (d + 1), f.coeff i * a ^ i * (b : ℤ) ^ (d - i)).natAbs
          ≤ ∑ i ∈ Finset.range (d + 1), (f.coeff i * a ^ i * (b : ℤ) ^ (d - i)).natAbs :=
            finset_natAbs_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (d + 1), ((1 + polyMaxCoeff f) * M ^ d) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
            have hc : (f.coeff i).natAbs ≤ 1 + polyMaxCoeff f := by
              by_cases hmem : i ∈ f.support
              · exact Nat.le_trans (Finset.le_sup (f := fun j => (f.coeff j).natAbs) hmem)
                  (Nat.le_add_left _ 1)
              · rw [Polynomial.notMem_support_iff.mp hmem]; simp
            have hpow : a.natAbs ^ i * b ^ (d - i) ≤ M ^ d := by
              calc a.natAbs ^ i * b ^ (d - i)
                  ≤ M ^ i * M ^ (d - i) :=
                    Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
                      (Nat.pow_le_pow_left (le_max_right _ _) _)
                _ = M ^ (i + (d - i)) := (pow_add M i (d - i)).symm
                _ = M ^ d := by rw [Nat.add_sub_of_le hi_le]
            rw [mul_assoc]
            exact Nat.mul_le_mul hc hpow
      _ = (d + 1) * ((1 + polyMaxCoeff f) * M ^ d) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (d + 1) * (1 + polyMaxCoeff f) * M ^ d := by ring
  have hcast : ((evalHomog f a (b : ℤ)).natAbs : ℝ) ≤
      (((d + 1) * (1 + polyMaxCoeff f) * M ^ d : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [M] at hcast
  exact hcast

/-- **Lemma 5.2 (Prime-Power Valuation Dichotomy)**:
For `y^m = f(x)` in reduced form `u^m · b^d = v^m · F(a, b)` with `d ≥ 1`, `m ≥ 2`:
- Every prime `p ∤ leadingCoeff f` dividing `F(a, b)` satisfies `p^m ∣ F(a, b)`.
- Every prime `p ∤ leadingCoeff f` dividing `b` satisfies `p^{m / gcd(d, m)} ∣ b`. -/
theorem superelliptic_prime_powers {f : Polynomial ℤ} {a u : ℤ} {b v m : ℕ}
    (hd : 1 ≤ f.natDegree) (hb : 1 ≤ b) (hv : 1 ≤ v) (hm : 2 ≤ m)
    (hcop_ab : Nat.Coprime a.natAbs b) (hcop_uv : Nat.Coprime u.natAbs v)
    (hF_ne : evalHomog f a (b : ℤ) ≠ 0)
    (heq : u ^ m * (b : ℤ) ^ f.natDegree = (v : ℤ) ^ m * evalHomog f a (b : ℤ)) :
    (∀ p : ℕ, p.Prime → ¬ p ∣ f.leadingCoeff.natAbs →
      p ∣ (evalHomog f a (b : ℤ)).natAbs → p ^ m ∣ (evalHomog f a (b : ℤ)).natAbs) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ f.leadingCoeff.natAbs →
      p ∣ b → p ^ (m / Nat.gcd f.natDegree m) ∣ b) := by
  set d := f.natDegree
  set F := (evalHomog f a (b : ℤ)).natAbs
  have hnat : u.natAbs ^ m * b ^ d = v ^ m * F := by
    have := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, F, d] using this
  have hF_pos : 0 < F := Int.natAbs_pos.mpr hF_ne
  have hb_pos : 0 < b := by omega
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u.natAbs := by
    by_contra hu0
    have hu' : u.natAbs = 0 := Nat.eq_zero_of_not_pos hu0
    rw [hu', zero_pow (by omega : m ≠ 0), zero_mul] at hnat
    have hpos : 0 < v ^ m * F := Nat.mul_pos (pow_pos hv_pos m) hF_pos
    omega
  constructor
  · intro p hp hplc hpF
    have hnotb : ¬ p ∣ b := fun hpb =>
      hplc (prime_dvd_leadingCoeff_of_dvd_denom_and_evalHomog hp hcop_ab hpb hpF)
    have hp_um : p ∣ u.natAbs ^ m * b ^ d := by
      rw [hnat]; exact dvd_mul_of_dvd_right hpF _
    have hcop_pb : Nat.Coprime p (b ^ d) := (hp.coprime_iff_not_dvd.mpr hnotb).pow_right d
    have hp_u : p ∣ u.natAbs := hp.dvd_of_dvd_pow (hcop_pb.dvd_of_dvd_mul_right hp_um)
    have hnotv : ¬ p ∣ v := fun hpv => by
      have : p ∣ Nat.gcd u.natAbs v := Nat.dvd_gcd hp_u hpv
      rw [hcop_uv] at this; exact hp.not_dvd_one this
    have hp_val := congrArg (Nat.factorization · p) hnat
    rw [Nat.factorization_mul (pow_pos hu_pos m).ne' (pow_pos hb_pos d).ne',
      Nat.factorization_mul (pow_pos hv_pos m).ne' hF_pos.ne'] at hp_val
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hp_val
    have hvb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
    have hvv : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotv
    have hvu : 1 ≤ u.natAbs.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hu_pos.ne' hp_u
    rw [hvb, hvv, mul_zero, add_zero, mul_zero, zero_add] at hp_val
    have hle : m ≤ F.factorization p := by rw [← hp_val]; exact Nat.le_mul_of_pos_right m hvu
    exact (hp.pow_dvd_iff_le_factorization hF_pos.ne').mpr hle
  · intro p hp hplc hpb
    have hnotF : ¬ p ∣ F := fun hpF =>
      hplc (prime_dvd_leadingCoeff_of_dvd_denom_and_evalHomog hp hcop_ab hpb hpF)
    have hp_vm : p ∣ v ^ m * F := by
      rw [← hnat]; exact dvd_mul_of_dvd_right (dvd_pow hpb (by omega : d ≠ 0)) _
    have hcop_pF : Nat.Coprime p F := hp.coprime_iff_not_dvd.mpr hnotF
    have hp_v : p ∣ v := hp.dvd_of_dvd_pow (hcop_pF.dvd_of_dvd_mul_right hp_vm)
    have hnotu : ¬ p ∣ u.natAbs := fun hpu => by
      have : p ∣ Nat.gcd u.natAbs v := Nat.dvd_gcd hpu hp_v
      rw [hcop_uv] at this; exact hp.not_dvd_one this
    have hp_val := congrArg (Nat.factorization · p) hnat
    rw [Nat.factorization_mul (pow_pos hu_pos m).ne' (pow_pos hb_pos d).ne',
      Nat.factorization_mul (pow_pos hv_pos m).ne' hF_pos.ne'] at hp_val
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hp_val
    have hvu : u.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotu
    have hvF : F.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotF
    have hvb_pos : 1 ≤ b.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hb_pos.ne' hpb
    rw [hvu, hvF, mul_zero, zero_add, add_zero] at hp_val
    set g := Nat.gcd d m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
    have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
    have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)).symm
    have hcop_dm : Nat.Coprime (m / g) (d / g) :=
      (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hmul_cancel : (d / g) * b.factorization p = (m / g) * v.factorization p := by
      have : g * ((d / g) * b.factorization p) = g * ((m / g) * v.factorization p) := by
        calc g * ((d / g) * b.factorization p)
            = (g * (d / g)) * b.factorization p := (mul_assoc _ _ _).symm
          _ = d * b.factorization p := by rw [← hd_eq]
          _ = m * v.factorization p := hp_val
          _ = (g * (m / g)) * v.factorization p := by rw [← hm_eq]
          _ = g * ((m / g) * v.factorization p) := mul_assoc _ _ _
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    have hdvd_vb : (m / g) ∣ b.factorization p := by
      have hdvd_prod : (m / g) ∣ (d / g) * b.factorization p :=
        ⟨v.factorization p, hmul_cancel⟩
      exact hcop_dm.dvd_of_dvd_mul_left hdvd_prod
    have hle : m / g ≤ b.factorization p := Nat.le_of_dvd hvb_pos hdvd_vb
    exact (hp.pow_dvd_iff_le_factorization hb_pos.ne').mpr hle

/-- If every prime `p ∣ N` not dividing `L` satisfies `p^k ∣ N` (with `N, L, k > 0`),
then `(radical N)^k ≤ (radical L)^k · N`. -/
lemma radical_pow_le_outside {N L k : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hk : ∀ p : ℕ, p.Prime → ¬ p ∣ L → p ∣ N → p ^ k ∣ N) :
    (radical N) ^ k ≤ (radical L) ^ k * N := by
  set A := N.primeFactors.filter (· ∣ L)
  set B := N.primeFactors.filter (fun p => ¬ p ∣ L)
  have hrad_eq : radical N = A.prod id * B.prod id := by
    unfold radical
    exact (Finset.prod_filter_mul_prod_filter_not N.primeFactors (· ∣ L) id).symm
  have hA_le : A.prod id ≤ radical L := by
    have hsub : A ⊆ L.primeFactors := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp'.1, hp'.2, hL.ne'⟩
    exact Nat.le_of_dvd (radical_pos L) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hB_pow : (B.prod id) ^ k ≤ N := by
    have hdiv : (B.prod id) ^ k ∣ N :=
      finset_prod_pow_dvd_of_prime
        (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          exact hk p (Nat.prime_of_mem_primeFactors hp'.1) hp'.2 (Nat.dvd_of_mem_primeFactors hp'.1))
    exact Nat.le_of_dvd hN hdiv
  rw [hrad_eq, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hA_le k) hB_pow

/-! ## Step 3: Uniform-in-Exponent Superelliptic Height & Exponent Bounds -/

/-- **Main Theorem 5.1 (Uniform-in-Exponent Rational Superelliptic Height Bound)**:
Conditional on `ATGTheoremB_Proj`, for EVERY squarefree `f ∈ ℤ[X]` of degree `d ≥ 2`,
EVERY exponent `m ≥ 2` with `g(y^m = f(x)) ≥ 2`, and EVERY reduced rational solution
`x = a/b`, `y = u/v` to `y^m = f(x)` with `y ≠ 0`:
$$\log\max(|a|, b) \le 6 \Bigl(C(d, 1/6) (1 + h(f)) + 3 h(f) + \log(d + 1)\Bigr).$$ -/
theorem superelliptic_uniform_height_bound (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} {d m : ℕ} (hdeg : f.natDegree = d)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    (hg : SuperellipticGenus2 d m)
    {a u : ℤ} {b v : ℕ} (hb : 1 ≤ b) (hv : 1 ≤ v)
    (hcop_ab : Nat.Coprime a.natAbs b) (hcop_uv : Nat.Coprime u.natAbs v)
    (hF_ne : evalHomog f a (b : ℤ) ≠ 0)
    (heq : u ^ m * (b : ℤ) ^ d = (v : ℤ) ^ m * evalHomog f a (b : ℤ)) :
    Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
      6 * (hB.C d (1 / 6) * (1 + polyCoeffHeight f) +
        3 * polyCoeffHeight f + Real.log ((d : ℝ) + 1)) := by
  rcases hg with ⟨hd2, hm2, hgt⟩
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hdeg; omega
  have hlc_pos : 0 < f.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  have heq' : u ^ m * (b : ℤ) ^ f.natDegree = (v : ℤ) ^ m * evalHomog f a (b : ℤ) := by
    simpa [hdeg] using heq
  obtain ⟨hF_pow, hb_pow⟩ := superelliptic_prime_powers (by omega) hb hv hm2 hcop_ab hcop_uv hF_ne heq'
  set F := (evalHomog f a (b : ℤ)).natAbs
  set L := f.leadingCoeff.natAbs
  set g := Nat.gcd d m
  set k := m / g
  have hF_pos : 0 < F := Int.natAbs_pos.mpr hF_ne
  have hb_pos : 0 < b := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
  have hk_pos : 0 < k := Nat.div_pos (Nat.gcd_le_right d (by omega)) hg_pos
  have hk_mul : g * k = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)
  have hF_rad_pow : (radical F) ^ m ≤ (radical L) ^ m * F :=
    radical_pow_le_outside hF_pos hlc_pos hF_pow
  have hb_rad_pow : (radical b) ^ k ≤ (radical L) ^ k * b := by
    refine radical_pow_le_outside hb_pos hlc_pos ?_
    simpa [hdeg, g, k] using hb_pow
  have hM_ge1 : (1 : ℝ) ≤ max (a.natAbs : ℝ) (b : ℝ) :=
    le_trans (by exact_mod_cast hb) (le_max_right _ _)
  have hM_pos : (0 : ℝ) < max (a.natAbs : ℝ) (b : ℝ) := by linarith
  have hL_le_max : (L : ℝ) ≤ 1 + (polyMaxCoeff f : ℝ) := by
    have hnat : L ≤ polyMaxCoeff f := by
      have hmem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_nonzero hf_ne
      exact Finset.le_sup (f := fun j => (f.coeff j).natAbs) hmem
    have : (L : ℝ) ≤ (polyMaxCoeff f : ℝ) := by exact_mod_cast hnat
    linarith
  have hlogL : Real.log (radical L : ℝ) ≤ polyCoeffHeight f := by
    unfold polyCoeffHeight
    have h1 : (radical L : ℝ) ≤ (L : ℝ) := by exact_mod_cast radical_le_self hlc_pos
    exact Real.log_le_log (Nat.cast_pos.mpr (radical_pos L)) (le_trans h1 hL_le_max)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hlogF_rad : Real.log (radical F : ℝ) ≤
      polyCoeffHeight f + ((d : ℝ) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
        (Real.log ((d : ℝ) + 1) + polyCoeffHeight f) / (m : ℝ) := by
    have h1 : (m : ℝ) * Real.log (radical F : ℝ) ≤
        (m : ℝ) * Real.log (radical L : ℝ) + Real.log (F : ℝ) := by
      have hcast : ((radical F : ℝ) ^ m) ≤ ((radical L : ℝ) ^ m) * (F : ℝ) := by
        exact_mod_cast hF_rad_pow
      have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (radical_pos F)) m) hcast
      rw [Real.log_pow, Real.log_mul (pow_pos (Nat.cast_pos.mpr (radical_pos L)) m).ne'
        (Nat.cast_pos.mpr hF_pos).ne', Real.log_pow] at hlog
      exact hlog
    have hF_eval : (F : ℝ) ≤ (((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ))) *
        (max (a.natAbs : ℝ) (b : ℝ)) ^ d := by
      have := evalHomog_natAbs_le f a b
      rw [hdeg] at this
      simpa [F] using this
    have hlogF : Real.log (F : ℝ) ≤
        Real.log ((d : ℝ) + 1) + polyCoeffHeight f +
          (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hF_pos) hF_eval
      rw [Real.log_mul (by positivity) (pow_pos hM_pos d).ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      unfold polyCoeffHeight
      linarith
    have h2 : (m : ℝ) * Real.log (radical F : ℝ) ≤
        (m : ℝ) * polyCoeffHeight f +
          (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
          (Real.log ((d : ℝ) + 1) + polyCoeffHeight f) := by
      have hmL : (m : ℝ) * Real.log (radical L : ℝ) ≤ (m : ℝ) * polyCoeffHeight f :=
        mul_le_mul_of_nonneg_left hlogL hm_pos.le
      linarith
    have hdiv := (le_div_iff₀ hm_pos).mpr (by linarith :
      Real.log (radical F : ℝ) * (m : ℝ) ≤
        (m : ℝ) * polyCoeffHeight f +
          (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
          (Real.log ((d : ℝ) + 1) + polyCoeffHeight f))
    calc Real.log (radical F : ℝ)
        ≤ ((m : ℝ) * polyCoeffHeight f +
            (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
            (Real.log ((d : ℝ) + 1) + polyCoeffHeight f)) / (m : ℝ) := hdiv
      _ = polyCoeffHeight f + ((d : ℝ) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
            (Real.log ((d : ℝ) + 1) + polyCoeffHeight f) / (m : ℝ) := by
          field_simp
  have hlogb_rad : Real.log (radical b : ℝ) ≤
      polyCoeffHeight f + ((g : ℝ) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by
    have h1 : (k : ℝ) * Real.log (radical b : ℝ) ≤
        (k : ℝ) * Real.log (radical L : ℝ) + Real.log (b : ℝ) := by
      have hcast : ((radical b : ℝ) ^ k) ≤ ((radical L : ℝ) ^ k) * (b : ℝ) := by
        exact_mod_cast hb_rad_pow
      have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (radical_pos b)) k) hcast
      rw [Real.log_pow, Real.log_mul (pow_pos (Nat.cast_pos.mpr (radical_pos L)) k).ne'
        (Nat.cast_pos.mpr hb_pos).ne', Real.log_pow] at hlog
      exact hlog
    have hlogb : Real.log (b : ℝ) ≤ Real.log (max (a.natAbs : ℝ) (b : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hb_pos) (le_max_right _ _)
    have hgk_real : (g : ℝ) * (k : ℝ) = (m : ℝ) := by exact_mod_cast hk_mul
    have h2 : Real.log (radical b : ℝ) * (k : ℝ) ≤
        (k : ℝ) * polyCoeffHeight f + Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by
      have hkL : (k : ℝ) * Real.log (radical L : ℝ) ≤ (k : ℝ) * polyCoeffHeight f :=
        mul_le_mul_of_nonneg_left hlogL hk_pos_real.le
      linarith
    have hdiv := (le_div_iff₀ hk_pos_real).mpr h2
    calc Real.log (radical b : ℝ)
        ≤ ((k : ℝ) * polyCoeffHeight f + Real.log (max (a.natAbs : ℝ) (b : ℝ))) / (k : ℝ) := hdiv
      _ = polyCoeffHeight f + ((g : ℝ) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by
          rw [← hgk_real]; field_simp
  have hlog_prod : Real.log (radical (b * F) : ℝ) ≤
      Real.log (radical b : ℝ) + Real.log (radical F : ℝ) := by
    have hmul : (radical (b * F) : ℝ) ≤ (radical b : ℝ) * (radical F : ℝ) := by
      exact_mod_cast radical_mul_le b F
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (radical_pos _)) hmul
    rwa [Real.log_mul (Nat.cast_pos.mpr (radical_pos b)).ne'
      (Nat.cast_pos.mpr (radical_pos F)).ne'] at hlog
  have hthmB : ((d : ℝ) - 1 - 1 / 6) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
      Real.log (radical (b * F) : ℝ) + hB.C d (1 / 6) * (1 + polyCoeffHeight f) :=
    hB.bound d hd2 (1 / 6) (by norm_num) f hdeg hsqf a b hb hcop_ab hF_ne
  have hgap : (1 / 3 : ℝ) ≤ (d : ℝ) - 1 - ((d : ℝ) + (g : ℝ)) / (m : ℝ) :=
    superelliptic_gap_ge_third ⟨hd2, hm2, hgt⟩
  have hlogM_nonneg : 0 ≤ Real.log (max (a.natAbs : ℝ) (b : ℝ)) := Real.log_nonneg hM_ge1
  have hhf_nonneg : 0 ≤ polyCoeffHeight f := by
    unfold polyCoeffHeight
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (polyMaxCoeff f)])
  have hlogd_nonneg : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd2])
  have hdiv_le1 : (Real.log ((d : ℝ) + 1) + polyCoeffHeight f) / (m : ℝ) ≤
      Real.log ((d : ℝ) + 1) + polyCoeffHeight f := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_le_self (by linarith) hm1
  have hrad_sum : Real.log (radical (b * F) : ℝ) ≤
      (((d : ℝ) + (g : ℝ)) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
        3 * polyCoeffHeight f + Real.log ((d : ℝ) + 1) := by
    have hcomb : ((g : ℝ) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) +
        ((d : ℝ) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) =
        (((d : ℝ) + (g : ℝ)) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by ring
    linarith
  have hnet : (1 / 6 : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
      ((d : ℝ) - 1 - 1 / 6 - ((d : ℝ) + (g : ℝ)) / (m : ℝ)) *
        Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hlogM_nonneg
    linarith
  have hexpand : ((d : ℝ) - 1 - 1 / 6 - ((d : ℝ) + (g : ℝ)) / (m : ℝ)) *
      Real.log (max (a.natAbs : ℝ) (b : ℝ)) =
      ((d : ℝ) - 1 - 1 / 6) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) -
      (((d : ℝ) + (g : ℝ)) / (m : ℝ)) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by ring
  linarith

/-- **Main Theorem 5.2 (Effective / Uniform Exponent Bound for `y ∉ {0, ±1}`)**:
Once `log max(|a|, b) ≤ H`, every solution with `max(|u|, v) ≥ 2` satisfies
`m ≤ (d · H + log(d + 1) + h(f)) / log 2`. -/
theorem superelliptic_exponent_bound {f : Polynomial ℤ} {d m : ℕ} (hdeg : f.natDegree = d)
    {a u : ℤ} {b v : ℕ} (hb : 1 ≤ b) (hcop_uv : Nat.Coprime u.natAbs v)
    (hF_ne : evalHomog f a (b : ℤ) ≠ 0)
    (hy_nontriv : 2 ≤ max u.natAbs v)
    (heq : u ^ m * (b : ℤ) ^ d = (v : ℤ) ^ m * evalHomog f a (b : ℤ))
    {H : ℝ} (hH : Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤ H) :
    (m : ℝ) ≤ ((d : ℝ) * H + Real.log ((d : ℝ) + 1) + polyCoeffHeight f) / Real.log 2 := by
  set F := (evalHomog f a (b : ℤ)).natAbs
  have hF_pos : 0 < F := Int.natAbs_pos.mpr hF_ne
  have hnat : u.natAbs ^ m * b ^ d = v ^ m * F := by
    have := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, F] using this
  have hcop_pow : Nat.Coprime (u.natAbs ^ m) (v ^ m) := hcop_uv.pow m m
  have hu_dvd : u.natAbs ^ m ∣ F := by
    have : u.natAbs ^ m ∣ v ^ m * F := ⟨b ^ d, hnat.symm⟩
    exact hcop_pow.dvd_of_dvd_mul_left this
  have hv_dvd : v ^ m ∣ b ^ d := by
    have : v ^ m ∣ u.natAbs ^ m * b ^ d := ⟨F, hnat⟩
    exact hcop_pow.symm.dvd_of_dvd_mul_left this
  have hu_le : u.natAbs ^ m ≤ F := Nat.le_of_dvd hF_pos hu_dvd
  have hv_le : v ^ m ≤ b ^ d := Nat.le_of_dvd (pow_pos (by omega : 0 < b) d) hv_dvd
  have hmax_pow : (max u.natAbs v) ^ m ≤ max F (b ^ d) := by
    rcases le_total u.natAbs v with hle | hle
    · rw [max_eq_right hle]; exact le_trans hv_le (le_max_right _ _)
    · rw [max_eq_left hle]; exact le_trans hu_le (le_max_left _ _)
  have hM_ge1 : (1 : ℝ) ≤ max (a.natAbs : ℝ) (b : ℝ) :=
    le_trans (by exact_mod_cast hb) (le_max_right _ _)
  have hM_pos : (0 : ℝ) < max (a.natAbs : ℝ) (b : ℝ) := by linarith
  have hbd_le : ((b : ℝ) ^ d) ≤
      (((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ))) * (max (a.natAbs : ℝ) (b : ℝ)) ^ d := by
    have h1 : (b : ℝ) ^ d ≤ (max (a.natAbs : ℝ) (b : ℝ)) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) (le_max_right _ _) d
    have h2 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hp1 : (1 : ℝ) ≤ 1 + (polyMaxCoeff f : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (polyMaxCoeff f)]
      nlinarith
    nlinarith [pow_nonneg hM_pos.le d]
  have hF_le : (F : ℝ) ≤
      (((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ))) * (max (a.natAbs : ℝ) (b : ℝ)) ^ d := by
    have := evalHomog_natAbs_le f a b
    rw [hdeg] at this
    simpa [F] using this
  have h2m_le : (2 : ℝ) ^ m ≤
      (((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ))) * (max (a.natAbs : ℝ) (b : ℝ)) ^ d := by
    have h1 : (2 : ℝ) ^ m ≤ ((max u.natAbs v : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hy_nontriv) m
    have h2 : ((max u.natAbs v : ℕ) : ℝ) ^ m ≤ max (F : ℝ) ((b : ℝ) ^ d) := by
      have hcast : (((max u.natAbs v) ^ m : ℕ) : ℝ) ≤ ((max F (b ^ d) : ℕ) : ℝ) := by
        exact_mod_cast hmax_pow
      simpa only [Nat.cast_pow, Nat.cast_max] using hcast
    exact le_trans h1 (le_trans h2 (max_le hF_le hbd_le))
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) m) h2m_le
  rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hM_pos d).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  have hdH : (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤ (d : ℝ) * H :=
    mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg d)
  unfold polyCoeffHeight
  linarith

/-! ## Step 4: Specializations (Rational Lebesgue–Nagell & Rational Erdős–Selfridge) -/

/-- Any polynomial coprime to its formal derivative is squarefree. -/
lemma squarefree_of_coprime_deriv {R : Type*} [CommRing R] {p : Polynomial R}
    (hcop : IsCoprime p (derivative p)) : Squarefree p := by
  intro q hq
  rcases hq with ⟨r, hr⟩
  have hqp : q ∣ p := ⟨q * r, by rw [hr]; ring⟩
  have hqdp : q ∣ derivative p := by
    rw [hr]
    have hder : derivative (q * q * r) =
        q * (derivative q * r + derivative q * r + q * derivative r) := by
      simp only [derivative_mul]
      ring
    exact ⟨derivative q * r + derivative q * r + q * derivative r, hder⟩
  rcases hcop with ⟨s, t, hst⟩
  have hq1 : q ∣ 1 := by
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right hqp s) (dvd_mul_of_dvd_right hqdp t)
  exact isUnit_of_dvd_one hq1

/-- **Corollary 5.3 (Uniform Rational Lebesgue–Nagell)**:
For any nonzero `c ∈ ℤ`, every rational solution `y^m = x² + c` with `m ≥ 5`
has height bounded linearly in `log(1 + |c|)`. -/
theorem rational_lebesgue_nagell_uniform_bound (hB : ATGTheoremB_Proj)
    {c : ℤ} (hc : c ≠ 0) {m : ℕ} (hm : 5 ≤ m)
    {a u : ℤ} {b v : ℕ} (hb : 1 ≤ b) (hv : 1 ≤ v)
    (hcop_ab : Nat.Coprime a.natAbs b) (hcop_uv : Nat.Coprime u.natAbs v)
    (hF_ne : evalHomog (X ^ 2 + C c) a (b : ℤ) ≠ 0)
    (heq : u ^ m * (b : ℤ) ^ 2 = (v : ℤ) ^ m * evalHomog (X ^ 2 + C c) a (b : ℤ)) :
    Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
      6 * (hB.C 2 (1 / 6) * (1 + polyCoeffHeight (X ^ 2 + C c)) +
        3 * polyCoeffHeight (X ^ 2 + C c) + Real.log 3) := by
  have hdeg : (X ^ 2 + C c : Polynomial ℤ).natDegree = 2 := by
    compute_degree!
  have hsqf : Squarefree ((X ^ 2 + C c : Polynomial ℤ).map (Int.castRingHom ℚ)) := by
    have hmap : (X ^ 2 + C c : Polynomial ℤ).map (Int.castRingHom ℚ) = X ^ 2 + C (c : ℚ) := by
      simp
    rw [hmap]
    refine squarefree_of_coprime_deriv ?_
    have hderiv : derivative (X ^ 2 + C (c : ℚ)) = C (2 : ℚ) * X := by
      simp [map_ofNat]
      ring
    rw [hderiv]
    refine ⟨C ((c : ℚ)⁻¹), -(C ((2 * (c : ℚ))⁻¹) * X), ?_⟩
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    calc
      C ((c : ℚ)⁻¹) * (X ^ 2 + C (c : ℚ)) + -(C ((2 * (c : ℚ))⁻¹) * X) * (C (2 : ℚ) * X)
          = C ((c : ℚ)⁻¹) * X ^ 2 + C ((c : ℚ)⁻¹ * (c : ℚ)) -
              C ((2 * (c : ℚ))⁻¹ * 2) * X ^ 2 := by
            simp only [C_mul]
            ring
      _ = C ((c : ℚ)⁻¹) * X ^ 2 + C 1 - C ((c : ℚ)⁻¹) * X ^ 2 := by
            have h1 : (c : ℚ)⁻¹ * (c : ℚ) = 1 := inv_mul_cancel₀ hcQ
            have h2 : (2 * (c : ℚ))⁻¹ * 2 = (c : ℚ)⁻¹ := by field_simp
            rw [h1, h2]
      _ = 1 := by simp
  have hg : SuperellipticGenus2 2 m := by
    refine ⟨le_rfl, by omega, ?_⟩
    have hgcd2 : Nat.gcd 2 m ≤ 2 := Nat.gcd_le_left m (by norm_num)
    omega
  have hres := superelliptic_uniform_height_bound hB hdeg hsqf hg hb hv hcop_ab hcop_uv hF_ne heq
  have h21 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [h21] at hres
  exact hres

/-- The Erdős–Selfridge polynomial `f_k(X) = ∏_{j=0}^{k-1} (X + j)`. -/
noncomputable def erdosSelfridgePoly (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range k, (X + C (j : ℤ))

lemma erdosSelfridgePoly_monic_and_natDegree (k : ℕ) :
    (erdosSelfridgePoly k).Monic ∧ (erdosSelfridgePoly k).natDegree = k := by
  induction k with
  | zero =>
    simp [erdosSelfridgePoly]
  | succ k ih =>
    unfold erdosSelfridgePoly at ih ⊢
    rw [Finset.prod_range_succ]
    have hlin : (X + C (k : ℤ) : Polynomial ℤ).Monic := monic_X_add_C (k : ℤ)
    have hdeg_lin : (X + C (k : ℤ) : Polynomial ℤ).natDegree = 1 := natDegree_X_add_C (k : ℤ)
    refine ⟨ih.1.mul hlin, ?_⟩
    rw [ih.1.natDegree_mul hlin, ih.2, hdeg_lin]

lemma squarefree_mul_of_isCoprime_field {K : Type*} [Field K] {p q : Polynomial K}
    (hp : Squarefree p) (hq : Squarefree q) (hcop : IsCoprime p q) :
    Squarefree (p * q) := by
  intro r hr
  by_contra hnu
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : r ≠ 0 := by
    intro h0; subst h0
    rw [zero_mul, zero_dvd_iff] at hr
    exact mul_ne_zero hp0 hq0 hr
  obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
  have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
  have hu2_dvd : u * u ∣ p * q := dvd_trans (mul_dvd_mul hu_dvd hu_dvd) hr
  have hu_dvd_pq : u ∣ p * q := dvd_trans (dvd_mul_right u u) hu2_dvd
  rcases hcop with ⟨s, t, hst⟩
  rcases hu_prime.dvd_or_dvd hu_dvd_pq with hup | huq
  · have hnotq : ¬ u ∣ q := fun hq_dvd => by
      have h1 : u ∣ 1 := by
        rw [← hst]
        exact dvd_add (dvd_mul_of_dvd_right hup s) (dvd_mul_of_dvd_right hq_dvd t)
      exact hu_irr.not_isUnit (isUnit_of_dvd_one h1)
    rcases hup with ⟨p', rfl⟩
    have h1 : u * u ∣ u * (p' * q) := by simpa [mul_assoc] using hu2_dvd
    have h2 : u ∣ p' * q := (mul_dvd_mul_iff_left hu_irr.ne_zero).mp h1
    rcases hu_prime.dvd_or_dvd h2 with hup' | huq'
    · exact hu_irr.not_isUnit (hp u (mul_dvd_mul_left u hup'))
    · exact hnotq huq'
  · have hnotp : ¬ u ∣ p := fun hp_dvd => by
      have h1 : u ∣ 1 := by
        rw [← hst]
        exact dvd_add (dvd_mul_of_dvd_right hp_dvd s) (dvd_mul_of_dvd_right huq t)
      exact hu_irr.not_isUnit (isUnit_of_dvd_one h1)
    rcases huq with ⟨q', rfl⟩
    have h1 : u * u ∣ u * (p * q') := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hu2_dvd
    have h2 : u ∣ p * q' := (mul_dvd_mul_iff_left hu_irr.ne_zero).mp h1
    rcases hu_prime.dvd_or_dvd h2 with hup' | huq'
    · exact hnotp hup'
    · exact hu_irr.not_isUnit (hq u (mul_dvd_mul_left u huq'))

lemma erdosSelfridgePoly_squarefree_Q (k : ℕ) :
    Squarefree ((erdosSelfridgePoly k).map (Int.castRingHom ℚ)) := by
  have hmap : ∀ n : ℕ, (erdosSelfridgePoly n).map (Int.castRingHom ℚ) =
      ∏ j ∈ Finset.range n, (X + C (j : ℚ)) := by
    intro n
    unfold erdosSelfridgePoly
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp
  rw [hmap k]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hsq_k : Squarefree (X + C (k : ℚ)) := by
      refine squarefree_of_coprime_deriv ?_
      refine ⟨0, 1, ?_⟩
      simp
    have hcop : IsCoprime (∏ j ∈ Finset.range k, (X + C (j : ℚ))) (X + C (k : ℚ)) := by
      refine IsCoprime.prod_left fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hne : (k : ℚ) - (j : ℚ) ≠ 0 := by
        have hlt : (j : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hjk
        linarith
      refine ⟨-C (((k : ℚ) - (j : ℚ))⁻¹), C (((k : ℚ) - (j : ℚ))⁻¹), ?_⟩
      calc
        -C (((k : ℚ) - (j : ℚ))⁻¹) * (X + C (j : ℚ)) +
            C (((k : ℚ) - (j : ℚ))⁻¹) * (X + C (k : ℚ))
            = C (((k : ℚ) - (j : ℚ))⁻¹) * (C (k : ℚ) - C (j : ℚ)) := by ring
        _ = C (((k : ℚ) - (j : ℚ))⁻¹ * ((k : ℚ) - (j : ℚ))) := by
            rw [← C_sub, ← C_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hne, C_1]
    exact squarefree_mul_of_isCoprime_field ih hsq_k hcop

/-- **Corollary 5.4 (Uniform Rational Erdős–Selfridge)**:
For every `k ≥ 2` and `m ≥ 2` with `g(y^m = ∏_{j=0}^{k-1} (x + j)) ≥ 2`
(in particular every `k ≥ 3, m ≥ 4`, every `k ≥ 4, m ≥ 3`, and every `k ≥ 5, m ≥ 2`),
every rational solution has projective height bounded uniformly in `m`. -/
theorem rational_erdos_selfridge_uniform_bound (hB : ATGTheoremB_Proj)
    {k m : ℕ} (hg : SuperellipticGenus2 k m)
    {a u : ℤ} {b v : ℕ} (hb : 1 ≤ b) (hv : 1 ≤ v)
    (hcop_ab : Nat.Coprime a.natAbs b) (hcop_uv : Nat.Coprime u.natAbs v)
    (hF_ne : evalHomog (erdosSelfridgePoly k) a (b : ℤ) ≠ 0)
    (heq : u ^ m * (b : ℤ) ^ k = (v : ℤ) ^ m * evalHomog (erdosSelfridgePoly k) a (b : ℤ)) :
    Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
      6 * (hB.C k (1 / 6) * (1 + polyCoeffHeight (erdosSelfridgePoly k)) +
        3 * polyCoeffHeight (erdosSelfridgePoly k) + Real.log ((k : ℝ) + 1)) := by
  exact superelliptic_uniform_height_bound hB
    (erdosSelfridgePoly_monic_and_natDegree k).2
    (erdosSelfridgePoly_squarefree_Q k)
    hg hb hv hcop_ab hcop_uv hF_ne heq

/-! ## Step 5: Northcott Finiteness over `ℚ` (`Set.Finite` Theorems) -/

/-- Northcott property over `ℚ`: only finitely many rationals have `|num| ≤ B` and `den ≤ B`. -/
lemma finite_rat_bounded_num_den (B : ℕ) :
    {x : ℚ | x.num.natAbs ≤ B ∧ x.den ≤ B}.Finite := by
  let emb : ℚ → ℤ × ℕ := fun x => (x.num, x.den)
  have hinj : Function.Injective emb := by
    intro x y hxy
    have h1 : x.num = y.num := congrArg Prod.fst hxy
    have h2 : x.den = y.den := congrArg Prod.snd hxy
    rw [← Rat.num_div_den x, ← Rat.num_div_den y, h1, h2]
  have hsub : emb '' {x : ℚ | x.num.natAbs ≤ B ∧ x.den ≤ B} ⊆
      ↑((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ Finset.Icc 1 B) := by
    rintro _ ⟨x, ⟨hnum, hden⟩, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, emb]
    have hpos : 1 ≤ x.den := x.den_pos
    exact ⟨⟨by omega, by omega⟩, ⟨hpos, hden⟩⟩
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj.injOn

/-- Clearing denominators of `f(x)` for `x ∈ ℚ` yields `evalHomog f x.num x.den`. -/
lemma eval_map_rat_mul_den_pow (f : Polynomial ℤ) (x : ℚ) :
    (f.map (Int.castRingHom ℚ)).eval x * (x.den : ℚ) ^ f.natDegree =
      (evalHomog f x.num (x.den : ℤ) : ℚ) := by
  set d := f.natDegree
  have hdecomp : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i :=
    f.as_sum_range_C_mul_X_pow
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have hlhs : (f.map (Int.castRingHom ℚ)).eval x =
      ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℚ) * x ^ i := by
    conv_lhs => rw [hdecomp]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Int.coe_castRingHom]
  rw [hlhs, Finset.sum_mul]
  unfold evalHomog
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (x.den : ℚ) ^ d = (x.den : ℚ) ^ i * (x.den : ℚ) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  have hxden : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
  calc
    (f.coeff i : ℚ) * x ^ i * (x.den : ℚ) ^ d
        = (f.coeff i : ℚ) * (x * (x.den : ℚ)) ^ i * (x.den : ℚ) ^ (d - i) := by
            rw [hsplit, mul_pow]; ring
    _ = (f.coeff i : ℚ) * (x.num : ℚ) ^ i * (x.den : ℚ) ^ (d - i) := by rw [hxden]

/-- Any rational `y ∉ {0, 1, -1}` has `max(|y.num|, y.den) ≥ 2`. -/
lemma two_le_max_num_den_of_ne {y : ℚ} (h0 : y ≠ 0) (h1 : y ≠ 1) (hm1 : y ≠ -1) :
    2 ≤ max y.num.natAbs y.den := by
  by_contra hlt
  push Not at hlt
  have hnum : y.num.natAbs ≤ 1 := by omega
  have hden : y.den = 1 := by have := y.den_pos; omega
  have hcases : y.num = -1 ∨ y.num = 0 ∨ y.num = 1 := by omega
  rcases hcases with h | h | h
  · apply hm1
    rw [← Rat.num_div_den y, h, hden]; norm_num
  · apply h0
    rw [← Rat.num_div_den y, h, hden]; norm_num
  · apply h1
    rw [← Rat.num_div_den y, h, hden]; norm_num

/-- **Headline Theorem 5.5 (Uniform Rational Superelliptic Finiteness, `Set.Finite`)**:
Conditional ONLY on `ATGTheoremB_Proj`, for any `f ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2`,
the set of ALL rational triples `(x, y, m) ∈ ℚ × ℚ × ℕ` with `g(y^m = f(x)) ≥ 2`,
`y ∉ {0, 1, -1}`, and `y^m = f(x)` is **finite** (`Set.Finite`). -/
theorem superelliptic_solutions_finite (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    {t : ℚ × ℚ × ℕ |
      SuperellipticGenus2 f.natDegree t.2.2 ∧
      t.2.1 ≠ 0 ∧ t.2.1 ≠ 1 ∧ t.2.1 ≠ -1 ∧
      t.2.1 ^ t.2.2 = (f.map (Int.castRingHom ℚ)).eval t.1}.Finite := by
  set d := f.natDegree
  set H : ℝ := 6 * (hB.C d (1 / 6) * (1 + polyCoeffHeight f) +
      3 * polyCoeffHeight f + Real.log ((d : ℝ) + 1))
  set B_x : ℕ := ⌊Real.exp (max 0 H)⌋₊
  set M_exp : ℕ := ⌊max 0 (((d : ℝ) * H + Real.log ((d : ℝ) + 1) + polyCoeffHeight f) /
      Real.log 2)⌋₊
  set B_y : ℕ := (d + 1) * (1 + polyMaxCoeff f) * (max 1 B_x) ^ d
  have hfin_x : {x : ℚ | x.num.natAbs ≤ B_x ∧ x.den ≤ B_x}.Finite :=
    finite_rat_bounded_num_den B_x
  have hfin_y : {y : ℚ | y.num.natAbs ≤ B_y ∧ y.den ≤ B_y}.Finite :=
    finite_rat_bounded_num_den B_y
  have hfin_m : {m : ℕ | m ≤ M_exp}.Finite := Set.finite_le_nat M_exp
  have hfin_prod :
      ({x : ℚ | x.num.natAbs ≤ B_x ∧ x.den ≤ B_x} ×ˢ
        ({y : ℚ | y.num.natAbs ≤ B_y ∧ y.den ≤ B_y} ×ˢ {m : ℕ | m ≤ M_exp})).Finite :=
    hfin_x.prod (hfin_y.prod hfin_m)
  refine hfin_prod.subset ?_
  rintro ⟨x, y, m⟩ ⟨hg, hy0, hy1, hym1, heqQ⟩
  dsimp only at hg hy0 hy1 hym1 heqQ
  have hb : 1 ≤ x.den := x.den_pos
  have hv : 1 ≤ y.den := y.den_pos
  have hcop_ab : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hcop_uv : Nat.Coprime y.num.natAbs y.den := y.reduced
  -- Clear denominators in ℚ to obtain the integer homogeneous equation
  have hden_x_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have heq_int : y.num ^ m * (x.den : ℤ) ^ d =
      (y.den : ℤ) ^ m * evalHomog f x.num (x.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hy_pow : (y.num : ℚ) ^ m = y ^ m * (y.den : ℚ) ^ m := by
      rw [← mul_pow, Rat.mul_den_eq_num]
    calc
      (y.num : ℚ) ^ m * (x.den : ℚ) ^ d
          = y ^ m * (y.den : ℚ) ^ m * (x.den : ℚ) ^ d := by rw [hy_pow]
      _ = (y.den : ℚ) ^ m * ((f.map (Int.castRingHom ℚ)).eval x * (x.den : ℚ) ^ d) := by
          rw [heqQ]; ring
      _ = (y.den : ℚ) ^ m * (evalHomog f x.num (x.den : ℤ) : ℚ) := by
          rw [eval_map_rat_mul_den_pow]
  have hF_ne : evalHomog f x.num (x.den : ℤ) ≠ 0 := by
    intro h0
    have hy_pow0 : y ^ m = 0 := by
      have hmul := eval_map_rat_mul_den_pow f x
      rw [h0, Int.cast_zero, ← heqQ] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero d hden_x_ne)
    exact hy0 (eq_zero_of_pow_eq_zero hy_pow0)
  have hheight : Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ)) ≤ H :=
    superelliptic_uniform_height_bound hB rfl hsqf hg hb hv hcop_ab hcop_uv hF_ne heq_int
  have hmax_x_le : max (x.num.natAbs : ℝ) (x.den : ℝ) ≤ Real.exp (max 0 H) := by
    have hpos : (0 : ℝ) < max (x.num.natAbs : ℝ) (x.den : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr hb) (le_max_right _ _)
    calc
      max (x.num.natAbs : ℝ) (x.den : ℝ)
          = Real.exp (Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (max 0 H) := Real.exp_le_exp.mpr (le_trans hheight (le_max_right 0 H))
  have hx_num_le : x.num.natAbs ≤ B_x :=
    Nat.le_floor (le_trans (le_max_left _ _) hmax_x_le)
  have hx_den_le : x.den ≤ B_x :=
    Nat.le_floor (le_trans (le_max_right _ _) hmax_x_le)
  have hm_bound : (m : ℝ) ≤
      ((d : ℝ) * H + Real.log ((d : ℝ) + 1) + polyCoeffHeight f) / Real.log 2 :=
    superelliptic_exponent_bound rfl hb hcop_uv hF_ne
      (two_le_max_num_den_of_ne hy0 hy1 hym1) heq_int hheight
  have hm_le : m ≤ M_exp := Nat.le_floor (le_trans hm_bound (le_max_right 0 _))
  -- Bound |y.num| and y.den from y.num^m ∣ |F| and y.den^m ∣ x.den^d
  have hnat : y.num.natAbs ^ m * x.den ^ d = y.den ^ m * (evalHomog f x.num (x.den : ℤ)).natAbs := by
    have := congrArg Int.natAbs heq_int
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hcop_pow : Nat.Coprime (y.num.natAbs ^ m) (y.den ^ m) := hcop_uv.pow m m
  have hy_num_pow_le : y.num.natAbs ^ m ≤ (evalHomog f x.num (x.den : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hF_ne)
      (hcop_pow.dvd_of_dvd_mul_left ⟨x.den ^ d, hnat.symm⟩)
  have hy_den_pow_le : y.den ^ m ≤ x.den ^ d :=
    Nat.le_of_dvd (pow_pos (by omega : 0 < x.den) d)
      (hcop_pow.symm.dvd_of_dvd_mul_left ⟨(evalHomog f x.num (x.den : ℤ)).natAbs, hnat⟩)
  have hm1 : 1 ≤ m := by have := hg.2.1; omega
  have hF_nat_le : (evalHomog f x.num (x.den : ℤ)).natAbs ≤ B_y := by
    have hR := evalHomog_natAbs_le f x.num x.den
    have hmx : max (x.num.natAbs : ℝ) (x.den : ℝ) ≤ ((max 1 B_x : ℕ) : ℝ) := by
      have h1 : (x.num.natAbs : ℝ) ≤ ((max 1 B_x : ℕ) : ℝ) := by
        exact_mod_cast le_trans hx_num_le (le_max_right 1 B_x)
      have h2 : (x.den : ℝ) ≤ ((max 1 B_x : ℕ) : ℝ) := by
        exact_mod_cast le_trans hx_den_le (le_max_right 1 B_x)
      exact max_le h1 h2
    have hR2 : ((evalHomog f x.num (x.den : ℤ)).natAbs : ℝ) ≤ (B_y : ℝ) := by
      have hpow : (max (x.num.natAbs : ℝ) (x.den : ℝ)) ^ d ≤ ((max 1 B_x : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (le_trans (Nat.cast_nonneg _) (le_max_right _ _)) hmx d
      have hcoeff_nonneg : (0 : ℝ) ≤ ((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ)) := by positivity
      have hB_cast : (B_y : ℝ) = ((d : ℝ) + 1) * (1 + (polyMaxCoeff f : ℝ)) *
          ((max 1 B_x : ℕ) : ℝ) ^ d := by
        unfold B_y; push_cast; ring
      rw [hB_cast]
      exact le_trans hR (mul_le_mul_of_nonneg_left hpow hcoeff_nonneg)
    exact_mod_cast hR2
  have hx_den_pow_le : x.den ^ d ≤ B_y := by
    have h1 : x.den ^ d ≤ (max 1 B_x) ^ d :=
      Nat.pow_le_pow_left (le_trans hx_den_le (le_max_right 1 B_x)) d
    have h2 : 1 ≤ (d + 1) * (1 + polyMaxCoeff f) := Nat.mul_pos (by omega) (by omega)
    exact le_trans h1 (Nat.le_mul_of_pos_left _ h2)
  have hy_num_le : y.num.natAbs ≤ B_y := by
    have h1 : y.num.natAbs ≤ y.num.natAbs ^ m := Nat.le_self_pow (by omega : m ≠ 0) _
    exact le_trans h1 (le_trans hy_num_pow_le hF_nat_le)
  have hy_den_le : y.den ≤ B_y := by
    have h1 : y.den ≤ y.den ^ m := Nat.le_self_pow (by omega : m ≠ 0) _
    exact le_trans h1 (le_trans hy_den_pow_le hx_den_pow_le)
  exact ⟨⟨hx_num_le, hx_den_le⟩, ⟨⟨hy_num_le, hy_den_le⟩, hm_le⟩⟩

/-- **Corollary 5.6 (Rational Lebesgue–Nagell Finiteness, `Set.Finite`)**:
Conditional ONLY on `ATGTheoremB_Proj`, for any nonzero `c ∈ ℤ`, there are only finitely many
rational solutions `(x, y, m) ∈ ℚ × ℚ × ℕ` to `y^m = x² + c` with `m ≥ 5` and `y ∉ {0, 1, -1}`. -/
theorem rational_lebesgue_nagell_finite (hB : ATGTheoremB_Proj) {c : ℤ} (hc : c ≠ 0) :
    {t : ℚ × ℚ × ℕ |
      5 ≤ t.2.2 ∧ t.2.1 ≠ 0 ∧ t.2.1 ≠ 1 ∧ t.2.1 ≠ -1 ∧
      t.2.1 ^ t.2.2 = t.1 ^ 2 + (c : ℚ)}.Finite := by
  have hdeg : (X ^ 2 + C c : Polynomial ℤ).natDegree = 2 := by compute_degree!
  have hsqf : Squarefree ((X ^ 2 + C c : Polynomial ℤ).map (Int.castRingHom ℚ)) := by
    have hmap : (X ^ 2 + C c : Polynomial ℤ).map (Int.castRingHom ℚ) = X ^ 2 + C (c : ℚ) := by simp
    rw [hmap]
    refine squarefree_of_coprime_deriv ?_
    have hderiv : derivative (X ^ 2 + C (c : ℚ)) = C (2 : ℚ) * X := by
      simp [map_ofNat]; ring
    rw [hderiv]
    refine ⟨C ((c : ℚ)⁻¹), -(C ((2 * (c : ℚ))⁻¹) * X), ?_⟩
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    calc
      C ((c : ℚ)⁻¹) * (X ^ 2 + C (c : ℚ)) + -(C ((2 * (c : ℚ))⁻¹) * X) * (C (2 : ℚ) * X)
          = C ((c : ℚ)⁻¹) * X ^ 2 + C ((c : ℚ)⁻¹ * (c : ℚ)) -
              C ((2 * (c : ℚ))⁻¹ * 2) * X ^ 2 := by simp only [C_mul]; ring
      _ = C ((c : ℚ)⁻¹) * X ^ 2 + C 1 - C ((c : ℚ)⁻¹) * X ^ 2 := by
            have h1 : (c : ℚ)⁻¹ * (c : ℚ) = 1 := inv_mul_cancel₀ hcQ
            have h2 : (2 * (c : ℚ))⁻¹ * 2 = (c : ℚ)⁻¹ := by field_simp
            rw [h1, h2]
      _ = 1 := by simp
  refine (superelliptic_solutions_finite hB (by omega : 2 ≤ (X ^ 2 + C c : Polynomial ℤ).natDegree)
    hsqf).subset ?_
  rintro ⟨x, y, m⟩ ⟨hm, h0, h1, hm1, heq⟩
  dsimp only at hm h0 h1 hm1 heq
  change SuperellipticGenus2 (X ^ 2 + C c : Polynomial ℤ).natDegree m ∧
    y ≠ 0 ∧ y ≠ 1 ∧ y ≠ -1 ∧ y ^ m = ((X ^ 2 + C c : Polynomial ℤ).map (Int.castRingHom ℚ)).eval x
  refine ⟨?_, h0, h1, hm1, ?_⟩
  · rw [hdeg]
    refine ⟨le_rfl, by omega, ?_⟩
    have hgcd2 : Nat.gcd 2 m ≤ 2 := Nat.gcd_le_left m (by norm_num)
    omega
  · simpa using heq

/-- **Corollary 5.7 (Rational Erdős–Selfridge Finiteness, `Set.Finite`)**:
Conditional ONLY on `ATGTheoremB_Proj`, for any `k ≥ 2`, there are only finitely many
rational solutions `(x, y, m) ∈ ℚ × ℚ × ℕ` to `y^m = ∏_{j=0}^{k-1} (x + j)` with
`g(y^m = ∏_{j=0}^{k-1} (x + j)) ≥ 2` and `y ∉ {0, 1, -1}`. -/
theorem rational_erdos_selfridge_finite (hB : ATGTheoremB_Proj) {k : ℕ} (hk : 2 ≤ k) :
    {t : ℚ × ℚ × ℕ |
      SuperellipticGenus2 k t.2.2 ∧ t.2.1 ≠ 0 ∧ t.2.1 ≠ 1 ∧ t.2.1 ≠ -1 ∧
      t.2.1 ^ t.2.2 = ∏ j ∈ Finset.range k, (t.1 + (j : ℚ))}.Finite := by
  have hdeg : (erdosSelfridgePoly k).natDegree = k :=
    (erdosSelfridgePoly_monic_and_natDegree k).2
  refine (superelliptic_solutions_finite hB (by omega)
    (erdosSelfridgePoly_squarefree_Q k)).subset ?_
  rintro ⟨x, y, m⟩ ⟨hg, h0, h1, hm1, heq⟩
  refine ⟨hdeg.symm ▸ hg, h0, h1, hm1, ?_⟩
  have heval : ((erdosSelfridgePoly k).map (Int.castRingHom ℚ)).eval x =
      ∏ j ∈ Finset.range k, (x + (j : ℚ)) := by
    unfold erdosSelfridgePoly
    rw [Polynomial.map_prod, eval_prod]
    refine Finset.prod_congr rfl fun j _ => by simp
  rwa [heval]

end ATGBreakthroughs.Path5
