import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path4_DynamicalZsigmondy

/-!
# Path 4 (Part 2): Concrete Call–Silverman Canonical Height & Uniform Northcott Floor over `ℚ`

Constructs the concrete arithmetic-dynamics height machinery over `ℚ` for **every**
polynomial `f ∈ ℤ[X]` of degree `d ≥ 2` (monic or non-monic):
1. **Concrete Weil height**: `ratHeight (x : ℚ) = log max(|x.num|, x.den)`.
2. **Exact denominator & cancellation bounds**:
   - `den_evalQ_dvd_den_pow`: `(evalQ f x).den ∣ x.den ^ f.natDegree`
   - `gcd_evalHomog_den_pow_dvd`: `gcd(|evalHomog f x.num x.den|, x.den ^ d) ∣ |lc(f)| ^ d`
3. **Height transformation bound (`exists_ratHeight_evalQ_bound`)**:
   `|ratHeight (evalQ f x) - d · ratHeight x| ≤ C_f` for an explicit `C_f ≥ 0` depending only on `f`.
4. **Concrete Call–Silverman canonical height (`canonicalHeight f x`)**:
   Defined via the absolutely convergent telescoping series, proving exact scaling
   `canonicalHeight f (evalQ f x) = d · canonicalHeight f x`, uniform comparison
   `|canonicalHeight f x - ratHeight x| ≤ C_f / (d - 1)`, and `0 ≤ canonicalHeight f x`.
5. **Explicit Northcott box & uniform floor (`canonicalHeight_uniform_floor`)**:
   Every wandering rational point `a ∈ ℚ` satisfies `d^{-M} ≤ canonicalHeight f a`
   for an explicit `M : ℕ` depending only on `f`.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path4

/-- Concrete evaluation of `f ∈ ℤ[X]` as a map `ℚ → ℚ`. -/
noncomputable def evalQ (f : Polynomial ℤ) (x : ℚ) : ℚ :=
  (f.map (Int.castRingHom ℚ)).eval x

/-- Concrete logarithmic Weil height `h(x) = log max(|x.num|, x.den)` on `ℚ`. -/
noncomputable def ratHeight (x : ℚ) : ℝ :=
  Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ))

lemma one_le_max_num_den_real (x : ℚ) : (1 : ℝ) ≤ max (x.num.natAbs : ℝ) (x.den : ℝ) :=
  le_trans (by exact_mod_cast x.den_pos : (1 : ℝ) ≤ (x.den : ℝ)) (le_max_right _ _)

lemma ratHeight_nonneg (x : ℚ) : 0 ≤ ratHeight x :=
  Real.log_nonneg (one_le_max_num_den_real x)

lemma evalQ_mul_den_pow (f : Polynomial ℤ) (x : ℚ) :
    evalQ f x * (x.den : ℚ) ^ f.natDegree = (evalHomog f x.num (x.den : ℤ) : ℚ) := by
  unfold evalQ
  set d := f.natDegree
  have hdecomp : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i :=
    f.as_sum_range_C_mul_X_pow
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

/-- Integer cross-multiplication identity:
`(evalQ f x).num * x.den ^ d = evalHomog f x.num x.den * (evalQ f x).den`. -/
lemma evalQ_num_mul_den_pow_eq (f : Polynomial ℤ) (x : ℚ) :
    (evalQ f x).num * (x.den : ℤ) ^ f.natDegree =
      evalHomog f x.num (x.den : ℤ) * ((evalQ f x).den : ℤ) := by
  have hQ : ((evalQ f x).num : ℚ) * (x.den : ℚ) ^ f.natDegree =
      (evalHomog f x.num (x.den : ℤ) : ℚ) * ((evalQ f x).den : ℚ) := by
    have h1 := evalQ_mul_den_pow f x
    have h2 : evalQ f x * ((evalQ f x).den : ℚ) = ((evalQ f x).num : ℚ) :=
      Rat.mul_den_eq_num (evalQ f x)
    calc
      ((evalQ f x).num : ℚ) * (x.den : ℚ) ^ f.natDegree
          = (evalQ f x * ((evalQ f x).den : ℚ)) * (x.den : ℚ) ^ f.natDegree := by rw [h2]
      _ = (evalQ f x * (x.den : ℚ) ^ f.natDegree) * ((evalQ f x).den : ℚ) := by ring
      _ = (evalHomog f x.num (x.den : ℤ) : ℚ) * ((evalQ f x).den : ℚ) := by rw [h1]
  exact_mod_cast hQ

/-- Natural-number cross-multiplication identity for `evalQ f x`. -/
lemma evalQ_natAbs_mul_den_pow_eq (f : Polynomial ℤ) (x : ℚ) :
    (evalQ f x).num.natAbs * x.den ^ f.natDegree =
      (evalHomog f x.num (x.den : ℤ)).natAbs * (evalQ f x).den := by
  have h := congrArg Int.natAbs (evalQ_num_mul_den_pow_eq f x)
  simpa [Int.natAbs_mul, Int.natAbs_pow] using h

/-- For any `f ∈ ℤ[X]` and `x ∈ ℚ`, `(evalQ f x).den ∣ x.den ^ f.natDegree`. -/
lemma den_evalQ_dvd_den_pow (f : Polynomial ℤ) (x : ℚ) :
    (evalQ f x).den ∣ x.den ^ f.natDegree := by
  have h := evalQ_natAbs_mul_den_pow_eq f x
  have hdvd : (evalQ f x).den ∣ (evalQ f x).num.natAbs * x.den ^ f.natDegree :=
    ⟨(evalHomog f x.num (x.den : ℤ)).natAbs, by linarith⟩
  exact (evalQ f x).reduced.symm.dvd_of_dvd_mul_left hdvd

/-- By induction on `m`, `((evalQ f)^[m] a).den ∣ a.den ^ (f.natDegree ^ m)`. -/
lemma den_evalQ_iter_dvd (f : Polynomial ℤ) (a : ℚ) (m : ℕ) :
    ((evalQ f)^[m] a).den ∣ a.den ^ (f.natDegree ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact dvd_trans (den_evalQ_dvd_den_pow f ((evalQ f)^[m] a)) (pow_dvd_pow_of_dvd ih f.natDegree)

/-- Hence `radical ((evalQ f)^[m] a).den ≤ a.den` for every `m : ℕ`. -/
lemma radical_den_evalQ_iter_le (f : Polynomial ℤ) (a : ℚ) (m : ℕ) :
    radical ((evalQ f)^[m] a).den ≤ a.den := by
  have hdvd := den_evalQ_iter_dvd f a m
  have hpos : 0 < ((evalQ f)^[m] a).den := ((evalQ f)^[m] a).den_pos
  have ha_pos : 0 < a.den := a.den_pos
  have hsub : ((evalQ f)^[m] a).den.primeFactors ⊆ a.den.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, hp.1.dvd_of_dvd_pow (dvd_trans hp.2.1 hdvd), ha_pos.ne'⟩
  have hrad_dvd : radical ((evalQ f)^[m] a).den ∣ radical a.den :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  exact le_trans (Nat.le_of_dvd (radical_pos a.den) hrad_dvd) (radical_le_self ha_pos)

/-! ## Step 1: Exact Cancellation Bound & Height Transformation Inequality -/

/-- Exact cancellation bound: for any `f ∈ ℤ[X]` with `1 ≤ f.natDegree` and any `x ∈ ℚ`,
`gcd(|evalHomog f x.num x.den|, x.den ^ d) ∣ |lc(f)| ^ d`. -/
lemma gcd_evalHomog_den_pow_dvd {f : Polynomial ℤ} (hd : 1 ≤ f.natDegree) (x : ℚ) :
    Nat.gcd (evalHomog f x.num (x.den : ℤ)).natAbs (x.den ^ f.natDegree) ∣
      f.leadingCoeff.natAbs ^ f.natDegree := by
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp at hd
  set d := f.natDegree
  have hlc_ne : f.leadingCoeff.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  set g := Nat.gcd (evalHomog f x.num (x.den : ℤ)).natAbs (x.den ^ d)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  by_cases he0 : e = 0
  · subst he0; simp
  set k := f.leadingCoeff.natAbs.factorization p
  by_cases hle : e ≤ d * k
  · have hpk : p ^ k ∣ f.leadingCoeff.natAbs := Nat.ordProj_dvd _ p
    exact dvd_trans (pow_dvd_pow p hle) (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hpk d)
  · exfalso
    have hgt : d * k < e := by omega
    have hpe_E : p ^ e ∣ (evalHomog f x.num (x.den : ℤ)).natAbs := dvd_trans hpe (Nat.gcd_dvd_left _ _)
    have hpe_D : p ^ e ∣ x.den ^ d := dvd_trans hpe (Nat.gcd_dvd_right _ _)
    have hD_ne : x.den ^ d ≠ 0 := (pow_pos x.den_pos d).ne'
    have he_le_D : e ≤ (x.den ^ d).factorization p :=
      (hp.pow_dvd_iff_le_factorization hD_ne).mp hpe_D
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he_le_D
    have hk_lt_den : k < x.den.factorization p := by nlinarith
    have hpk1_den : p ^ (k + 1) ∣ x.den :=
      (hp.pow_dvd_iff_le_factorization x.den_pos.ne').mpr (by omega)
    have hk1_le_e : k + 1 ≤ e := by nlinarith
    have hpk1_E : ((p ^ (k + 1) : ℕ) : ℤ) ∣ evalHomog f x.num (x.den : ℤ) :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans (pow_dvd_pow p hk1_le_e) hpe_E))
    -- Split evalHomog into leading term plus lower-degree terms (each divisible by x.den)
    have hsplit : evalHomog f x.num (x.den : ℤ) =
        f.leadingCoeff * x.num ^ d +
          ∑ i ∈ Finset.range d, f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d - i) := by
      unfold evalHomog
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff, add_comm]
    have hlower_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣
        ∑ i ∈ Finset.range d, f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hden_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (x.den : ℤ) :=
        Int.natCast_dvd_natCast.mpr hpk1_den
      have hpow_dvd : (x.den : ℤ) ∣ (x.den : ℤ) ^ (d - i) :=
        dvd_pow_self (x.den : ℤ) (by omega)
      exact dvd_mul_of_dvd_right (dvd_trans hden_dvd hpow_dvd) _
    rw [hsplit] at hpk1_E
    have hlead_dvdZ : ((p ^ (k + 1) : ℕ) : ℤ) ∣ f.leadingCoeff * x.num ^ d := by
      have h := dvd_sub hpk1_E hlower_dvd
      simpa using h
    have hlead_dvd : p ^ (k + 1) ∣ f.leadingCoeff.natAbs * x.num.natAbs ^ d := by
      have h := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hlead_dvdZ)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hp_den : p ∣ x.den := dvd_trans (dvd_pow_self p (by omega)) hpk1_den
    have hcop_p_num : Nat.Coprime p x.num.natAbs :=
      hp.coprime_iff_not_dvd.mpr fun hpn =>
        hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpn hp_den)
    have hcop_pow : Nat.Coprime (p ^ (k + 1)) (x.num.natAbs ^ d) := hcop_p_num.pow (k + 1) d
    have hpk1_lc : p ^ (k + 1) ∣ f.leadingCoeff.natAbs :=
      hcop_pow.dvd_of_dvd_mul_right hlead_dvd
    exact Nat.pow_succ_factorization_not_dvd hlc_ne hp hpk1_lc

/-- Exact `max` relation between `(evalQ f x)` and `(evalHomog f x.num x.den, x.den ^ d)`. -/
lemma evalQ_max_num_den_mul_gcd (f : Polynomial ℤ) (x : ℚ) :
    let g := Nat.gcd (evalHomog f x.num (x.den : ℤ)).natAbs (x.den ^ f.natDegree)
    g * max (evalQ f x).num.natAbs (evalQ f x).den =
      max (evalHomog f x.num (x.den : ℤ)).natAbs (x.den ^ f.natDegree) := by
  intro g
  set E := (evalHomog f x.num (x.den : ℤ)).natAbs
  set D := x.den ^ f.natDegree
  have hD_pos : 0 < D := pow_pos x.den_pos f.natDegree
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right E hD_pos
  have hgE : g ∣ E := Nat.gcd_dvd_left E D
  have hgD : g ∣ D := Nat.gcd_dvd_right E D
  have hcop_ED : Nat.Coprime (E / g) (D / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcross := evalQ_natAbs_mul_den_pow_eq f x
  have hcross_div : (evalQ f x).num.natAbs * (D / g) = (E / g) * (evalQ f x).den := by
    have h1 : g * ((evalQ f x).num.natAbs * (D / g)) = g * ((E / g) * (evalQ f x).den) := by
      calc
        g * ((evalQ f x).num.natAbs * (D / g))
            = (evalQ f x).num.natAbs * (g * (D / g)) := by ring
        _ = (evalQ f x).num.natAbs * D := by rw [Nat.mul_div_cancel' hgD]
        _ = E * (evalQ f x).den := hcross
        _ = (g * (E / g)) * (evalQ f x).den := by rw [Nat.mul_div_cancel' hgE]
        _ = g * ((E / g) * (evalQ f x).den) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hden_eq : (evalQ f x).den = D / g := by
    apply Nat.dvd_antisymm
    · have h1 : (evalQ f x).den ∣ (evalQ f x).num.natAbs * (D / g) :=
        ⟨E / g, by linarith⟩
      exact (evalQ f x).reduced.symm.dvd_of_dvd_mul_left h1
    · have h1 : D / g ∣ (E / g) * (evalQ f x).den :=
        ⟨(evalQ f x).num.natAbs, by linarith⟩
      exact hcop_ED.symm.dvd_of_dvd_mul_left h1
  have hnum_eq : (evalQ f x).num.natAbs = E / g := by
    have hDg_pos : 0 < D / g := Nat.div_pos (Nat.le_of_dvd hD_pos hgD) hg_pos
    rw [hden_eq] at hcross_div
    exact Nat.eq_of_mul_eq_mul_right hDg_pos hcross_div
  rw [hnum_eq, hden_eq, mul_max_of_nonneg _ _ (Nat.zero_le g),
    Nat.mul_div_cancel' hgE, Nat.mul_div_cancel' hgD]

/-- **Lemma 4.5 (Explicit Height Transformation Bound on `ℚ`)**:
For every `f ∈ ℤ[X]` with `1 ≤ f.natDegree`, there exists `C_f ≥ 0` such that for all `x ∈ ℚ`,
`|ratHeight (evalQ f x) - f.natDegree * ratHeight x| ≤ C_f`. -/
theorem exists_ratHeight_evalQ_bound {f : Polynomial ℤ} (hd : 1 ≤ f.natDegree) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ x : ℚ,
      |ratHeight (evalQ f x) - (f.natDegree : ℝ) * ratHeight x| ≤ C_f := by
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp at hd
  set d := f.natDegree
  have hlc_ge1 : 1 ≤ f.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  set P := max 1 (polyMaxCoeff f)
  have hP1 : 1 ≤ P := le_max_left 1 _
  set M_f : ℕ := 1 + 2 * d * P
  have hMf1 : 1 ≤ M_f := by omega
  set B_up : ℝ := ((d + 1 : ℕ) : ℝ) * (P : ℝ)
  set B_lo : ℝ := 2 * (M_f : ℝ) ^ d * (f.leadingCoeff.natAbs : ℝ) ^ d
  have hBup_ge1 : 1 ≤ B_up := by
    have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
    have h2 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    nlinarith
  have hBlo_ge1 : 1 ≤ B_lo := by
    have h1 : (1 : ℝ) ≤ (M_f : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hMf1)
    have h2 : (1 : ℝ) ≤ (f.leadingCoeff.natAbs : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hlc_ge1)
    nlinarith
  set C_f : ℝ := max (Real.log B_up) (Real.log B_lo)
  refine ⟨C_f, le_trans (Real.log_nonneg hBup_ge1) (le_max_left _ _), fun x => ?_⟩
  set E := (evalHomog f x.num (x.den : ℤ)).natAbs
  set D := x.den ^ d
  set g := Nat.gcd E D
  have hD_pos : 0 < D := pow_pos x.den_pos d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right E hD_pos
  have hg_le : g ≤ f.leadingCoeff.natAbs ^ d :=
    Nat.le_of_dvd (pow_pos hlc_ge1 d) (gcd_evalHomog_den_pow_dvd hd x)
  have hmax_eq := evalQ_max_num_den_mul_gcd f x
  set Hx : ℝ := max (x.num.natAbs : ℝ) (x.den : ℝ)
  set Hy : ℝ := max ((evalQ f x).num.natAbs : ℝ) ((evalQ f x).den : ℝ)
  have hHx_ge1 : 1 ≤ Hx := one_le_max_num_den_real x
  have hHy_ge1 : 1 ≤ Hy := one_le_max_num_den_real (evalQ f x)
  have hHx_pos : 0 < Hx := lt_of_lt_of_le zero_lt_one hHx_ge1
  have hHy_pos : 0 < Hy := lt_of_lt_of_le zero_lt_one hHy_ge1
  -- Upper bound: Hy ≤ B_up * Hx ^ d
  have hE_le : (E : ℝ) ≤ B_up * Hx ^ d := by
    have hsum : E ≤ ∑ i ∈ Finset.range (d + 1),
        (f.coeff i).natAbs * x.num.natAbs ^ i * x.den ^ (d - i) := by
      unfold E evalHomog
      refine le_trans (finset_natAbs_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      simp [d, Int.natAbs_mul, Int.natAbs_pow]
    have hsumR : (E : ℝ) ≤ ∑ i ∈ Finset.range (d + 1),
        ((f.coeff i).natAbs : ℝ) * (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - i) := by
      exact_mod_cast hsum
    refine le_trans hsumR ?_
    calc
      ∑ i ∈ Finset.range (d + 1),
          ((f.coeff i).natAbs : ℝ) * (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - i)
          ≤ ∑ _i ∈ Finset.range (d + 1), (P : ℝ) * Hx ^ d := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hc_le : ((f.coeff i).natAbs : ℝ) ≤ (P : ℝ) := by
              by_cases hc0 : f.coeff i = 0
              · simp [hc0]
              · have hmem : i ∈ f.support := Polynomial.mem_support_iff.mpr hc0
                have h1 : (f.coeff i).natAbs ≤ polyMaxCoeff f :=
                  Finset.le_sup (f := fun j => (f.coeff j).natAbs) hmem
                exact_mod_cast le_trans h1 (le_max_right 1 _)
            have hnum_le : (x.num.natAbs : ℝ) ^ i ≤ Hx ^ i :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) i
            have hden_le : (x.den : ℝ) ^ (d - i) ≤ Hx ^ (d - i) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) (d - i)
            have hpow_mul : (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - i) ≤ Hx ^ d := by
              have h1 := mul_le_mul hnum_le hden_le (by positivity) (by positivity)
              rwa [← pow_add, Nat.add_sub_of_le hi_le] at h1
            have h2 := mul_le_mul hc_le hpow_mul (by positivity) (by positivity)
            simpa [mul_assoc] using h2
      _ = B_up * Hx ^ d := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  have hD_le : (D : ℝ) ≤ B_up * Hx ^ d := by
    have h1 : (D : ℝ) ≤ Hx ^ d := by
      unfold D; push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) d
    calc (D : ℝ) = 1 * (D : ℝ) := (one_mul _).symm
      _ ≤ B_up * Hx ^ d := mul_le_mul hBup_ge1 h1 (by positivity) (by positivity)
  have hHy_le : Hy ≤ B_up * Hx ^ d := by
    have hle_max : max (evalQ f x).num.natAbs (evalQ f x).den ≤ max E D := by
      have h1 : 1 * max (evalQ f x).num.natAbs (evalQ f x).den ≤
          g * max (evalQ f x).num.natAbs (evalQ f x).den :=
        Nat.mul_le_mul_right _ hg_pos
      rw [one_mul, hmax_eq] at h1
      exact h1
    have hle_maxR : Hy ≤ max (E : ℝ) (D : ℝ) := by
      unfold Hy; exact_mod_cast hle_max
    exact le_trans hle_maxR (max_le hE_le hD_le)
  -- Lower bound: Hx ^ d ≤ B_lo * Hy
  have hHx_le_maxED : Hx ^ d ≤ 2 * (M_f : ℝ) ^ d * max (E : ℝ) (D : ℝ) := by
    by_cases hsmall : x.num.natAbs ≤ M_f * x.den
    · have hHx_le : Hx ≤ (M_f : ℝ) * (x.den : ℝ) := by
        refine max_le (by exact_mod_cast hsmall) ?_
        have h1 : (1 : ℝ) * (x.den : ℝ) ≤ (M_f : ℝ) * (x.den : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hMf1) (Nat.cast_nonneg _)
        linarith
      have hpow : Hx ^ d ≤ (M_f : ℝ) ^ d * (D : ℝ) := by
        calc Hx ^ d ≤ ((M_f : ℝ) * (x.den : ℝ)) ^ d := pow_le_pow_left₀ hHx_pos.le hHx_le d
          _ = (M_f : ℝ) ^ d * (D : ℝ) := by unfold D; rw [mul_pow]; push_cast; rfl
      have hD_le_max : (D : ℝ) ≤ max (E : ℝ) (D : ℝ) := le_max_right _ _
      have h1 : (M_f : ℝ) ^ d * (D : ℝ) ≤ 2 * (M_f : ℝ) ^ d * max (E : ℝ) (D : ℝ) := by
        have hpos : 0 ≤ (M_f : ℝ) ^ d := by positivity
        nlinarith
      exact le_trans hpow h1
    · push Not at hsmall
      have hden_lt_num : x.den < x.num.natAbs := by
        have h1 : x.den ≤ M_f * x.den := Nat.le_mul_of_pos_left _ hMf1
        omega
      have hHx_eq : Hx = (x.num.natAbs : ℝ) :=
        max_eq_left (by exact_mod_cast hden_lt_num.le)
      have hsplit : evalHomog f x.num (x.den : ℤ) =
          f.leadingCoeff * x.num ^ d +
            ∑ i ∈ Finset.range d, f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d - i) := by
        unfold evalHomog
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff, add_comm]
      set R_low := (∑ i ∈ Finset.range d, f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d - i)).natAbs
      have hRlow_le : (R_low : ℝ) ≤ (d : ℝ) * (P : ℝ) * (x.num.natAbs : ℝ) ^ (d - 1) * (x.den : ℝ) := by
        have h1 : R_low ≤ ∑ i ∈ Finset.range d,
            (f.coeff i).natAbs * x.num.natAbs ^ i * x.den ^ (d - i) := by
          unfold R_low
          refine le_trans (finset_natAbs_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
          simp [Int.natAbs_mul, Int.natAbs_pow]
        have h1R : (R_low : ℝ) ≤ ∑ i ∈ Finset.range d,
            ((f.coeff i).natAbs : ℝ) * (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - i) := by
          exact_mod_cast h1
        refine le_trans h1R ?_
        calc
          ∑ i ∈ Finset.range d,
              ((f.coeff i).natAbs : ℝ) * (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - i)
              ≤ ∑ _i ∈ Finset.range d, (P : ℝ) * (x.num.natAbs : ℝ) ^ (d - 1) * (x.den : ℝ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_lt : i < d := Finset.mem_range.mp hi
                have hc_le : ((f.coeff i).natAbs : ℝ) ≤ (P : ℝ) := by
                  by_cases hc0 : f.coeff i = 0
                  · simp [hc0]
                  · have hmem : i ∈ f.support := Polynomial.mem_support_iff.mpr hc0
                    exact_mod_cast le_trans (Finset.le_sup (f := fun j => (f.coeff j).natAbs) hmem)
                      (le_max_right 1 _)
                have hden_le_num : (x.den : ℝ) ≤ (x.num.natAbs : ℝ) := by exact_mod_cast hden_lt_num.le
                have hdi_split : d - i = (d - 1 - i) + 1 := by omega
                have hpow_le : (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - i) ≤
                    (x.num.natAbs : ℝ) ^ (d - 1) * (x.den : ℝ) := by
                  rw [hdi_split, pow_succ]
                  have hmid : (x.den : ℝ) ^ (d - 1 - i) ≤ (x.num.natAbs : ℝ) ^ (d - 1 - i) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hden_le_num _
                  have hmul := mul_le_mul_of_nonneg_left hmid
                    (pow_nonneg (Nat.cast_nonneg (α := ℝ) x.num.natAbs) i)
                  rw [← pow_add, show i + (d - 1 - i) = d - 1 by omega] at hmul
                  have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (α := ℝ) x.den)
                  calc
                    (x.num.natAbs : ℝ) ^ i * ((x.den : ℝ) ^ (d - 1 - i) * (x.den : ℝ))
                        = (x.num.natAbs : ℝ) ^ i * (x.den : ℝ) ^ (d - 1 - i) * (x.den : ℝ) := by ring
                    _ ≤ (x.num.natAbs : ℝ) ^ (d - 1) * (x.den : ℝ) := hmul2
                have h2 := mul_le_mul hc_le hpow_le (by positivity) (by positivity)
                simpa [mul_assoc] using h2
          _ = (d : ℝ) * (P : ℝ) * (x.num.natAbs : ℝ) ^ (d - 1) * (x.den : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have htri : (f.leadingCoeff * x.num ^ d).natAbs ≤ E + R_low := by
        have h1 : f.leadingCoeff * x.num ^ d =
            evalHomog f x.num (x.den : ℤ) -
              ∑ i ∈ Finset.range d, f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d - i) := by
          linarith
        have h2 := Int.natAbs_sub_le (evalHomog f x.num (x.den : ℤ))
          (∑ i ∈ Finset.range d, f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d - i))
        rw [← h1] at h2
        exact h2
      have hlead_ge : (x.num.natAbs : ℝ) ^ d ≤ (E : ℝ) + (R_low : ℝ) := by
        have h1 : x.num.natAbs ^ d ≤ (f.leadingCoeff * x.num ^ d).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow]
          exact Nat.le_mul_of_pos_left _ hlc_ge1
        exact_mod_cast le_trans h1 htri
      have hRlow_half : 2 * (R_low : ℝ) ≤ (x.num.natAbs : ℝ) ^ d := by
        have hsmallR : 2 * (d : ℝ) * (P : ℝ) * (x.den : ℝ) ≤ (x.num.natAbs : ℝ) := by
          have hnat : 2 * d * P * x.den ≤ x.num.natAbs := by
            have h1 : 2 * d * P ≤ M_f := by omega
            have h2 := Nat.mul_le_mul_right x.den h1
            omega
          exact_mod_cast hnat
        have hpow_d : (x.num.natAbs : ℝ) ^ d = (x.num.natAbs : ℝ) ^ (d - 1) * (x.num.natAbs : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        rw [hpow_d]
        have h1 := mul_le_mul_of_nonneg_left hsmallR (pow_nonneg (Nat.cast_nonneg (α := ℝ) x.num.natAbs) (d - 1))
        linarith
      have hHx_le_2E : Hx ^ d ≤ 2 * (E : ℝ) := by
        rw [hHx_eq]; linarith
      have hMf_pow_ge1 : (1 : ℝ) ≤ (M_f : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hMf1)
      have hE_le_max : (E : ℝ) ≤ max (E : ℝ) (D : ℝ) := le_max_left _ _
      nlinarith
  have hmaxED_le : max (E : ℝ) (D : ℝ) ≤ (f.leadingCoeff.natAbs : ℝ) ^ d * Hy := by
    have hmaxR : (g : ℝ) * Hy = max (E : ℝ) (D : ℝ) := by
      unfold Hy; exact_mod_cast hmax_eq
    have hgR : (g : ℝ) ≤ (f.leadingCoeff.natAbs : ℝ) ^ d := by exact_mod_cast hg_le
    rw [← hmaxR]
    exact mul_le_mul_of_nonneg_right hgR hHy_pos.le
  have hHx_le_Blo : Hx ^ d ≤ B_lo * Hy := by
    calc
      Hx ^ d ≤ 2 * (M_f : ℝ) ^ d * max (E : ℝ) (D : ℝ) := hHx_le_maxED
      _ ≤ 2 * (M_f : ℝ) ^ d * ((f.leadingCoeff.natAbs : ℝ) ^ d * Hy) :=
            mul_le_mul_of_nonneg_left hmaxED_le (by positivity)
      _ = B_lo * Hy := by unfold B_lo; ring
  -- Convert multiplicative bounds to logarithmic bounds
  have hlog_up : ratHeight (evalQ f x) - (d : ℝ) * ratHeight x ≤ C_f := by
    have h1 := Real.log_le_log hHy_pos hHy_le
    rw [Real.log_mul (by positivity) (pow_pos hHx_pos d).ne', Real.log_pow] at h1
    have h2 : Real.log B_up ≤ C_f := le_max_left _ _
    unfold ratHeight
    linarith
  have hlog_lo : (d : ℝ) * ratHeight x - ratHeight (evalQ f x) ≤ C_f := by
    have h1 := Real.log_le_log (pow_pos hHx_pos d) hHx_le_Blo
    rw [Real.log_pow, Real.log_mul (by positivity) hHy_pos.ne'] at h1
    have h2 : Real.log B_lo ≤ C_f := le_max_right _ _
    unfold ratHeight
    linarith
  exact abs_le.mpr ⟨by linarith, hlog_up⟩

/-! ## Step 2: Concrete Call–Silverman Canonical Height via Telescoping Series -/

/-- `m`-th telescoping increment `(h(f^{m+1}(x)) - d · h(f^m(x))) / d^{m+1}`. -/
noncomputable def canonicalHeightTerm (f : Polynomial ℤ) (x : ℚ) (m : ℕ) : ℝ :=
  (ratHeight ((evalQ f)^[m + 1] x) - (f.natDegree : ℝ) * ratHeight ((evalQ f)^[m] x)) /
    ((f.natDegree : ℝ) ^ (m + 1))

/-- Concrete Call–Silverman canonical height
`ĥ_f(x) = h(x) + ∑_{m=0}^∞ (h(f^{m+1}(x)) - d · h(f^m(x))) / d^{m+1}`. -/
noncomputable def canonicalHeight (f : Polynomial ℤ) (x : ℚ) : ℝ :=
  ratHeight x + ∑' m : ℕ, canonicalHeightTerm f x m

/-- Exact telescoping partial sum:
`h(x) + ∑_{m < N} canonicalHeightTerm f x m = h(f^N(x)) / d^N`. -/
lemma canonicalHeight_partial_sum {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree) (x : ℚ) (N : ℕ) :
    ratHeight x + ∑ m ∈ Finset.range N, canonicalHeightTerm f x m =
      ratHeight ((evalQ f)^[N] x) / (f.natDegree : ℝ) ^ N := by
  have hd_pos : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold canonicalHeightTerm
    rw [pow_succ]
    have h1 : (f.natDegree : ℝ) ^ N ≠ 0 := (pow_pos hd_pos N).ne'
    have h2 : (f.natDegree : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
    ring

lemma summable_canonicalHeightTerm {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    {C_f : ℝ} (_hCf : 0 ≤ C_f)
    (hbound : ∀ x : ℚ, |ratHeight (evalQ f x) - (f.natDegree : ℝ) * ratHeight x| ≤ C_f)
    (x : ℚ) :
    Summable (canonicalHeightTerm f x) ∧
    |∑' m : ℕ, canonicalHeightTerm f x m| ≤ C_f / ((f.natDegree : ℝ) - 1) := by
  set d : ℝ := (f.natDegree : ℝ)
  have hd2 : (2 : ℝ) ≤ d := by unfold d; exact_mod_cast hd
  have hd_pos : 0 < d := by linarith
  have hinv_lt1 : d⁻¹ < 1 := by
    rw [inv_lt_one₀ hd_pos]; linarith
  have hgeom : Summable (fun m : ℕ => (C_f / d) * (d⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt1).mul_left (C_f / d)
  have hterm_le : ∀ m : ℕ, ‖canonicalHeightTerm f x m‖ ≤ (C_f / d) * (d⁻¹) ^ m := by
    intro m
    rw [Real.norm_eq_abs]
    unfold canonicalHeightTerm
    rw [abs_div, abs_of_nonneg (pow_nonneg hd_pos.le _)]
    have hnum : |ratHeight ((evalQ f)^[m + 1] x) - d * ratHeight ((evalQ f)^[m] x)| ≤ C_f := by
      rw [Function.iterate_succ_apply']
      exact hbound ((evalQ f)^[m] x)
    have hdiv : |ratHeight ((evalQ f)^[m + 1] x) - d * ratHeight ((evalQ f)^[m] x)| / d ^ (m + 1) ≤
        C_f / d ^ (m + 1) :=
      div_le_div_of_nonneg_right hnum (pow_nonneg hd_pos.le _)
    have heq : C_f / d ^ (m + 1) = (C_f / d) * (d⁻¹) ^ m := by
      rw [pow_succ', inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rwa [heq] at hdiv
  have hsum : Summable (canonicalHeightTerm f x) := Summable.of_norm_bounded hgeom hterm_le
  have htsum_geom : ∑' m : ℕ, (C_f / d) * (d⁻¹) ^ m = C_f / (d - 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt1]
    have hd1 : d - 1 ≠ 0 := by linarith
    have hd0 : d ≠ 0 := hd_pos.ne'
    field_simp
  have habs_le : |∑' m : ℕ, canonicalHeightTerm f x m| ≤ C_f / (d - 1) := by
    have h1 := norm_tsum_le_tsum_norm hsum.norm
    rw [Real.norm_eq_abs] at h1
    have h2 : ∑' m : ℕ, ‖canonicalHeightTerm f x m‖ ≤ ∑' m : ℕ, (C_f / d) * (d⁻¹) ^ m :=
      hsum.norm.tsum_le_tsum hterm_le hgeom
    linarith
  exact ⟨hsum, habs_le⟩

/-- **Theorem 4.6 (Properties of the Concrete Call–Silverman Canonical Height on `ℚ`)**:
For every `f ∈ ℤ[X]` of degree `d ≥ 2`:
1. `0 ≤ canonicalHeight f x` for all `x ∈ ℚ`;
2. `canonicalHeight f (evalQ f x) = d · canonicalHeight f x` for all `x ∈ ℚ`;
3. `∃ C₁ ≥ 0, ∀ x : ℚ, |ratHeight x - canonicalHeight f x| ≤ C₁`. -/
theorem canonicalHeight_properties {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree) :
    (∀ x : ℚ, 0 ≤ canonicalHeight f x) ∧
    (∀ x : ℚ, canonicalHeight f (evalQ f x) = (f.natDegree : ℝ) * canonicalHeight f x) ∧
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℚ, |ratHeight x - canonicalHeight f x| ≤ C₁) := by
  obtain ⟨C_f, hCf, hbound⟩ := exists_ratHeight_evalQ_bound (by omega : 1 ≤ f.natDegree)
  have hd_pos : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (f.natDegree : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, C_f / ((f.natDegree : ℝ) - 1), div_nonneg hCf hd1_pos.le, ?_⟩
  · intro x
    have hsum := (summable_canonicalHeightTerm hd hCf hbound x).1
    have htend : Filter.Tendsto
        (fun N => ratHeight x + ∑ m ∈ Finset.range N, canonicalHeightTerm f x m)
        Filter.atTop (nhds (canonicalHeight f x)) :=
      tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    rw [canonicalHeight_partial_sum hd x N]
    exact div_nonneg (ratHeight_nonneg _) (pow_nonneg hd_pos.le N)
  · intro x
    have hsum := (summable_canonicalHeightTerm hd hCf hbound x).1
    have hshift : ∀ m : ℕ,
        (f.natDegree : ℝ) * canonicalHeightTerm f x (m + 1) =
          canonicalHeightTerm f (evalQ f x) m := by
      intro m
      unfold canonicalHeightTerm
      have h1 : (evalQ f)^[m + 2] x = (evalQ f)^[m + 1] (evalQ f x) := by
        rw [← Function.iterate_succ_apply]
      have h2 : (evalQ f)^[m + 1] x = (evalQ f)^[m] (evalQ f x) := by
        rw [← Function.iterate_succ_apply]
      rw [show m + 1 + 1 = m + 2 by omega, h1, h2, pow_succ]
      have hd0 : (f.natDegree : ℝ) ≠ 0 := hd_pos.ne'
      have hp0 : (f.natDegree : ℝ) ^ (m + 1) ≠ 0 := (pow_pos hd_pos _).ne'
      field_simp
    unfold canonicalHeight
    rw [hsum.tsum_eq_zero_add, mul_add, mul_add, ← tsum_mul_left]
    have hterm0 : (f.natDegree : ℝ) * canonicalHeightTerm f x 0 =
        ratHeight (evalQ f x) - (f.natDegree : ℝ) * ratHeight x := by
      unfold canonicalHeightTerm
      simp only [zero_add, pow_one, Function.iterate_one, Function.iterate_zero, id_eq]
      have hd0 : (f.natDegree : ℝ) ≠ 0 := hd_pos.ne'
      field_simp
    rw [hterm0]
    have htsum_eq :
        (∑' m : ℕ, (f.natDegree : ℝ) * canonicalHeightTerm f x (m + 1)) =
          ∑' m : ℕ, canonicalHeightTerm f (evalQ f x) m :=
      tsum_congr hshift
    rw [htsum_eq]
    ring
  · intro x
    have hle := (summable_canonicalHeightTerm hd hCf hbound x).2
    unfold canonicalHeight
    rw [sub_add_cancel_left, abs_neg]
    exact hle

/-! ## Step 3: Explicit Northcott Box & Uniform Canonical Height Floor on `ℚ` -/

/-- Explicit finite Northcott box of all rationals `a / b` with `|a| ≤ B` and `1 ≤ b ≤ B`. -/
def ratBox (B : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ Finset.Icc 1 B).image fun p => (p.1 : ℚ) / (p.2 : ℚ)

lemma mem_ratBox_of_ratHeight_le {B : ℕ} {x : ℚ} (hx : ratHeight x ≤ Real.log (B : ℝ))
    (hB : 1 ≤ B) : x ∈ ratBox B := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax_le : max (x.num.natAbs : ℝ) (x.den : ℝ) ≤ (B : ℝ) :=
    (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (one_le_max_num_den_real x)) hB_pos).mp hx
  have hnum_le : x.num.natAbs ≤ B := by exact_mod_cast le_trans (le_max_left _ _) hmax_le
  have hden_le : x.den ≤ B := by exact_mod_cast le_trans (le_max_right _ _) hmax_le
  unfold ratBox
  refine Finset.mem_image.mpr ⟨(x.num, x.den), ?_, Rat.num_div_den x⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hden_pos : 1 ≤ x.den := x.den_pos
  exact ⟨⟨by omega, by omega⟩, ⟨hden_pos, hden_le⟩⟩

/-- **Theorem 4.7 (Concrete Uniform Northcott Canonical-Height Floor over `ℚ`)**:
For every `f ∈ ℤ[X]` of degree `d ≥ 2`, there exists an explicit `M : ℕ` (depending ONLY on `f`)
such that every wandering rational point `a ∈ ℚ` satisfies
`(d ^ M)⁻¹ ≤ canonicalHeight f a`. -/
theorem canonicalHeight_uniform_floor {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree) :
    ∃ (C₁ : ℝ) (M : ℕ), 0 ≤ C₁ ∧
      (∀ x : ℚ, |ratHeight x - canonicalHeight f x| ≤ C₁) ∧
      (∀ a : ℚ, (∀ i j : ℕ, i < j → (evalQ f)^[i] a ≠ (evalQ f)^[j] a) →
        ((f.natDegree : ℝ) ^ M)⁻¹ ≤ canonicalHeight f a) := by
  obtain ⟨hnonneg, hscale, C₁, hC₁, hdiff⟩ := canonicalHeight_properties hd
  set B : ℕ := max 1 ⌈Real.exp (C₁ + 1)⌉₊
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hbox : ∀ x : ℚ, ratHeight x ≤ C₁ + 1 → x ∈ ratBox B := by
    intro x hx
    have hexp_le : Real.exp (C₁ + 1) ≤ (B : ℝ) := by
      have h1 : Real.exp (C₁ + 1) ≤ (⌈Real.exp (C₁ + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (C₁ + 1)⌉₊ : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    have hlog : C₁ + 1 ≤ Real.log (B : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h1
    exact mem_ratBox_of_ratHeight_le (le_trans hx hlog) hB1
  refine ⟨C₁, (ratBox B).card, hC₁, hdiff, fun a hwand => ?_⟩
  exact effective_northcott_height_floor (evalQ f) hd ratHeight (canonicalHeight f) C₁
    hscale hdiff (ratBox B) hbox (hnonneg a) hwand

end ATGBreakthroughs.Path4
