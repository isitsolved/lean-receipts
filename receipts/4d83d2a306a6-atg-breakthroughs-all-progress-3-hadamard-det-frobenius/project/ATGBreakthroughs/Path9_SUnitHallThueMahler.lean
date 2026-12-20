import ATGBreakthroughs.ATGInputs

/-!
# Path 9: Effective $S$-Unit Equations, Hall's Conjecture, Thue–Mahler, and Asymptotic Fermat

Conditional **100% zero-caveat** formalizations of four flagship classical Diophantine
problems using only `ATGTheoremA` and `ATGTheoremB_Proj`:

1. **Effective Siegel–Mahler $S$-Unit Theorem** over `ℕ` and `ℚ`:
   - `sUnit_nat_effective_bound`, `sUnit_nat_finite`
   - `sUnit_rat_effective_bound`, `sUnit_rat_finite` (`u + v = 1` in `ℤ[S⁻¹]ˣ`)
2. **Effective Generalized & Classical Hall's Conjecture + Mordell Curves** (NO coprimality
   assumption!):
   - `generalized_hall_effective_bound`: for `1/p + 1/q < 1`, `|x^p - y^q| ≥ c · max(|x|^p, |y|^q)^(1 - 1/p - 1/q - δ)` for all `x, y ∈ ℤ` with `x^p ≠ y^q`.
   - `hall_conjecture_effective_bound`: `|x^3 - y^2| ≥ c(δ) · |x|^(1/2 - δ)` for all `x, y ∈ ℤ` with `x^3 ≠ y^2`.
   - `mordell_curve_integral_points_bound`, `mordell_curve_integral_points_finite`: `{ (x, y) ∈ ℤ² | y² = x³ + k }.Finite` with explicit height bound `|x| ≤ C(ε) |k|^(2 + ε)`.
3. **Effective Thue–Mahler & Thue's Equation** for every `ℚ`-squarefree `f ∈ ℤ[X]` of degree `d ≥ 3`:
   - `thue_mahler_effective_bound`, `thue_mahler_finite`
   - `thue_equation_finite`: `{ (a, b) ∈ ℤ² | F(a, b) = m }.Finite` (all `a, b ∈ ℤ`, no coprimality or sign restrictions).
4. **Effective Asymptotic Fermat** (`fermat_effective_no_solutions_above`): explicit closed-form
   cutoff `N₀(K(1/4))` above which `a^n + b^n = c^n` has zero positive coprime solutions.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path9

/-! ## Step 1: Effective $S$-Unit Equations over `ℕ` and `ℚ` (`ATGTheoremA`) -/

/-- A positive natural number is an `S`-unit if all of its prime factors lie in `S`. -/
def IsNatSUnit (S : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n.primeFactors ⊆ S

/-- A nonzero rational number is an `S`-unit if all prime factors of both its reduced
numerator and denominator lie in `S`. -/
def IsRatSUnit (S : Finset ℕ) (q : ℚ) : Prop :=
  q ≠ 0 ∧ q.num.natAbs.primeFactors ⊆ S ∧ q.den.primeFactors ⊆ S

/-- Product of all prime elements of `S`. Always strictly positive. -/
def sUnitProd (S : Finset ℕ) : ℕ :=
  (S.filter Nat.Prime).prod id

lemma sUnitProd_pos (S : Finset ℕ) : 0 < sUnitProd S := by
  unfold sUnitProd
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma radical_le_sUnitProd {S : Finset ℕ} {n : ℕ} (hsub : n.primeFactors ⊆ S) :
    radical n ≤ sUnitProd S := by
  unfold radical sUnitProd
  have hsub' : n.primeFactors ⊆ S.filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
  have hdvd : n.primeFactors.prod id ∣ (S.filter Nat.Prime).prod id :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub'
  exact Nat.le_of_dvd (sUnitProd_pos S) hdvd

lemma radical_pow_le_self (a n : ℕ) (ha : 0 < a) : radical (a ^ n) ≤ a := by
  cases n with
  | zero =>
    simpa [radical] using Nat.succ_le_of_lt ha
  | succ k =>
    have hpf : (a ^ (k + 1)).primeFactors = a.primeFactors :=
      Nat.primeFactors_pow a (Nat.succ_ne_zero k)
    have : radical (a ^ (k + 1)) = radical a := by
      unfold radical
      rw [hpf]
    rw [this]
    exact radical_le_self ha

lemma radical_le_of_dvd {a b : ℕ} (hb : 0 < b) (hdvd : a ∣ b) : radical a ≤ radical b := by
  by_cases ha : a = 0
  · subst ha
    have : b = 0 := zero_dvd_iff.mp hdvd
    omega
  · unfold radical
    have hsub : a.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono hdvd hb.ne'
    have hdiv : a.primeFactors.prod id ∣ b.primeFactors.prod id :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Nat.le_of_dvd (radical_pos b) hdiv

/-- **Theorem 9.1 (Effective Natural $S$-Unit Bound)**:
Conditional **ONLY** on `ATGTheoremA`, every coprime `S`-unit sum `a + b = c` satisfies
`c ≤ K(1) · (∏_{p ∈ S, p prime} p)²`. -/
theorem sUnit_nat_effective_bound (hA : ATGTheoremA) (S : Finset ℕ)
    {a b c : ℕ} (ha : IsNatSUnit S a) (hb : IsNatSUnit S b) (hc : IsNatSUnit S c)
    (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ hA.K 1 * (sUnitProd S : ℝ) ^ 2 := by
  have habc_sub : (a * b * c).primeFactors ⊆ S := by
    have hab_ne : a * b ≠ 0 := Nat.mul_ne_zero ha.1.ne' hb.1.ne'
    rw [Nat.primeFactors_mul hab_ne hc.1.ne', Nat.primeFactors_mul ha.1.ne' hb.1.ne']
    exact Finset.union_subset (Finset.union_subset ha.2 hb.2) hc.2
  have hrad : radical (a * b * c) ≤ sUnitProd S := radical_le_sUnitProd habc_sub
  have habc := hA.bound 1 one_pos a b c ha.1 hb.1 hadd hcop
  have hK : 0 < hA.K 1 := hA.K_pos 1 one_pos
  have hradR : (radical (a * b * c) : ℝ) ≤ (sUnitProd S : ℝ) := by exact_mod_cast hrad
  have hrad_nn : (0 : ℝ) ≤ (radical (a * b * c) : ℝ) := by positivity
  calc
    (c : ℝ) ≤ hA.K 1 * (radical (a * b * c) : ℝ) ^ ((1 : ℝ) + 1) := habc
    _ = hA.K 1 * (radical (a * b * c) : ℝ) ^ (2 : ℝ) := by norm_num
    _ = hA.K 1 * (radical (a * b * c) : ℝ) ^ 2 := by rw [Real.rpow_two]
    _ ≤ hA.K 1 * (sUnitProd S : ℝ) ^ 2 := by
      gcongr

/-- **Corollary 9.2 (Effective Finiteness of Natural $S$-Unit Sums)**:
Conditional **ONLY** on `ATGTheoremA`, the set of coprime `S`-unit triples `(a, b, c)`
with `a + b = c` is finite. -/
theorem sUnit_nat_finite (hA : ATGTheoremA) (S : Finset ℕ) :
    {t : ℕ × ℕ × ℕ | IsNatSUnit S t.1 ∧ IsNatSUnit S t.2.1 ∧ IsNatSUnit S t.2.2 ∧
      t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1}.Finite := by
  let B : ℕ := Nat.ceil (hA.K 1 * (sUnitProd S : ℝ) ^ 2)
  have hsub : {t : ℕ × ℕ × ℕ | IsNatSUnit S t.1 ∧ IsNatSUnit S t.2.1 ∧ IsNatSUnit S t.2.2 ∧
      t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1} ⊆
      (Set.Icc 0 B) ×ˢ ((Set.Icc 0 B) ×ˢ (Set.Icc 0 B)) := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hadd, hcop⟩
    dsimp only at ha hb hc hadd hcop
    have hc_le : (c : ℝ) ≤ hA.K 1 * (sUnitProd S : ℝ) ^ 2 :=
      sUnit_nat_effective_bound hA S ha hb hc hadd hcop
    have hcB : c ≤ B := Nat.cast_le.mp (hc_le.trans (Nat.le_ceil _))
    change (0 ≤ a ∧ a ≤ B) ∧ (0 ≤ b ∧ b ≤ B) ∧ (0 ≤ c ∧ c ≤ B)
    exact ⟨⟨Nat.zero_le a, by omega⟩, ⟨Nat.zero_le b, by omega⟩, ⟨Nat.zero_le c, hcB⟩⟩
  exact ((Set.finite_Icc 0 B).prod ((Set.finite_Icc 0 B).prod (Set.finite_Icc 0 B))).subset hsub

lemma rat_add_eq_one_den_eq {u v : ℚ} (h : u + v = 1) :
    u.den = v.den ∧ u.num + v.num = (u.den : ℤ) := by
  have hv : v = 1 - u := eq_sub_of_add_eq' h
  have hv_rat : (v : ℚ) = ((u.den : ℤ) - u.num : ℤ) / (u.den : ℚ) := by
    rw [hv]
    have hu : (u : ℚ) = (u.num : ℚ) / (u.den : ℚ) := (Rat.num_div_den u).symm
    have hd : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    conv_lhs => rw [hu]
    push_cast
    field_simp [hd]
  have hcross : v.num * (u.den : ℤ) = ((u.den : ℤ) - u.num) * (v.den : ℤ) := by
    have hv' : (v.num : ℚ) / (v.den : ℚ) = ((u.den : ℤ) - u.num : ℤ) / (u.den : ℚ) := by
      rw [Rat.num_div_den, hv_rat]
    have hdu : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have hdv : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
    have hq : (v.num : ℚ) * (u.den : ℚ) = (((u.den : ℤ) - u.num : ℤ) : ℚ) * (v.den : ℚ) := by
      field_simp [hdu, hdv] at hv'
      linarith
    exact_mod_cast hq
  have hdvd1 : (u.den : ℤ) ∣ ((u.den : ℤ) - u.num) * (v.den : ℤ) := ⟨v.num, by linarith⟩
  have hcop_sub : Nat.Coprime ((u.den : ℤ) - u.num).natAbs u.den := by
    have hcop_u : IsCoprime u.num (u.den : ℤ) :=
      (Int.isCoprime_iff_nat_coprime.mpr u.reduced)
    have hcop_s : IsCoprime ((u.den : ℤ) - u.num) (u.den : ℤ) := by
      have : IsCoprime (-u.num) (u.den : ℤ) := hcop_u.neg_left
      simpa [sub_eq_add_neg, add_comm] using this.add_mul_left_left 1
    exact Int.isCoprime_iff_nat_coprime.mp hcop_s
  have hdvd_uv : u.den ∣ v.den := by
    have hdvd_nat : u.den ∣ ((u.den : ℤ) - u.num).natAbs * v.den := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1
      simpa [Int.natAbs_mul] using this
    exact hcop_sub.symm.dvd_of_dvd_mul_left hdvd_nat
  have hdvd2 : (v.den : ℤ) ∣ v.num * (u.den : ℤ) := ⟨(u.den : ℤ) - u.num, by linarith⟩
  have hdvd_vu : v.den ∣ u.den := by
    have hdvd_nat : v.den ∣ v.num.natAbs * u.den := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd2
      simpa [Int.natAbs_mul] using this
    exact v.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hden : u.den = v.den := Nat.dvd_antisymm hdvd_uv hdvd_vu
  have hnum : u.num + v.num = (u.den : ℤ) := by
    rw [← hden] at hcross
    have hdu : (u.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have : v.num = (u.den : ℤ) - u.num := mul_right_cancel₀ hdu hcross
    linarith
  exact ⟨hden, hnum⟩

/-- **Theorem 9.3 (Effective Rational $S$-Unit Bound — Siegel–Mahler over `ℚ`)**:
Conditional **ONLY** on `ATGTheoremA`, every rational `S`-unit solution `u + v = 1`
satisfies `max(|u.num|, |v.num|, u.den, v.den) ≤ K(1) · (∏_{p ∈ S, p prime} p)²`. -/
theorem sUnit_rat_effective_bound (hA : ATGTheoremA) (S : Finset ℕ)
    {u v : ℚ} (hu : IsRatSUnit S u) (hv : IsRatSUnit S v) (hadd : u + v = 1) :
    (max (max u.num.natAbs v.num.natAbs) (max u.den v.den) : ℝ) ≤
      hA.K 1 * (sUnitProd S : ℝ) ^ 2 := by
  obtain ⟨hden_eq, hnum_add⟩ := rat_add_eq_one_den_eq hadd
  have hu_num_ne : u.num ≠ 0 := Rat.num_ne_zero.mpr hu.1
  have hv_num_ne : v.num ≠ 0 := Rat.num_ne_zero.mpr hv.1
  have ha_pos : 0 < u.num.natAbs := Int.natAbs_pos.mpr hu_num_ne
  have hb_pos : 0 < v.num.natAbs := Int.natAbs_pos.mpr hv_num_ne
  have hd_pos : 0 < u.den := u.den_pos
  have haS : IsNatSUnit S u.num.natAbs := ⟨ha_pos, hu.2.1⟩
  have hbS : IsNatSUnit S v.num.natAbs := ⟨hb_pos, hv.2.1⟩
  have hdS : IsNatSUnit S u.den := ⟨hd_pos, hu.2.2⟩
  have hcop_uv : Nat.Coprime u.num.natAbs v.num.natAbs := by
    have h1 : IsCoprime u.num (u.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr u.reduced
    have h2 : IsCoprime u.num ((u.den : ℤ) - u.num) := by
      simpa [sub_eq_add_neg, add_comm] using h1.add_mul_right_right (-1)
    have h3 : (u.den : ℤ) - u.num = v.num := by linarith
    rw [h3] at h2
    exact Int.isCoprime_iff_nat_coprime.mp h2
  have hmax_le : ∀ M : ℕ, max (max u.num.natAbs v.num.natAbs) (max u.den v.den) = M →
      (M : ℝ) ≤ hA.K 1 * (sUnitProd S : ℝ) ^ 2 →
      (max (max u.num.natAbs v.num.natAbs) (max u.den v.den) : ℝ) ≤
        hA.K 1 * (sUnitProd S : ℝ) ^ 2 := by
    intro M hM hle
    exact_mod_cast hM ▸ hle
  rcases lt_or_gt_of_ne hu_num_ne with hu_neg | hu_pos <;>
  rcases lt_or_gt_of_ne hv_num_ne with hv_neg | hv_pos
  · -- Both negative: impossible since u.num + v.num = u.den > 0
    have : (0 : ℤ) < (u.den : ℤ) := Nat.cast_pos.mpr hd_pos
    linarith
  · -- u.num < 0, v.num > 0 ⇒ |u.num| + u.den = |v.num|
    have hsum : u.num.natAbs + u.den = v.num.natAbs := by omega
    have hbd := sUnit_nat_effective_bound hA S haS hdS hbS hsum u.reduced
    have hM : max (max u.num.natAbs v.num.natAbs) (max u.den v.den) = v.num.natAbs := by omega
    exact hmax_le v.num.natAbs hM hbd
  · -- u.num > 0, v.num < 0 ⇒ |v.num| + u.den = |u.num|
    have hsum : v.num.natAbs + u.den = u.num.natAbs := by omega
    have hcop_vd : Nat.Coprime v.num.natAbs u.den := by rw [hden_eq]; exact v.reduced
    have hbd := sUnit_nat_effective_bound hA S hbS hdS haS hsum hcop_vd
    have hM : max (max u.num.natAbs v.num.natAbs) (max u.den v.den) = u.num.natAbs := by omega
    exact hmax_le u.num.natAbs hM hbd
  · -- u.num > 0, v.num > 0 ⇒ |u.num| + |v.num| = u.den
    have hsum : u.num.natAbs + v.num.natAbs = u.den := by omega
    have hbd := sUnit_nat_effective_bound hA S haS hbS hdS hsum hcop_uv
    have hM : max (max u.num.natAbs v.num.natAbs) (max u.den v.den) = u.den := by omega
    exact hmax_le u.den hM hbd

private lemma finite_rat_bounded (B : ℕ) :
    {q : ℚ | q.num.natAbs ≤ B ∧ q.den ≤ B}.Finite := by
  let f : ℚ → ℤ × ℕ := fun q => (q.num, q.den)
  have hinj : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq] at h
    exact Rat.ext h.1 h.2
  have hsub : f '' {q : ℚ | q.num.natAbs ≤ B ∧ q.den ≤ B} ⊆
      (Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Set.Icc 0 B) := by
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    dsimp only [f]
    exact ⟨⟨by omega, by omega⟩, ⟨Nat.zero_le _, h2⟩⟩
  exact Set.Finite.of_finite_image
    (((Set.finite_Icc (-(B : ℤ)) (B : ℤ)).prod (Set.finite_Icc 0 B)).subset hsub)
    hinj.injOn

/-- **Corollary 9.4 (Effective Siegel–Mahler $S$-Unit Theorem over `ℚ`)**:
Conditional **ONLY** on `ATGTheoremA`, for every finite set `S`, the set of rational
`S`-unit solutions `(u, v) ∈ ℚ × ℚ` to `u + v = 1` is finite. -/
theorem sUnit_rat_finite (hA : ATGTheoremA) (S : Finset ℕ) :
    {p : ℚ × ℚ | IsRatSUnit S p.1 ∧ IsRatSUnit S p.2 ∧ p.1 + p.2 = 1}.Finite := by
  let B : ℕ := Nat.ceil (hA.K 1 * (sUnitProd S : ℝ) ^ 2)
  have hsub : {p : ℚ × ℚ | IsRatSUnit S p.1 ∧ IsRatSUnit S p.2 ∧ p.1 + p.2 = 1} ⊆
      {q : ℚ | q.num.natAbs ≤ B ∧ q.den ≤ B} ×ˢ {q : ℚ | q.num.natAbs ≤ B ∧ q.den ≤ B} := by
    rintro ⟨u, v⟩ ⟨hu, hv, hadd⟩
    dsimp only at hu hv hadd
    have hbd := sUnit_rat_effective_bound hA S hu hv hadd
    have hbd' : ((max (max u.num.natAbs v.num.natAbs) (max u.den v.den) : ℕ) : ℝ) ≤ (B : ℝ) := by
      push_cast
      exact hbd.trans (Nat.le_ceil _)
    have hM : max (max u.num.natAbs v.num.natAbs) (max u.den v.den) ≤ B := Nat.cast_le.mp hbd'
    change (u.num.natAbs ≤ B ∧ u.den ≤ B) ∧ (v.num.natAbs ≤ B ∧ v.den ≤ B)
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact ((finite_rat_bounded B).prod (finite_rat_bounded B)).subset hsub

/-! ## Step 2: Effective Generalized & Classical Hall's Conjecture + Mordell Curves (`ATGTheoremA`) -/

/-- **Theorem 9.5 (Effective Generalized Hall's Conjecture — NO Coprimality Assumption)**:
Conditional **ONLY** on `ATGTheoremA`, for any exponents `p, q ≥ 2` with `1/p + 1/q < 1`
and any `δ ∈ (0, 1 - 1/p - 1/q)`, there exists an explicit `c > 0` such that for **ALL**
integers `x, y ∈ ℤ` with `x^p ≠ y^q`,
`c · max(|x|^p, |y|^q)^(1 - 1/p - 1/q - δ) ≤ |x^p - y^q|`. -/
theorem generalized_hall_effective_bound (hA : ATGTheoremA)
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (_hPQ : (1 : ℝ) / p + 1 / q < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1 - 1 / p - 1 / q) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℤ, x ^ p ≠ y ^ q →
        c * (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^
            (1 - 1 / (p : ℝ) - 1 / (q : ℝ) - δ) ≤
          ((x ^ p - y ^ q).natAbs : ℝ) := by
  let K : ℝ := hA.K δ
  have hK : 0 < K := hA.K_pos δ hδ0
  let c : ℝ := min 1 (K ^ (-(1 / (1 + δ))))
  have hc_pos : 0 < c := lt_min one_pos (Real.rpow_pos_of_pos hK _)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_leK : c ≤ K ^ (-(1 / (1 + δ))) := min_le_right _ _
  refine ⟨c, hc_pos, ?_⟩
  intro x y hne
  let α : ℝ := 1 - 1 / (p : ℝ) - 1 / (q : ℝ) - δ
  have hα_le1 : α ≤ 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have : 0 < 1 / (p : ℝ) + 1 / (q : ℝ) := by positivity
    dsimp only [α]
    linarith
  -- Helper when |x^p - y^q| ≥ max(|x|^p, |y|^q) ≥ 1
  have htriv : ∀ (hM1 : (1 : ℝ) ≤ max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)),
      max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q) ≤ ((x ^ p - y ^ q).natAbs : ℝ) →
      c * (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^ α ≤
        ((x ^ p - y ^ q).natAbs : ℝ) := by
    intro hM1 hge
    have hrpow : (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^ α ≤
        (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 hα_le1
    rw [Real.rpow_one] at hrpow
    have hM_nn : (0 : ℝ) ≤ max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q) := by linarith
    calc
      c * (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^ α
          ≤ 1 * (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^ α := by
            gcongr
      _ = (max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q)) ^ α := one_mul _
      _ ≤ max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q) := hrpow
      _ ≤ ((x ^ p - y ^ q).natAbs : ℝ) := hge
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := by
      intro h; subst h
      rw [zero_pow (by omega), zero_pow (by omega)] at hne
      exact hne rfl
    have hy_pos : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0
    have hpow_ge1 : (1 : ℝ) ≤ (y.natAbs : ℝ) ^ q := by
      exact one_le_pow₀ (by exact_mod_cast hy_pos)
    have hmax_eq : max (((0 : ℤ).natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q) = (y.natAbs : ℝ) ^ q := by
      simp [zero_pow (by omega : p ≠ 0)]
    refine htriv (by rw [hmax_eq]; exact hpow_ge1) ?_
    rw [hmax_eq, zero_pow (by omega), zero_sub, Int.natAbs_neg, Int.natAbs_pow]
    push_cast
    exact le_rfl
  by_cases hy0 : y = 0
  · subst hy0
    have hx_pos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
    have hpow_ge1 : (1 : ℝ) ≤ (x.natAbs : ℝ) ^ p := by
      exact one_le_pow₀ (by exact_mod_cast hx_pos)
    have hmax_eq : max ((x.natAbs : ℝ) ^ p) (((0 : ℤ).natAbs : ℝ) ^ q) = (x.natAbs : ℝ) ^ p := by
      simp [zero_pow (by omega : q ≠ 0)]
    refine htriv (by rw [hmax_eq]; exact hpow_ge1) ?_
    rw [hmax_eq, zero_pow (by omega), sub_zero, Int.natAbs_pow]
    push_cast
    exact le_rfl
  -- Main case: x ≠ 0 and y ≠ 0
  set U : ℕ := x.natAbs ^ p
  set V : ℕ := y.natAbs ^ q
  set D : ℕ := (x ^ p - y ^ q).natAbs
  have hU_pos : 0 < U := Nat.pow_pos (Int.natAbs_pos.mpr hx0)
  have hV_pos : 0 < V := Nat.pow_pos (Int.natAbs_pos.mpr hy0)
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hU_eq : (x ^ p).natAbs = U := Int.natAbs_pow x p
  have hV_eq : (y ^ q).natAbs = V := Int.natAbs_pow y q
  have hM_cast : (max U V : ℝ) = max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q) := by
    push_cast [U, V]
    rfl
  have hM_ge1 : (1 : ℝ) ≤ max ((x.natAbs : ℝ) ^ p) ((y.natAbs : ℝ) ^ q) := by
    rw [← hM_cast]
    exact_mod_cast le_trans hU_pos (le_max_left U V)
  -- Split on whether |x^p - y^q| ≥ max(U, V) (handles opposite signs automatically!)
  by_cases hD_big : max U V ≤ D
  · exact htriv hM_ge1 (by rw [← hM_cast]; exact_mod_cast hD_big)
  push Not at hD_big
  -- Since D < max(U, V), x^p and y^q must have the SAME sign, hence |U - V| = D
  have hdiff_eq : (U + D = V ∨ V + D = U) := by
    have hxp_cases : x ^ p = (U : ℤ) ∨ x ^ p = -(U : ℤ) := by
      have := Int.natAbs_eq (x ^ p)
      rw [hU_eq] at this
      exact this
    have hyq_cases : y ^ q = (V : ℤ) ∨ y ^ q = -(V : ℤ) := by
      have := Int.natAbs_eq (y ^ q)
      rw [hV_eq] at this
      exact this
    rcases hxp_cases with hxp | hxp <;> rcases hyq_cases with hyq | hyq
    · have hD' : D = ((U : ℤ) - (V : ℤ)).natAbs := by simp only [D, hxp, hyq]
      omega
    · have hD' : D = U + V := by
        have : x ^ p - y ^ q = ((U + V : ℕ) : ℤ) := by rw [hxp, hyq]; push_cast; ring
        simp only [D, this, Int.natAbs_natCast]
      omega
    · have hD' : D = U + V := by
        have : x ^ p - y ^ q = -((U + V : ℕ) : ℤ) := by rw [hxp, hyq]; push_cast; ring
        simp only [D, this, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    · have hD' : D = ((V : ℤ) - (U : ℤ)).natAbs := by
        have : x ^ p - y ^ q = (V : ℤ) - (U : ℤ) := by rw [hxp, hyq]; ring
        simp only [D, this]
      omega
  -- Factor out g = gcd(U, V)
  set g : ℕ := Nat.gcd U V
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left V hU_pos
  set A : ℕ := U / g
  set B : ℕ := V / g
  set E : ℕ := D / g
  have hU_g : g * A = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U V)
  have hV_g : g * B = V := Nat.mul_div_cancel' (Nat.gcd_dvd_right U V)
  have hg_dvd_D : g ∣ D := by
    rcases hdiff_eq with h1 | h2
    · have : D = V - U := by omega
      rw [this]
      exact Nat.dvd_sub (Nat.gcd_dvd_right U V) (Nat.gcd_dvd_left U V)
    · have : D = U - V := by omega
      rw [this]
      exact Nat.dvd_sub (Nat.gcd_dvd_left U V) (Nat.gcd_dvd_right U V)
  have hD_g : g * E = D := Nat.mul_div_cancel' hg_dvd_D
  have hA_pos : 0 < A := by
    by_contra h0
    have h0' : A = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hU_g
    exact hU_pos.ne' hU_g.symm
  have hB_pos : 0 < B := by
    by_contra h0
    have h0' : B = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hV_g
    exact hV_pos.ne' hV_g.symm
  have hE_pos : 0 < E := by
    by_contra h0
    have h0' : E = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hD_g
    exact hD_pos.ne' hD_g.symm
  have hcop_AB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  -- Apply ATGTheoremA to the coprime triple among (A, B, E)
  have habc_max : (max A B : ℝ) ≤ K * (radical (A * B * E) : ℝ) ^ (1 + δ) := by
    rcases hdiff_eq with h1 | h2
    · have hsum : A + E = B := by
        have : g * (A + E) = g * B := by rw [mul_add, hU_g, hD_g, hV_g, h1]
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      have hcop_AE : Nat.Coprime A E := by
        have := hcop_AB
        rw [← hsum] at this
        exact (Nat.coprime_self_add_right).mp this
      have hbd := hA.bound δ hδ0 A E B hA_pos hE_pos hsum hcop_AE
      have hmul : A * E * B = A * B * E := by ring
      rw [hmul] at hbd
      have hmax : max (A : ℝ) (B : ℝ) = (B : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : A ≤ B))
      rw [hmax]
      exact hbd
    · have hsum : B + E = A := by
        have : g * (B + E) = g * A := by rw [mul_add, hV_g, hD_g, hU_g, h2]
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      have hcop_BE : Nat.Coprime B E := by
        have := hcop_AB.symm
        rw [← hsum] at this
        exact (Nat.coprime_self_add_right).mp this
      have hbd := hA.bound δ hδ0 B E A hB_pos hE_pos hsum hcop_BE
      have hmul : B * E * A = A * B * E := by ring
      rw [hmul] at hbd
      have hmax : max (A : ℝ) (B : ℝ) = (A : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : B ≤ A))
      rw [hmax]
      exact hbd
  -- Bound radical(A * B * E) ≤ |x| * |y| * E
  have hrad_A : radical A ≤ x.natAbs := by
    have hdvd : A ∣ x.natAbs ^ p := ⟨g, by rw [mul_comm]; exact hU_g.symm⟩
    exact (radical_le_of_dvd hU_pos hdvd).trans (radical_pow_le_self x.natAbs p (Int.natAbs_pos.mpr hx0))
  have hrad_B : radical B ≤ y.natAbs := by
    have hdvd : B ∣ y.natAbs ^ q := ⟨g, by rw [mul_comm]; exact hV_g.symm⟩
    exact (radical_le_of_dvd hV_pos hdvd).trans (radical_pow_le_self y.natAbs q (Int.natAbs_pos.mpr hy0))
  have hrad_E : radical E ≤ E := radical_le_self hE_pos
  have hrad_ABE : radical (A * B * E) ≤ x.natAbs * y.natAbs * E := by
    calc
      radical (A * B * E) ≤ radical (A * B) * radical E := radical_mul_le (A * B) E
      _ ≤ (radical A * radical B) * radical E :=
        Nat.mul_le_mul_right _ (radical_mul_le A B)
      _ ≤ x.natAbs * y.natAbs * E :=
        Nat.mul_le_mul (Nat.mul_le_mul hrad_A hrad_B) hrad_E
  -- Multiply by g to recover M = max(U, V) = g * max(A, B), and drop g^(-δ) ≤ 1
  set M : ℝ := (max U V : ℝ)
  have hM_pos : 0 < M := by
    dsimp only [M]
    exact_mod_cast lt_of_lt_of_le hU_pos (le_max_left U V)
  have hM_eq_g : M = (g : ℝ) * (max A B : ℝ) := by
    have hnat : max U V = g * max A B := by
      rw [← hU_g, ← hV_g, ← Nat.mul_max_mul_left]
    dsimp only [M]
    exact_mod_cast hnat
  have hD_eq_g : (D : ℝ) = (g : ℝ) * (E : ℝ) := by exact_mod_cast hD_g.symm
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have h1d_pos : (0 : ℝ) < 1 + δ := by linarith
  have hM_bound : M ≤ K * ((x.natAbs : ℝ) * (y.natAbs : ℝ) * (D : ℝ)) ^ (1 + δ) := by
    have hrad_r : (radical (A * B * E) : ℝ) ≤ (x.natAbs : ℝ) * (y.natAbs : ℝ) * (E : ℝ) := by
      exact_mod_cast hrad_ABE
    have hg_pow_le : (g : ℝ) ≤ (g : ℝ) ^ (1 + δ) := by
      calc
        (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (g : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hg_ge1 (by linarith)
    calc
      M = (g : ℝ) * (max A B : ℝ) := hM_eq_g
      _ ≤ (g : ℝ) * (K * (radical (A * B * E) : ℝ) ^ (1 + δ)) := by gcongr
      _ ≤ (g : ℝ) * (K * ((x.natAbs : ℝ) * (y.natAbs : ℝ) * (E : ℝ)) ^ (1 + δ)) := by gcongr
      _ = K * ((g : ℝ) * ((x.natAbs : ℝ) * (y.natAbs : ℝ) * (E : ℝ)) ^ (1 + δ)) := by ring
      _ ≤ K * ((g : ℝ) ^ (1 + δ) * ((x.natAbs : ℝ) * (y.natAbs : ℝ) * (E : ℝ)) ^ (1 + δ)) := by
        gcongr
      _ = K * ((g : ℝ) * ((x.natAbs : ℝ) * (y.natAbs : ℝ) * (E : ℝ))) ^ (1 + δ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = K * ((x.natAbs : ℝ) * (y.natAbs : ℝ) * (D : ℝ)) ^ (1 + δ) := by
        congr 2; rw [hD_eq_g]; ring
  -- Bound |x| ≤ M^(1/p) and |y| ≤ M^(1/q)
  have hx_le_M : (x.natAbs : ℝ) ≤ M ^ (1 / (p : ℝ)) := by
    have h1 : (x.natAbs : ℝ) ^ (p : ℝ) ≤ M := by
      rw [Real.rpow_natCast]
      dsimp only [M]
      exact_mod_cast le_max_left U V
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : (p : ℝ) ≠ 0),
      Real.rpow_one] at h2
    exact h2
  have hy_le_M : (y.natAbs : ℝ) ≤ M ^ (1 / (q : ℝ)) := by
    have h1 : (y.natAbs : ℝ) ^ (q : ℝ) ≤ M := by
      rw [Real.rpow_natCast]
      dsimp only [M]
      exact_mod_cast le_max_right U V
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : (q : ℝ) ≠ 0),
      Real.rpow_one] at h2
    exact h2
  have hM_bound2 : M ≤ K * (M ^ (1 / (p : ℝ) + 1 / (q : ℝ)) * (D : ℝ)) ^ (1 + δ) := by
    refine hM_bound.trans ?_
    gcongr
    calc
      (x.natAbs : ℝ) * (y.natAbs : ℝ)
          ≤ M ^ (1 / (p : ℝ)) * M ^ (1 / (q : ℝ)) := by gcongr
      _ = M ^ (1 / (p : ℝ) + 1 / (q : ℝ)) := (Real.rpow_add hM_pos _ _).symm
  -- Raise both sides to 1 / (1 + δ)
  have hstep := Real.rpow_le_rpow hM_pos.le hM_bound2 (by positivity : (0 : ℝ) ≤ 1 / (1 + δ))
  rw [Real.mul_rpow hK.le (by positivity),
    ← Real.rpow_mul (by positivity),
    mul_one_div_cancel h1d_pos.ne', Real.rpow_one] at hstep
  -- Rearrange: K^(-1/(1+δ)) * M^(1/(1+δ) - 1/p - 1/q) ≤ D
  have hD_ge : K ^ (-(1 / (1 + δ))) * M ^ (1 / (1 + δ) - (1 / (p : ℝ) + 1 / (q : ℝ))) ≤ (D : ℝ) := by
    have hKinv_pos : 0 < K ^ (-(1 / (1 + δ))) := Real.rpow_pos_of_pos hK _
    have hMpq_pos : 0 < M ^ (1 / (p : ℝ) + 1 / (q : ℝ)) := Real.rpow_pos_of_pos hM_pos _
    have hmul := mul_le_mul_of_nonneg_left hstep hKinv_pos.le
    rw [← mul_assoc, ← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    rw [Real.rpow_sub hM_pos]
    calc
      K ^ (-(1 / (1 + δ))) * (M ^ (1 / (1 + δ)) / M ^ (1 / (p : ℝ) + 1 / (q : ℝ)))
          = (K ^ (-(1 / (1 + δ))) * M ^ (1 / (1 + δ))) / M ^ (1 / (p : ℝ) + 1 / (q : ℝ)) := by ring
      _ ≤ (M ^ (1 / (p : ℝ) + 1 / (q : ℝ)) * (D : ℝ)) / M ^ (1 / (p : ℝ) + 1 / (q : ℝ)) := by
          gcongr
      _ = (D : ℝ) := mul_div_cancel_left₀ (D : ℝ) hMpq_pos.ne'
  -- Since 1 / (1 + δ) ≥ 1 - δ and M ≥ 1, M^α ≤ M^(1/(1+δ) - 1/p - 1/q)
  have hexp_le : α ≤ 1 / (1 + δ) - (1 / (p : ℝ) + 1 / (q : ℝ)) := by
    have hinv : 1 - δ ≤ 1 / (1 + δ) := by
      rw [le_div_iff₀ h1d_pos]
      nlinarith
    dsimp only [α]
    linarith
  have hM_ge1' : (1 : ℝ) ≤ M := by rwa [hM_cast]
  have hrpow_le : M ^ α ≤ M ^ (1 / (1 + δ) - (1 / (p : ℝ) + 1 / (q : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1' hexp_le
  rw [← hM_cast]
  calc
    c * M ^ α ≤ K ^ (-(1 / (1 + δ))) * M ^ α := by gcongr
    _ ≤ K ^ (-(1 / (1 + δ))) * M ^ (1 / (1 + δ) - (1 / (p : ℝ) + 1 / (q : ℝ))) := by
      gcongr
    _ ≤ (D : ℝ) := hD_ge

/-- **Theorem 9.6 (Effective Hall's Conjecture — `|x³ - y²| ≥ c(δ) · |x|^(1/2 - δ)`)**:
Conditional **ONLY** on `ATGTheoremA`, for every `δ ∈ (0, 1/2)`, there exists an explicit
`c > 0` such that for **ALL** integers `x, y ∈ ℤ` with `x³ ≠ y²` (no coprimality needed!),
`c · |x|^(1/2 - δ) ≤ |x³ - y²|`. -/
theorem hall_conjecture_effective_bound (hA : ATGTheoremA)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
        c * (x.natAbs : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ ((x ^ 3 - y ^ 2).natAbs : ℝ) := by
  have h32 : (1 : ℝ) / (3 : ℕ) + 1 / (2 : ℕ) < 1 := by norm_num
  have hδ'0 : 0 < δ / 3 := by linarith
  have hδ'1 : δ / 3 < 1 - 1 / (3 : ℕ) - 1 / (2 : ℕ) := by norm_num; linarith
  obtain ⟨c, hc_pos, hbd⟩ :=
    generalized_hall_effective_bound hA (p := 3) (q := 2) (by omega) (by omega) h32 hδ'0 hδ'1
  refine ⟨c, hc_pos, fun x y hne => ?_⟩
  have h1 := hbd x y hne
  have hexp_eq : (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) - δ / 3 = (1 / 2 - δ) / 3 := by
    norm_num; ring
  rw [hexp_eq] at h1
  have hexp_nn : 0 ≤ (1 / 2 - δ) / 3 := by linarith
  have hx_le : ((x.natAbs : ℝ) ^ 3) ^ ((1 / 2 - δ) / 3) ≤
      (max ((x.natAbs : ℝ) ^ 3) ((y.natAbs : ℝ) ^ 2)) ^ ((1 / 2 - δ) / 3) :=
    Real.rpow_le_rpow (by positivity) (le_max_left _ _) hexp_nn
  have hx_simp : ((x.natAbs : ℝ) ^ 3) ^ ((1 / 2 - δ) / 3) = (x.natAbs : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
    rw [← Real.rpow_natCast (x.natAbs : ℝ) 3, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num; ring
  rw [hx_simp] at hx_le
  calc
    c * (x.natAbs : ℝ) ^ ((1 : ℝ) / 2 - δ)
        ≤ c * (max ((x.natAbs : ℝ) ^ 3) ((y.natAbs : ℝ) ^ 2)) ^ ((1 / 2 - δ) / 3) := by gcongr
    _ ≤ ((x ^ 3 - y ^ 2).natAbs : ℝ) := h1

/-- **Theorem 9.7 (Effective Mordell Curve Integral Point Bound `y² = x³ + k`)**:
Conditional **ONLY** on `ATGTheoremA`, for every `ε > 0`, there exists an explicit `C > 0`
such that for **ALL** nonzero `k ∈ ℤ` and **ALL** integral points `y² = x³ + k`,
`|x| ≤ C · |k|^(2 + ε)`. -/
theorem mordell_curve_integral_points_bound (hA : ATGTheoremA) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k x y : ℤ), k ≠ 0 → y ^ 2 = x ^ 3 + k →
        (x.natAbs : ℝ) ≤ C * (k.natAbs : ℝ) ^ (2 + ε) := by
  let δ : ℝ := ε / (2 * (2 + ε))
  have h2e : 0 < 2 + ε := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hα_eq : (1 : ℝ) / 2 - δ = 1 / (2 + ε) := by
    dsimp only [δ]
    field_simp [h2e.ne']
    ring
  obtain ⟨c, hc_pos, hhall⟩ := hall_conjecture_effective_bound hA hδ0 hδ1
  refine ⟨c ^ (-(2 + ε)), Real.rpow_pos_of_pos hc_pos _, fun k x y hk heq => ?_⟩
  have hne : x ^ 3 ≠ y ^ 2 := by intro h; apply hk; linarith
  have h1 := hhall x y hne
  rw [hα_eq] at h1
  have hdiff : (x ^ 3 - y ^ 2).natAbs = k.natAbs := by
    have : x ^ 3 - y ^ 2 = -k := by linarith
    rw [this, Int.natAbs_neg]
  rw [hdiff] at h1
  have hstep := Real.rpow_le_rpow (by positivity) h1 h2e.le
  rw [Real.mul_rpow hc_pos.le (by positivity),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel h2e.ne', Real.rpow_one] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos hc_pos (-(2 + ε))).le
  rw [← mul_assoc, ← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-- **Corollary 9.8 (Effective Finiteness of Integral Points on Mordell Curves `y² = x³ + k`)**:
Conditional **ONLY** on `ATGTheoremA`, for every `k ∈ ℤ \ {0}`, the set of integral points
`{(x, y) ∈ ℤ × ℤ | y² = x³ + k}` is finite. -/
theorem mordell_curve_integral_points_finite (hA : ATGTheoremA) {k : ℤ} (hk : k ≠ 0) :
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + k}.Finite := by
  obtain ⟨C, _, hbd⟩ := mordell_curve_integral_points_bound hA (ε := 1) one_pos
  let BX : ℕ := Nat.ceil (C * (k.natAbs : ℝ) ^ (3 : ℝ))
  let BY : ℕ := BX ^ 3 + k.natAbs
  have hsub : {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + k} ⊆
      (Set.Icc (-(BX : ℤ)) (BX : ℤ)) ×ˢ (Set.Icc (-(BY : ℤ)) (BY : ℤ)) := by
    rintro ⟨x, y⟩ heq
    change y ^ 2 = x ^ 3 + k at heq
    have hxR : (x.natAbs : ℝ) ≤ C * (k.natAbs : ℝ) ^ (3 : ℝ) := by
      have := hbd k x y hk heq
      rw [show (2 : ℝ) + 1 = 3 by norm_num] at this
      exact this
    have hxB : x.natAbs ≤ BX := Nat.cast_le.mp (hxR.trans (Nat.le_ceil _))
    have hy2 : y.natAbs ^ 2 ≤ BY := by
      have hy_eq : (y ^ 2).natAbs = (x ^ 3 + k).natAbs := congrArg Int.natAbs heq
      rw [Int.natAbs_pow] at hy_eq
      have htri : (x ^ 3 + k).natAbs ≤ x.natAbs ^ 3 + k.natAbs := by
        rw [← Int.natAbs_pow]
        exact Int.natAbs_add_le (x ^ 3) k
      have hpow : x.natAbs ^ 3 ≤ BX ^ 3 := Nat.pow_le_pow_left hxB 3
      dsimp only [BY]
      omega
    have hyB : y.natAbs ≤ BY := by
      have : y.natAbs ≤ y.natAbs ^ 2 := by nlinarith
      omega
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact ((Set.finite_Icc (-(BX : ℤ)) (BX : ℤ)).prod
    (Set.finite_Icc (-(BY : ℤ)) (BY : ℤ))).subset hsub

/-! ## Step 3: Effective Thue–Mahler & Effective Thue's Equation (`ATGTheoremB_Proj`) -/

/-- **Theorem 9.9 (Effective Thue–Mahler Height Bound)**:
Conditional **ONLY** on `ATGTheoremB_Proj`, for every `ℚ`-squarefree `f ∈ ℤ[X]` of degree
`d ≥ 3` and every finite set `S`, all coprime pairs `(a, b) ∈ ℤ × ℕ` (`b ≥ 1`) whose
homogenized binary form value `F(a, b)` is a nonzero `S`-unit satisfy an explicit uniform
height bound `max(|a|, b) ≤ exp(2 · (log(sUnitProd S) + C(d, 1/2) · (1 + h(f))))`. -/
theorem thue_mahler_effective_bound (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} (hd : 3 ≤ f.natDegree)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (S : Finset ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (a : ℤ) (b : ℕ), 1 ≤ b → Nat.Coprime a.natAbs b →
        evalHomog f a (b : ℤ) ≠ 0 →
        (evalHomog f a (b : ℤ)).natAbs.primeFactors ⊆ S →
        max (a.natAbs : ℝ) (b : ℝ) ≤ M := by
  let B0 : ℝ := Real.log (sUnitProd S : ℝ) + hB.C f.natDegree (1 / 2) * (1 + polyCoeffHeight f)
  refine ⟨Real.exp (2 * max 0 B0), Real.exp_pos _, ?_⟩
  intro a b hb hcop hne hS
  have h1 := hB.bound f.natDegree (by omega) (1 / 2) (by norm_num) f rfl hsq a b hb hcop hne
  set M : ℝ := max (a.natAbs : ℝ) (b : ℝ)
  have hM_ge1 : (1 : ℝ) ≤ M := le_trans (by exact_mod_cast hb) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  have hrad_F : radical (evalHomog f a (b : ℤ)).natAbs ≤ sUnitProd S :=
    radical_le_sUnitProd hS
  have hrad_b : radical b ≤ b := radical_le_self (by omega)
  have hrad_prod : (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ) ≤
      M * (sUnitProd S : ℝ) := by
    have hnat : radical (b * (evalHomog f a (b : ℤ)).natAbs) ≤ b * sUnitProd S :=
      (radical_mul_le b _).trans (Nat.mul_le_mul hrad_b hrad_F)
    calc
      (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ)
          ≤ (b : ℝ) * (sUnitProd S : ℝ) := by exact_mod_cast hnat
      _ ≤ M * (sUnitProd S : ℝ) := by
        gcongr
        exact le_max_right _ _
  have hrad_pos : (0 : ℝ) < (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ) := by
    exact_mod_cast radical_pos _
  have hsP_pos : (0 : ℝ) < (sUnitProd S : ℝ) := by exact_mod_cast sUnitProd_pos S
  have hlog_rad : Real.log (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ) ≤
      Real.log M + Real.log (sUnitProd S : ℝ) := by
    calc
      Real.log (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ)
          ≤ Real.log (M * (sUnitProd S : ℝ)) := Real.log_le_log hrad_pos hrad_prod
      _ = Real.log M + Real.log (sUnitProd S : ℝ) := Real.log_mul hM_pos.ne' hsP_pos.ne'
  have hd_real : (3 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hd
  have hcoeff : (1 : ℝ) / 2 ≤ (f.natDegree : ℝ) - 1 - 1 / 2 - 1 := by linarith
  have hlogM_bound : Real.log M ≤ 2 * max 0 B0 := by
    have hlin : ((f.natDegree : ℝ) - 1 - 1 / 2 - 1) * Real.log M ≤ B0 := by
      dsimp only [B0]
      linarith
    have hhalf : (1 / 2 : ℝ) * Real.log M ≤ B0 :=
      (mul_le_mul_of_nonneg_right hcoeff hlogM_nn).trans hlin
    have : B0 ≤ max 0 B0 := le_max_right 0 B0
    linarith
  calc
    M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
    _ ≤ Real.exp (2 * max 0 B0) := Real.exp_le_exp.mpr hlogM_bound

/-- **Corollary 9.10 (Effective Thue–Mahler Finiteness Theorem)**:
Conditional **ONLY** on `ATGTheoremB_Proj`, for every `ℚ`-squarefree `f ∈ ℤ[X]` of degree
`d ≥ 3` and every finite set `S`, the set of coprime Thue–Mahler solutions
`(a, b) ∈ ℤ × ℕ` (`b ≥ 1`, `F(a, b)` a nonzero `S`-unit) is finite. -/
theorem thue_mahler_finite (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} (hd : 3 ≤ f.natDegree)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (S : Finset ℕ) :
    {p : ℤ × ℕ | 1 ≤ p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
      evalHomog f p.1 (p.2 : ℤ) ≠ 0 ∧
      (evalHomog f p.1 (p.2 : ℤ)).natAbs.primeFactors ⊆ S}.Finite := by
  obtain ⟨M, _, hbd⟩ := thue_mahler_effective_bound hB hd hsq S
  let B : ℕ := Nat.ceil M
  have hsub : {p : ℤ × ℕ | 1 ≤ p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
      evalHomog f p.1 (p.2 : ℤ) ≠ 0 ∧
      (evalHomog f p.1 (p.2 : ℤ)).natAbs.primeFactors ⊆ S} ⊆
      (Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Set.Icc 0 B) := by
    rintro ⟨a, b⟩ ⟨hb, hcop, hne, hS⟩
    have h1 := hbd a b hb hcop hne hS
    have haB : a.natAbs ≤ B := by
      exact_mod_cast le_trans ((le_max_left _ _).trans h1) (Nat.le_ceil M)
    have hbB : b ≤ B := by
      exact_mod_cast le_trans ((le_max_right _ _).trans h1) (Nat.le_ceil M)
    exact ⟨⟨by omega, by omega⟩, ⟨Nat.zero_le _, hbB⟩⟩
  exact ((Set.finite_Icc (-(B : ℤ)) (B : ℤ)).prod (Set.finite_Icc 0 B)).subset hsub

lemma evalHomog_mul_scale (f : Polynomial ℤ) (c a b : ℤ) :
    evalHomog f (c * a) (c * b) = c ^ f.natDegree * evalHomog f a b := by
  unfold evalHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  have hexp : c ^ i * c ^ (f.natDegree - i) = c ^ f.natDegree := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  calc
    f.coeff i * (c ^ i * a ^ i) * (c ^ (f.natDegree - i) * b ^ (f.natDegree - i))
        = (c ^ i * c ^ (f.natDegree - i)) * (f.coeff i * a ^ i * b ^ (f.natDegree - i)) := by ring
    _ = c ^ f.natDegree * (f.coeff i * a ^ i * b ^ (f.natDegree - i)) := by rw [hexp]

lemma evalHomog_zero_right (f : Polynomial ℤ) (a : ℤ) :
    evalHomog f a 0 = f.leadingCoeff * a ^ f.natDegree := by
  unfold evalHomog
  rw [Finset.sum_eq_single f.natDegree]
  · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
  · intro i hi hne
    have hi_lt : i < f.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hsub : f.natDegree - i ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- **Theorem 9.11 (Effective Thue's Equation — ALL Integer Solutions `(a, b) ∈ ℤ × ℤ`)**:
Conditional **ONLY** on `ATGTheoremB_Proj`, for every `ℚ`-squarefree `f ∈ ℤ[X]` of degree
`d ≥ 3` and every nonzero integer `m ≠ 0`, the set of **all** integer solutions
`{(a, b) ∈ ℤ × ℤ | evalHomog f a b = m}` (no coprimality or sign restriction!) is finite. -/
theorem thue_equation_finite (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} (hd : 3 ≤ f.natDegree)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    {m : ℤ} (hm : m ≠ 0) :
    {p : ℤ × ℤ | evalHomog f p.1 p.2 = m}.Finite := by
  obtain ⟨M, _, hbd⟩ := thue_mahler_effective_bound hB hd hsq m.natAbs.primeFactors
  let B0 : ℕ := Nat.ceil M
  let B : ℕ := max m.natAbs (m.natAbs * B0)
  have hsub : {p : ℤ × ℤ | evalHomog f p.1 p.2 = m} ⊆
      (Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Set.Icc (-(B : ℤ)) (B : ℤ)) := by
    rintro ⟨a, b⟩ heq
    change evalHomog f a b = m at heq
    by_cases hb0 : b = 0
    · subst hb0
      rw [evalHomog_zero_right] at heq
      have hlc_ne : f.leadingCoeff ≠ 0 := by
        intro h
        have hf0 : f = 0 := Polynomial.leadingCoeff_eq_zero.mp h
        rw [hf0] at hd
        simp at hd
      have hlc_pos : 1 ≤ f.leadingCoeff.natAbs := Int.natAbs_pos.mpr hlc_ne
      have habs : f.leadingCoeff.natAbs * a.natAbs ^ f.natDegree = m.natAbs := by
        have := congrArg Int.natAbs heq
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have ha_pow_le : a.natAbs ^ f.natDegree ≤ m.natAbs := by
        calc
          a.natAbs ^ f.natDegree = 1 * a.natAbs ^ f.natDegree := (one_mul _).symm
          _ ≤ f.leadingCoeff.natAbs * a.natAbs ^ f.natDegree :=
            Nat.mul_le_mul_right _ hlc_pos
          _ = m.natAbs := habs
      have ha_le : a.natAbs ≤ m.natAbs :=
        le_trans (Nat.le_self_pow (by omega : f.natDegree ≠ 0) a.natAbs) ha_pow_le
      have haB : a.natAbs ≤ B := le_trans ha_le (le_max_left _ _)
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · -- b ≠ 0: normalize sign so b₁ > 0, then divide by g = gcd(|a₁|, b₁)
      set a₁ : ℤ := if 0 < b then a else -a
      set b₁ : ℕ := b.natAbs
      have hb₁_pos : 1 ≤ b₁ := Int.natAbs_pos.mpr hb0
      have ha₁_abs : a₁.natAbs = a.natAbs := by
        dsimp only [a₁]
        split_ifs <;> simp
      have hval₁ : (evalHomog f a₁ (b₁ : ℤ)).natAbs = m.natAbs := by
        by_cases hbp : 0 < b
        · have hb_eq : (b₁ : ℤ) = b := Int.natAbs_of_nonneg hbp.le
          simp only [a₁, hbp, ↓reduceIte, hb_eq, heq]
        · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb0
          have hb_eq : (b₁ : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hbn.le
          have hscale : evalHomog f (-a) (-b) = (-1) ^ f.natDegree * evalHomog f a b := by
            simpa [neg_one_mul] using evalHomog_mul_scale f (-1) a b
          simp only [a₁, hbp, ↓reduceIte, hb_eq, hscale, heq, Int.natAbs_mul, Int.natAbs_pow]
          simp
      set g : ℕ := Nat.gcd a₁.natAbs b₁
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb₁_pos
      have hg_dvd_a : (g : ℤ) ∣ a₁ :=
        Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left a₁.natAbs b₁)
      set a' : ℤ := a₁ / (g : ℤ)
      set b' : ℕ := b₁ / g
      have ha₁_eq : (g : ℤ) * a' = a₁ := Int.mul_ediv_cancel' hg_dvd_a
      have hb₁_eq : g * b' = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁.natAbs b₁)
      have ha'_abs : a'.natAbs = a₁.natAbs / g := by
        have h1 : g * a'.natAbs = a₁.natAbs := by
          have := congrArg Int.natAbs ha₁_eq
          simpa [Int.natAbs_mul] using this
        exact (Nat.div_eq_of_eq_mul_right hg_pos h1.symm).symm
      have hb'_pos : 1 ≤ b' := by
        by_contra h0
        have h0' : b' = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [h0', mul_zero] at hb₁_eq
        exact (by omega : b₁ ≠ 0) hb₁_eq.symm
      have hcop' : Nat.Coprime a'.natAbs b' := by
        rw [ha'_abs]
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      have hhom : evalHomog f a₁ (b₁ : ℤ) =
          (g : ℤ) ^ f.natDegree * evalHomog f a' (b' : ℤ) := by
        have hb₁Z : (b₁ : ℤ) = (g : ℤ) * (b' : ℤ) := by exact_mod_cast hb₁_eq.symm
        conv_lhs => rw [← ha₁_eq, hb₁Z]
        exact evalHomog_mul_scale f (g : ℤ) a' (b' : ℤ)
      have habs_hom : g ^ f.natDegree * (evalHomog f a' (b' : ℤ)).natAbs = m.natAbs := by
        have := congrArg Int.natAbs hhom
        rw [hval₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
        exact this.symm
      have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
      have hne' : evalHomog f a' (b' : ℤ) ≠ 0 := by
        intro h0
        rw [h0, Int.natAbs_zero, mul_zero] at habs_hom
        omega
      have hdvd_m : (evalHomog f a' (b' : ℤ)).natAbs ∣ m.natAbs :=
        ⟨g ^ f.natDegree, by rw [mul_comm]; exact habs_hom.symm⟩
      have hS' : (evalHomog f a' (b' : ℤ)).natAbs.primeFactors ⊆ m.natAbs.primeFactors :=
        Nat.primeFactors_mono hdvd_m hm_pos.ne'
      have hg_le : g ≤ m.natAbs := by
        have hdvd_g : g ^ f.natDegree ∣ m.natAbs := ⟨_, habs_hom.symm⟩
        exact le_trans (Nat.le_self_pow (by omega : f.natDegree ≠ 0) g)
          (Nat.le_of_dvd hm_pos hdvd_g)
      have hbd' := hbd a' b' hb'_pos hcop' hne' hS'
      have ha'_le : a'.natAbs ≤ B0 := by
        exact_mod_cast le_trans ((le_max_left _ _).trans hbd') (Nat.le_ceil M)
      have hb'_le : b' ≤ B0 := by
        exact_mod_cast le_trans ((le_max_right _ _).trans hbd') (Nat.le_ceil M)
      have ha_le : a.natAbs ≤ B := by
        have h1 : a.natAbs = g * a'.natAbs := by
          rw [← ha₁_abs, ← ha₁_eq, Int.natAbs_mul, Int.natAbs_natCast]
        calc
          a.natAbs = g * a'.natAbs := h1
          _ ≤ m.natAbs * B0 := Nat.mul_le_mul hg_le ha'_le
          _ ≤ B := le_max_right _ _
      have hb_le : b.natAbs ≤ B := by
        calc
          b.natAbs = g * b' := hb₁_eq.symm
          _ ≤ m.natAbs * B0 := Nat.mul_le_mul hg_le hb'_le
          _ ≤ B := le_max_right _ _
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact ((Set.finite_Icc (-(B : ℤ)) (B : ℤ)).prod
    (Set.finite_Icc (-(B : ℤ)) (B : ℤ))).subset hsub

/-! ## Step 4: Effective Asymptotic Fermat (`ATGTheoremA`) -/

/-- **Theorem 9.12 (Effective Asymptotic Fermat's Last Theorem with Explicit Closed-Form Cutoff)**:
Conditional **ONLY** on `ATGTheoremA`, for every exponent
`n > ⌈log(max(1, K(1/4))) / log 2⌉₊ + 4`, there are **ZERO** positive coprime integer
solutions to `a^n + b^n = c^n`. -/
theorem fermat_effective_no_solutions_above (hA : ATGTheoremA) :
    ∀ n : ℕ, Nat.ceil (Real.log (max 1 (hA.K (1 / 4))) / Real.log 2) + 4 < n →
      ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a ^ n + b ^ n ≠ c ^ n := by
  intro n hn a b c ha hb hcop heq
  have hn4 : 4 < n := by omega
  have hc_ge2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ 1 := by omega
    have hcn : c ^ n ≤ 1 := (Nat.pow_le_pow_left hc1 n).trans (by simp)
    have han : 1 ≤ a ^ n := Nat.one_le_pow n a ha
    have hbn : 1 ≤ b ^ n := Nat.one_le_pow n b hb
    omega
  have ha_le_c : a ≤ c := by
    by_contra hlt
    have hca : c < a := by omega
    have : c ^ n < a ^ n := Nat.pow_lt_pow_left hca (by omega)
    omega
  have hb_le_c : b ≤ c := by
    by_contra hlt
    have hcb : c < b := by omega
    have : c ^ n < b ^ n := Nat.pow_lt_pow_left hcb (by omega)
    omega
  have hcop_pow : Nat.Coprime (a ^ n) (b ^ n) := hcop.pow n n
  have habc := hA.bound (1 / 4) (by norm_num) (a ^ n) (b ^ n) (c ^ n)
    (Nat.pow_pos ha) (Nat.pow_pos hb) heq hcop_pow
  have hrad_le : radical (a ^ n * b ^ n * c ^ n) ≤ c ^ 3 := by
    have h1 : radical (a ^ n * b ^ n * c ^ n) ≤
        radical (a ^ n) * radical (b ^ n) * radical (c ^ n) :=
      (radical_mul_le _ _).trans (Nat.mul_le_mul_right _ (radical_mul_le _ _))
    have h2 : radical (a ^ n) ≤ a := radical_pow_le_self a n ha
    have h3 : radical (b ^ n) ≤ b := radical_pow_le_self b n hb
    have h4 : radical (c ^ n) ≤ c := radical_pow_le_self c n (by omega)
    calc
      radical (a ^ n * b ^ n * c ^ n)
          ≤ a * b * c := h1.trans (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4)
      _ ≤ c * c * c := Nat.mul_le_mul (Nat.mul_le_mul ha_le_c hb_le_c) le_rfl
      _ = c ^ 3 := by ring
  set K : ℝ := max 1 (hA.K (1 / 4))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK_ge1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_ge2R : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge2
  have hcn_le : (c : ℝ) ^ (n : ℝ) ≤ K * (c : ℝ) ^ ((15 : ℝ) / 4) := by
    have h1 : ((c ^ n : ℕ) : ℝ) ≤ hA.K (1 / 4) * (radical (a ^ n * b ^ n * c ^ n) : ℝ) ^ (1 + 1 / 4 : ℝ) := habc
    have hradR : (radical (a ^ n * b ^ n * c ^ n) : ℝ) ≤ (c : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hrad_le
    calc
      (c : ℝ) ^ (n : ℝ) = ((c ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ hA.K (1 / 4) * (radical (a ^ n * b ^ n * c ^ n) : ℝ) ^ (1 + 1 / 4 : ℝ) := h1
      _ ≤ K * ((c : ℝ) ^ (3 : ℝ)) ^ (1 + 1 / 4 : ℝ) := by
        have hK_le : hA.K (1 / 4) ≤ K := le_max_right _ _
        have hK0 : 0 < hA.K (1 / 4) := hA.K_pos (1 / 4) (by norm_num)
        gcongr
      _ = K * (c : ℝ) ^ ((15 : ℝ) / 4) := by
        rw [← Real.rpow_mul hc_pos.le]
        congr 2; norm_num
  have h2pow : (2 : ℝ) ^ ((n : ℝ) - 4) ≤ K := by
    have h1 : (c : ℝ) ^ ((n : ℝ) - 4) ≤ (c : ℝ) ^ ((n : ℝ) - 15 / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (c : ℝ) ^ ((n : ℝ) - 15 / 4) ≤ K := by
      rw [Real.rpow_sub hc_pos, div_le_iff₀ (Real.rpow_pos_of_pos hc_pos _)]
      exact hcn_le
    have h3 : (2 : ℝ) ^ ((n : ℝ) - 4) ≤ (c : ℝ) ^ ((n : ℝ) - 4) :=
      Real.rpow_le_rpow (by norm_num) hc_ge2R (by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
        linarith)
    exact (h3.trans h1).trans h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_step : ((n : ℝ) - 4) * Real.log 2 ≤ Real.log K := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at this
  have hn_le : (n : ℝ) - 4 ≤ Real.log K / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog_step
  have hceil : Real.log K / Real.log 2 ≤
      (Nat.ceil (Real.log K / Real.log 2) : ℝ) := Nat.le_ceil _
  have hn_gt : (Nat.ceil (Real.log K / Real.log 2) : ℝ) + 4 < (n : ℝ) := by
    exact_mod_cast hn
  linarith

end ATGBreakthroughs.Path9
