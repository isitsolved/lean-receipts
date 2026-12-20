import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 1: Power-Saving Quantitative Squarefree Values of Arbitrary-Degree
Irreducible Polynomials (Integers and Primes)

Complete Lean 4 formalization of Path 1:
1. Shift coprimality & squarefreeness of `G_h(x) = f(x) · f(x + h)` over `ℚ`.
2. Linear binomial coefficient-height bound `polyCoeffHeight (pairPoly f h) ≤ d · log h + C(f)`.
3. Pigeonhole close-pair extraction on `[L, X]`.
4. Range-3 power-saving theorem (`largeSqDivSet_power_saving`) conditional on `ATGTheoremB_Affine`.
5. Range-1 (ERH Möbius sieve error bound), Range-2 (medium prime-square count),
   and master power-saving assembly (`power_saving_assembly`).
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path1

/-- Shifted polynomial `f(X + h)`. -/
noncomputable def shiftPoly (f : Polynomial ℤ) (h : ℕ) : Polynomial ℤ :=
  f.comp (X + C (h : ℤ))

/-- Shifted product polynomial `G_h(X) = f(X) · f(X + h)`. -/
noncomputable def pairPoly (f : Polynomial ℤ) (h : ℕ) : Polynomial ℤ :=
  f * shiftPoly f h

open Classical in
/-- Integers `1 ≤ n ≤ X` for which `f(n)` is divisible by `q²` for some prime `q > X^{1 - δ}`. -/
noncomputable def largeSqDivSet (f : Polynomial ℤ) (X : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun n =>
    ∃ q : ℕ, q.Prime ∧ (X : ℝ) ^ (1 - δ) < (q : ℝ) ∧ q ^ 2 ∣ (f.eval (n : ℤ)).natAbs

open Classical in
/-- Primes `p ≤ X` for which `f(p)` is divisible by `q²` for some prime `q > X^{1 - δ}`. -/
noncomputable def largeSqDivPrimeSet (f : Polynomial ℤ) (X : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 2 X).filter fun p =>
    p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (X : ℝ) ^ (1 - δ) < (q : ℝ) ∧ q ^ 2 ∣ (f.eval (p : ℤ)).natAbs

/-! ## Step 1: Exact Binomial Coefficients of `(X + C c)^n` and Shift Coprimality -/

lemma coeff_X_add_C_pow_eq {R : Type*} [CommRing R] (c : R) (n k : ℕ) :
    ((X + C c) ^ n).coeff k = if k ≤ n then c ^ (n - k) * (n.choose k : R) else 0 := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, coeff_one]
    cases k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_C]
    cases k with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one]
      rw [coeff_mul_X_zero, zero_add, ih 0]
      simp [pow_succ]
    | succ k =>
      rw [coeff_mul_X, ih k, ih (k + 1)]
      by_cases hk : k + 1 ≤ n
      · have hk' : k ≤ n := Nat.le_of_succ_le hk
        have hk'' : k + 1 ≤ n + 1 := Nat.le_succ_of_le hk
        simp only [hk, hk', hk'', ↓reduceIte]
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub' : n + 1 - (k + 1) = n - k := by omega
        rw [hsub', Nat.choose_succ_succ, Nat.cast_add, mul_add, hsub, pow_succ]
        ring
      · by_cases hkeq : k = n
        · subst hkeq
          have h1 : ¬ (k + 1 ≤ k) := by omega
          simp [h1]
        · have h1 : ¬ (k ≤ n) := by omega
          have h2 : ¬ (k + 1 ≤ n + 1) := by omega
          simp [hk, h1, h2]

lemma shiftPoly_natDegree (f : Polynomial ℤ) (h : ℕ) :
    (shiftPoly f h).natDegree = f.natDegree := by
  unfold shiftPoly
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

lemma shiftPoly_ne_zero {f : Polynomial ℤ} (hf : f ≠ 0) (h : ℕ) :
    shiftPoly f h ≠ 0 := by
  unfold shiftPoly
  intro h0
  have hcomp : (f.comp (X + C (h : ℤ))).comp (X - C (h : ℤ)) = 0 := by
    rw [h0, zero_comp]
  rw [comp_assoc] at hcomp
  have hid : (X + C (h : ℤ)).comp (X - C (h : ℤ)) = X := by
    simp [add_comp, X_comp]
  rw [hid, comp_X] at hcomp
  exact hf hcomp

lemma pairPoly_natDegree {f : Polynomial ℤ} (hf : f ≠ 0) (h : ℕ) :
    (pairPoly f h).natDegree = 2 * f.natDegree := by
  unfold pairPoly
  rw [natDegree_mul hf (shiftPoly_ne_zero hf h), shiftPoly_natDegree, two_mul]

/-- The `(d - 1)`-th coefficient of `g(X + c)` is `g.coeff (d - 1) + d · leadingCoeff g · c`. -/
lemma coeff_comp_X_add_C_pred {R : Type*} [CommRing R] (g : Polynomial R) (c : R)
    (hd : 1 ≤ g.natDegree) :
    (g.comp (X + C c)).coeff (g.natDegree - 1) =
      g.coeff (g.natDegree - 1) + (g.natDegree : R) * g.leadingCoeff * c := by
  set d := g.natDegree
  have hdecomp : g = ∑ i ∈ Finset.range (d + 1), C (g.coeff i) * X ^ i :=
    g.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hdecomp]
  rw [sum_comp]
  simp only [mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
  have hsplit : Finset.range (d + 1) =
      insert d (insert (d - 1) (Finset.range (d - 1))) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit]
  have hd_not_mem : d ∉ insert (d - 1) (Finset.range (d - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_range, not_or]
    omega
  have hd1_not_mem : d - 1 ∉ Finset.range (d - 1) := by
    simp only [Finset.mem_range, lt_self_iff_false, not_false_eq_true]
  rw [Finset.sum_insert hd_not_mem, Finset.sum_insert hd1_not_mem]
  have hlow : ∑ i ∈ Finset.range (d - 1), g.coeff i * ((X + C c) ^ i).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_X_add_C_pow_eq]
    have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    have hnot : ¬ (d - 1 ≤ i) := by omega
    simp [hnot]
  rw [hlow, add_zero]
  rw [coeff_X_add_C_pow_eq c d (d - 1), coeff_X_add_C_pow_eq c (d - 1) (d - 1)]
  have hle : d - 1 ≤ d := Nat.sub_le d 1
  have hsub1 : d - (d - 1) = 1 := by omega
  have hchoose : d.choose (d - 1) = d := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd
    rw [hm]
    simp [Nat.choose_succ_self_right]
  simp only [hle, le_refl, ↓reduceIte, hsub1, pow_one, hchoose, Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, mul_one]
  change g.leadingCoeff * (c * (d : R)) + g.coeff (d - 1) =
    g.coeff (d - 1) + (d : R) * g.leadingCoeff * c
  ring

/-- Translation `X ↦ X + C c` is a ring automorphism of `R[X]`. -/
noncomputable def translateEquiv {R : Type*} [CommRing R] (c : R) :
    Polynomial R ≃+* Polynomial R where
  toFun p := p.comp (X + C c)
  invFun p := p.comp (X - C c)
  left_inv p := by
    dsimp only
    rw [comp_assoc]
    have : (X + C c).comp (X - C c) = X := by simp [add_comp, X_comp]
    rw [this, comp_X]
  right_inv p := by
    dsimp only
    rw [comp_assoc]
    have : (X - C c).comp (X + C c) = X := by simp [sub_comp, X_comp]
    rw [this, comp_X]
  map_mul' p q := mul_comp p q (X + C c)
  map_add' _ _ := add_comp

lemma irreducible_comp_X_add_C {R : Type*} [CommRing R] {g : Polynomial R}
    (hg : Irreducible g) (c : R) : Irreducible (g.comp (X + C c)) :=
  (MulEquiv.irreducible_iff (translateEquiv c).toMulEquiv).mpr hg

lemma leadingCoeff_comp_X_add_C {R : Type*} [CommRing R] [IsDomain R] (g : Polynomial R) (c : R) :
    (g.comp (X + C c)).leadingCoeff = g.leadingCoeff := by
  by_cases h0 : g = 0
  · subst h0; simp
  set d := g.natDegree
  have hdeg : (g.comp (X + C c)).natDegree = d := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  unfold leadingCoeff
  rw [hdeg]
  have hdecomp : g = ∑ i ∈ Finset.range (d + 1), C (g.coeff i) * X ^ i :=
    g.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hdecomp]
  rw [sum_comp]
  simp only [mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
  rw [Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range d, g.coeff i * ((X + C c) ^ i).coeff d = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_X_add_C_pow_eq]
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hnot : ¬ (d ≤ i) := by omega
    simp [hnot]
  rw [hlow, zero_add, coeff_X_add_C_pow_eq]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rfl

lemma associated_of_irreducible_dvd {R : Type*} [CommMonoid R] {u p : R}
    (hu : Irreducible u) (hp : Irreducible p) (hdvd : u ∣ p) : Associated u p := by
  rcases hdvd with ⟨v, hv⟩
  rcases hp.isUnit_or_isUnit hv with h1 | h2
  · exact absurd h1 hu.not_isUnit
  · rcases h2 with ⟨e, rfl⟩
    exact ⟨e, hv.symm⟩

/-- The product of two non-associate irreducible polynomials over a field is squarefree. -/
lemma squarefree_mul_of_irreducible_not_associated {K : Type*} [Field K]
    {p q : Polynomial K} (hp : Irreducible p) (hq : Irreducible q)
    (hna : ¬ Associated p q) : Squarefree (p * q) := by
  intro r hr
  by_contra hnu
  have hr_ne : r ≠ 0 := by
    intro h0; subst h0
    rw [zero_mul, zero_dvd_iff] at hr
    exact mul_ne_zero hp.ne_zero hq.ne_zero hr
  obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr_ne
  have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
  have hu2_dvd : u * u ∣ p * q := dvd_trans (mul_dvd_mul hu_dvd hu_dvd) hr
  have hu_dvd_pq : u ∣ p * q := dvd_trans (dvd_mul_right u u) hu2_dvd
  rcases hu_prime.dvd_or_dvd hu_dvd_pq with hup | huq
  · have ha_up : Associated u p := associated_of_irreducible_dvd hu_irr hp hup
    rcases ha_up with ⟨e, rfl⟩
    have hu_dvd_eq : u * u ∣ (u * (e : Polynomial K)) * q := hu2_dvd
    have hu_dvd_eq' : u * u ∣ u * ((e : Polynomial K) * q) := by
      simpa [mul_assoc] using hu_dvd_eq
    have hu_dvd_eq2 : u ∣ (e : Polynomial K) * q :=
      (mul_dvd_mul_iff_left hu_irr.ne_zero).mp hu_dvd_eq'
    have hu_dvd_q : u ∣ q :=
      (Units.isUnit e).dvd_mul_left.mp hu_dvd_eq2
    have ha_uq : Associated u q := associated_of_irreducible_dvd hu_irr hq hu_dvd_q
    exact hna (Associated.trans (Associated.symm ⟨e, rfl⟩) ha_uq)
  · have ha_uq : Associated u q := associated_of_irreducible_dvd hu_irr hq huq
    rcases ha_uq with ⟨e, rfl⟩
    have hu_dvd_eq : u * u ∣ p * (u * (e : Polynomial K)) := hu2_dvd
    have hu_dvd_eq' : u * u ∣ u * (p * (e : Polynomial K)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hu_dvd_eq
    have hu_dvd_eq2 : u ∣ p * (e : Polynomial K) :=
      (mul_dvd_mul_iff_left hu_irr.ne_zero).mp hu_dvd_eq'
    have hu_dvd_p : u ∣ p :=
      (Units.isUnit e).dvd_mul_right.mp hu_dvd_eq2
    have ha_up : Associated u p := associated_of_irreducible_dvd hu_irr hp hu_dvd_p
    exact hna (Associated.trans ha_up.symm ⟨e, rfl⟩)

/-- **Lemma 1 (Shift Coprimality & Squarefreeness)**:
If `f ∈ ℤ[X]` is irreducible over `ℚ` of degree `d ≥ 1` and `h ≥ 1`, then
`G_h(x) = f(x) · f(x + h)` is squarefree over `ℚ`. -/
theorem pairPoly_squarefree_Q {f : Polynomial ℤ}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 1 ≤ f.natDegree) {h : ℕ} (hh : 1 ≤ h) :
    Squarefree ((pairPoly f h).map (Int.castRingHom ℚ)) := by
  set fQ := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hfQ_ne : fQ ≠ 0 := hirr.ne_zero
  have hmap : (pairPoly f h).map (Int.castRingHom ℚ) = fQ * fQ.comp (X + C (h : ℚ)) := by
    unfold pairPoly shiftPoly
    rw [Polynomial.map_mul, Polynomial.map_comp]
    simp [fQ]
  rw [hmap]
  have hirr_shift : Irreducible (fQ.comp (X + C (h : ℚ))) :=
    irreducible_comp_X_add_C hirr (h : ℚ)
  have hne : fQ.comp (X + C (h : ℚ)) ≠ fQ := by
    intro heq
    have hcoef := congrArg (fun p : Polynomial ℚ => p.coeff (fQ.natDegree - 1)) heq
    rw [coeff_comp_X_add_C_pred fQ (h : ℚ) (by omega)] at hcoef
    have hterm : (fQ.natDegree : ℚ) * fQ.leadingCoeff * (h : ℚ) = 0 := by linarith
    have hd0 : (fQ.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlc0 : fQ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hfQ_ne
    have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hd0 hlc0) hh0 hterm
  have hnot_assoc : ¬ Associated fQ (fQ.comp (X + C (h : ℚ))) := by
    rintro ⟨u, hu⟩
    have hu_eq : (u : Polynomial ℚ) = C ((u : Polynomial ℚ).coeff 0) :=
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
    have hlc := congrArg leadingCoeff hu
    rw [leadingCoeff_comp_X_add_C, leadingCoeff_mul, hu_eq, leadingCoeff_C] at hlc
    have hlc0 : fQ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hfQ_ne
    have hc1 : (u : Polynomial ℚ).coeff 0 = 1 :=
      mul_left_cancel₀ hlc0 (by rw [hlc, mul_one])
    rw [hu_eq, hc1, map_one, mul_one] at hu
    exact hne hu.symm
  exact squarefree_mul_of_irreducible_not_associated hirr hirr_shift hnot_assoc

/-- An irreducible polynomial over `ℚ` of degree `≥ 2` has no integer roots. -/
theorem eval_ne_zero_of_irreducible_deg_ge_two {f : Polynomial ℤ}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) (n : ℤ) : f.eval n ≠ 0 := by
  intro hev
  set fQ := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hroot : fQ.IsRoot (n : ℚ) := by
    rw [IsRoot]
    change (f.map (Int.castRingHom ℚ)).eval (Int.castRingHom ℚ n) = 0
    rw [eval_map_apply, hev, map_zero]
  have hdvd : X - C (n : ℚ) ∣ fQ := dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨q, hq⟩
  rcases hirr.isUnit_or_isUnit hq with hu | hqu
  · have hdeg0 : (X - C (n : ℚ)).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at hdeg0
    omega
  · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hqu
    have hq_ne : q ≠ 0 := hqu.ne_zero
    have hX_ne : X - C (n : ℚ) ≠ 0 := X_sub_C_ne_zero _
    have hdeg_eq : fQ.natDegree = (X - C (n : ℚ)).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hX_ne hq_ne]
    rw [natDegree_X_sub_C, hq0, hfQ_deg] at hdeg_eq
    omega

theorem pairPoly_eval_ne_zero {f : Polynomial ℤ}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) (h n : ℕ) : (pairPoly f h).eval (n : ℤ) ≠ 0 := by
  unfold pairPoly shiftPoly
  rw [eval_mul, eval_comp, eval_add, eval_X, eval_C]
  exact mul_ne_zero
    (eval_ne_zero_of_irreducible_deg_ge_two hirr hd (n : ℤ))
    (eval_ne_zero_of_irreducible_deg_ge_two hirr hd ((n : ℤ) + (h : ℤ)))

/-! ## Step 2: Binomial Coefficient-Height Bound and Evaluation Bound -/

lemma coeff_natAbs_le_polyMaxCoeff (g : Polynomial ℤ) (i : ℕ) :
    (g.coeff i).natAbs ≤ polyMaxCoeff g := by
  by_cases hi : i ∈ g.support
  · exact Finset.le_sup (f := fun j => (g.coeff j).natAbs) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

lemma shiftPoly_coeff_natAbs_le (f : Polynomial ℤ) {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    ((shiftPoly f h).coeff k).natAbs ≤
      (f.natDegree + 1) * polyMaxCoeff f * 2 ^ f.natDegree * h ^ f.natDegree := by
  set d := f.natDegree
  have hdecomp : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i :=
    f.as_sum_range_C_mul_X_pow
  unfold shiftPoly
  conv_lhs => rw [hdecomp]
  rw [sum_comp]
  simp only [mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
  calc
    (∑ i ∈ Finset.range (d + 1), f.coeff i * ((X + C (h : ℤ)) ^ i).coeff k).natAbs
        ≤ ∑ i ∈ Finset.range (d + 1), (f.coeff i * ((X + C (h : ℤ)) ^ i).coeff k).natAbs :=
          finset_natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (d + 1), (polyMaxCoeff f * (h ^ d * 2 ^ d)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Int.natAbs_mul, coeff_X_add_C_pow_eq]
          apply Nat.mul_le_mul (coeff_natAbs_le_polyMaxCoeff f i)
          split_ifs with hki
          · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
            apply Nat.mul_le_mul
            · exact Nat.pow_le_pow_right hh (Nat.le_trans (Nat.sub_le i k) hi_le)
            · exact Nat.le_trans (Nat.choose_le_two_pow i k) (Nat.pow_le_pow_right (by norm_num) hi_le)
          · simp
    _ = (d + 1) * (polyMaxCoeff f * (h ^ d * 2 ^ d)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (d + 1) * polyMaxCoeff f * 2 ^ d * h ^ d := by ring

lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (q : Polynomial R) (i m : ℕ) :
    (X ^ i * q).coeff m = if i ≤ m then q.coeff (m - i) else 0 := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    have hmul : X ^ (i + 1) * q = (X ^ i * q) * X := by
      rw [pow_succ]; ring
    rw [hmul]
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_mul_X, ih m]
      by_cases hi : i ≤ m
      · have hi' : i + 1 ≤ m + 1 := by omega
        have hsub : m + 1 - (i + 1) = m - i := by omega
        simp [hi, hi', hsub]
      · have hi' : ¬ (i + 1 ≤ m + 1) := by omega
        simp [hi, hi']

lemma polyMaxCoeff_pairPoly_le (f : Polynomial ℤ) {h : ℕ} (hh : 1 ≤ h) :
    polyMaxCoeff (pairPoly f h) ≤
      (f.natDegree + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ f.natDegree * h ^ f.natDegree := by
  unfold polyMaxCoeff
  refine Finset.sup_le fun m _ => ?_
  unfold pairPoly
  set d := f.natDegree
  have hdecomp : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i :=
    f.as_sum_range_C_mul_X_pow
  have hcoeff_gen : ∀ q : Polynomial ℤ, (f * q).coeff m =
      ∑ i ∈ Finset.range (d + 1),
        f.coeff i * (if i ≤ m then q.coeff (m - i) else 0) := by
    intro q
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul_eq]
  rw [hcoeff_gen (shiftPoly f h)]
  calc
    (∑ i ∈ Finset.range (d + 1),
        f.coeff i * (if i ≤ m then (shiftPoly f h).coeff (m - i) else 0)).natAbs
        ≤ ∑ i ∈ Finset.range (d + 1),
            (f.coeff i * (if i ≤ m then (shiftPoly f h).coeff (m - i) else 0)).natAbs :=
          finset_natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (d + 1),
          (polyMaxCoeff f * ((d + 1) * polyMaxCoeff f * 2 ^ d * h ^ d)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Int.natAbs_mul]
        split_ifs with him
        · exact Nat.mul_le_mul (coeff_natAbs_le_polyMaxCoeff f i)
            (shiftPoly_coeff_natAbs_le f hh (m - i))
        · simp
    _ = (d + 1) * (polyMaxCoeff f * ((d + 1) * polyMaxCoeff f * 2 ^ d * h ^ d)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (d + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ d * h ^ d := by ring

/-- **Lemma 2 (Linear Coefficient-Height Bound)**:
`polyCoeffHeight (pairPoly f h) ≤ d · log h + C(f)` for all `h ≥ 1`. -/
theorem polyCoeffHeight_pairPoly_le (f : Polynomial ℤ) {h : ℕ} (hh : 1 ≤ h) :
    polyCoeffHeight (pairPoly f h) ≤
      (f.natDegree : ℝ) * Real.log (h : ℝ) +
        Real.log (1 + ((f.natDegree + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ f.natDegree : ℝ)) := by
  unfold polyCoeffHeight
  set M : ℝ := 1 + ((f.natDegree + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ f.natDegree : ℝ)
  have hM_pos : 0 < M := by positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_hd : (1 : ℝ) ≤ (h : ℝ) ^ f.natDegree := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    exact one_le_pow₀ this
  have hle : 1 + (polyMaxCoeff (pairPoly f h) : ℝ) ≤ M * (h : ℝ) ^ f.natDegree := by
    have hnat : (polyMaxCoeff (pairPoly f h) : ℝ) ≤
        ((f.natDegree + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ f.natDegree : ℝ) *
          (h : ℝ) ^ f.natDegree := by
      exact_mod_cast polyMaxCoeff_pairPoly_le f hh
    nlinarith
  have hpos_lhs : (0 : ℝ) < 1 + (polyMaxCoeff (pairPoly f h) : ℝ) := by positivity
  calc
    Real.log (1 + (polyMaxCoeff (pairPoly f h) : ℝ))
        ≤ Real.log (M * (h : ℝ) ^ f.natDegree) := Real.log_le_log hpos_lhs hle
    _ = Real.log M + Real.log ((h : ℝ) ^ f.natDegree) :=
        Real.log_mul hM_pos.ne' (pow_pos hh_pos _).ne'
    _ = (f.natDegree : ℝ) * Real.log (h : ℝ) + Real.log M := by
        rw [Real.log_pow]; ring

/-- Elementary upper bound `|f(n)| ≤ (d + 1) · (1 + polyMaxCoeff f) · n^d` for `n ≥ 1`. -/
lemma eval_natAbs_le (f : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ((f.eval (n : ℤ)).natAbs : ℝ) ≤
      ((f.natDegree + 1) * (1 + polyMaxCoeff f) : ℝ) * (n : ℝ) ^ f.natDegree := by
  set d := f.natDegree
  have hnat : (f.eval (n : ℤ)).natAbs ≤ (d + 1) * (1 + polyMaxCoeff f) * n ^ d := by
    rw [eval_eq_sum_range]
    calc
      (∑ i ∈ Finset.range (d + 1), f.coeff i * (n : ℤ) ^ i).natAbs
          ≤ ∑ i ∈ Finset.range (d + 1), (f.coeff i * (n : ℤ) ^ i).natAbs :=
            finset_natAbs_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (d + 1), ((1 + polyMaxCoeff f) * n ^ d) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            apply Nat.mul_le_mul
            · exact Nat.le_trans (coeff_natAbs_le_polyMaxCoeff f i) (Nat.le_add_left _ 1)
            · exact Nat.pow_le_pow_right hn hi_le
      _ = (d + 1) * ((1 + polyMaxCoeff f) * n ^ d) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (d + 1) * (1 + polyMaxCoeff f) * n ^ d := by ring
  exact_mod_cast hnat

/-! ## Step 3: One-Line Pigeonhole Close-Pair Extraction -/

/-- **Lemma 3 (Pigeonhole Close-Pair Extraction)**:
If `S ⊆ [L, X]` has cardinality strictly exceeding `(X - L) / H + 1` (for `H ≥ 1`),
then there exist `n, n + h ∈ S` with `L ≤ n`, `n + h ≤ X`, and `1 ≤ h ≤ H`. -/
theorem pigeonhole_close_pair {S : Finset ℕ} {L X H : ℕ} (hH : 1 ≤ H)
    (hsub : ∀ n ∈ S, L ≤ n ∧ n ≤ X)
    (hcard : (X - L) / H + 1 < S.card) :
    ∃ n h : ℕ, L ≤ n ∧ n + h ≤ X ∧ 1 ≤ h ∧ h ≤ H ∧ n ∈ S ∧ n + h ∈ S := by
  let f : ℕ → ℕ := fun n => (n - L) / H
  have hmaps : Set.MapsTo f (S : Set ℕ) (Finset.range ((X - L) / H + 1) : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_range, f]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hsub n hn).2 L))
  have hlt : (Finset.range ((X - L) / H + 1)).card < S.card := by
    simpa [Finset.card_range] using hcard
  obtain ⟨a, ha, b, hb, hab, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hblock : ∀ u v : ℕ, L ≤ u → u < v → (u - L) / H = (v - L) / H → v - u ≤ H := by
    intro u v hu huv heq
    have h1 : H * ((u - L) / H) ≤ u - L := Nat.mul_div_le (u - L) H
    have h2 : v - L < H * ((v - L) / H + 1) := by
      have := Nat.lt_mul_div_succ (v - L) (by omega : 0 < H)
      simpa [mul_comm] using this
    rw [← heq, mul_add, mul_one] at h2
    omega
  rcases lt_or_gt_of_ne hab with hlt_ab | hlt_ba
  · refine ⟨a, b - a, (hsub a ha).1, ?_, by omega,
      hblock a b (hsub a ha).1 hlt_ab hfeq, ha, ?_⟩
    · have : a + (b - a) = b := Nat.add_sub_of_le hlt_ab.le
      rw [this]; exact (hsub b hb).2
    · have : a + (b - a) = b := Nat.add_sub_of_le hlt_ab.le
      rw [this]; exact hb
  · refine ⟨b, a - b, (hsub b hb).1, ?_, by omega,
      hblock b a (hsub b hb).1 hlt_ba hfeq.symm, hb, ?_⟩
    · have : b + (a - b) = a := Nat.add_sub_of_le hlt_ba.le
      rw [this]; exact (hsub a ha).2
    · have : b + (a - b) = a := Nat.add_sub_of_le hlt_ba.le
      rw [this]; exact ha

/-! ## Step 4: Range-3 Power-Saving Theorem via ATG Theorem B -/

/-- The explicit power-saving exponent `γ_d = 1 / (4 d (2 + C(2d, 1/8))) > 0`. -/
noncomputable def range3Exponent (hB : ATGTheoremB_Affine) (d : ℕ) : ℝ :=
  1 / (4 * (d : ℝ) * (2 + hB.C (2 * d) (1 / 8)))

lemma range3Exponent_pos (hB : ATGTheoremB_Affine) {d : ℕ} (hd : 2 ≤ d) :
    0 < range3Exponent hB d := by
  unfold range3Exponent
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < hB.C (2 * d) (1 / 8) := hB.C_pos (2 * d) (1 / 8) (by norm_num)
  positivity

lemma range3Exponent_lt_half (hB : ATGTheoremB_Affine) {d : ℕ} (hd : 2 ≤ d) :
    range3Exponent hB d < 1 / 2 := by
  unfold range3Exponent
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC_pos : 0 < hB.C (2 * d) (1 / 8) := hB.C_pos (2 * d) (1 / 8) (by norm_num)
  have hden : (2 : ℝ) < 4 * (d : ℝ) * (2 + hB.C (2 * d) (1 / 8)) := by nlinarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **Core Range-3 Breakthrough Theorem (`largeSqDivSet_power_saving`)**:
Conditional on `ATGTheoremB_Affine`, for any irreducible `f ∈ ℤ[X]` over `ℚ` of
degree `d ≥ 2`, letting `γ = range3Exponent hB d > 0`, there exists `X₀` such that
for all `X ≥ X₀`,
$$\#\{1 \le n \le X : \exists q > X^{7/8} \text{ prime},\ q^2 \mid f(n)\} \le 4 X^{1 - \gamma}.$$ -/
theorem largeSqDivSet_power_saving (hB : ATGTheoremB_Affine) {f : Polynomial ℤ}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((largeSqDivSet f X (1 / 8)).card : ℝ) ≤
        4 * (X : ℝ) ^ (1 - range3Exponent hB f.natDegree) := by
  classical
  set d := f.natDegree
  set C₀ := hB.C (2 * d) (1 / 8)
  set γ := range3Exponent hB d
  have hC₀_pos : 0 < C₀ := hB.C_pos (2 * d) (1 / 8) (by norm_num)
  have hγ_pos : 0 < γ := range3Exponent_pos hB hd
  have hγ_lt : γ < 1 / 2 := range3Exponent_lt_half hB hd
  have h1mγ_pos : 0 < 1 - γ := by linarith
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; exact hirr.ne_zero (by simp)
  set B_f : ℝ := ((d + 1) * (1 + polyMaxCoeff f) : ℝ)
  have hBf_ge1 : 1 ≤ B_f := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hp1 : (1 : ℝ) ≤ 1 + (polyMaxCoeff f : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (polyMaxCoeff f)]
    unfold B_f
    nlinarith
  have hBf_pos : 0 < B_f := by linarith
  set M_f : ℝ := 1 + ((d + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ d : ℝ)
  have hMf_pos : 0 < M_f := by positivity
  set K_f : ℝ :=
    2 * Real.log B_f + C₀ * (1 + Real.log M_f) + (2 * (d : ℝ) - 9 / 8) * Real.log 2
  set T₁ : ℝ := Real.exp (Real.log 2 / γ)
  set T₂ : ℝ := Real.exp (Real.log 2 / (1 - γ))
  set T₃ : ℝ := Real.exp ((8 / 3 : ℝ) * max 0 K_f + 1)
  refine ⟨max 4 (⌈max T₁ (max T₂ T₃)⌉₊ + 1), fun X hX => ?_⟩
  have hX_ge4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt_T : max T₁ (max T₂ T₃) < (X : ℝ) := by
    have h1 : ⌈max T₁ (max T₂ T₃)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : max T₁ (max T₂ T₃) ≤ (⌈max T₁ (max T₂ T₃)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max T₁ (max T₂ T₃)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith
  have hX_gt_T1 : T₁ < (X : ℝ) := lt_of_le_of_lt (le_max_left _ _) hX_gt_T
  have hX_gt_T2 : T₂ < (X : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hX_gt_T
  have hX_gt_T3 : T₃ < (X : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hX_gt_T
  have hXγ_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ γ := by
    have hlog : Real.log 2 / γ < Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hX_gt_T1
      rwa [Real.log_exp] at this
    have hmul : Real.log 2 ≤ γ * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ hγ_pos).mp hlog
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (γ * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (X : ℝ) ^ γ := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hX1mγ_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 - γ) := by
    have hlog : Real.log 2 / (1 - γ) < Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hX_gt_T2
      rwa [Real.log_exp] at this
    have hmul : Real.log 2 ≤ (1 - γ) * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ h1mγ_pos).mp hlog
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((1 - γ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (X : ℝ) ^ (1 - γ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hlogX_large : K_f < (3 / 8 : ℝ) * Real.log (X : ℝ) := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hX_gt_T3
    rw [Real.log_exp] at hlog
    have : max 0 K_f ≥ K_f := le_max_right _ _
    linarith
  set L : ℕ := ⌊(X : ℝ) ^ (1 - γ)⌋₊
  set H : ℕ := ⌊(X : ℝ) ^ γ⌋₊
  have hL_ge2 : 2 ≤ L := Nat.le_floor hX1mγ_ge2
  have hH_ge2 : 2 ≤ H := Nat.le_floor hXγ_ge2
  have hL_le_rpow : (L : ℝ) ≤ (X : ℝ) ^ (1 - γ) := Nat.floor_le (by positivity)
  have hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hL_ge_half : (X : ℝ) ^ (1 - γ) / 2 ≤ (L : ℝ) := by
    have hlt : (X : ℝ) ^ (1 - γ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
    linarith
  have hH_ge_half : (X : ℝ) ^ γ / 2 ≤ (H : ℝ) := by
    have hlt : (X : ℝ) ^ γ < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge2
    linarith
  set S := largeSqDivSet f X (1 / 8)
  set S_small := S.filter (fun n => n < L)
  set S_big := S.filter (fun n => L ≤ n)
  have hS_card : S.card ≤ S_small.card + S_big.card := by
    have hunion : S ⊆ S_small ∪ S_big := by
      intro n hn
      by_cases hlt : n < L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by omega⟩)
    exact le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
  have hSmall_le : S_small.card ≤ L := by
    have hsub : S_small ⊆ Finset.range L := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hBig_le : S_big.card ≤ (X - L) / H + 1 := by
    by_contra hgt
    push Not at hgt
    have hsub_big : ∀ n ∈ S_big, L ≤ n ∧ n ≤ X := by
      intro n hn
      have h1 : n ∈ largeSqDivSet f X (1 / 8) := (Finset.mem_filter.mp hn).1
      have h2 := (Finset.mem_filter.mp hn).2
      unfold largeSqDivSet at h1
      have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      exact ⟨h2, h3⟩
    obtain ⟨n, h, hnL, hnhX, hh1, hhH, hnS, hnhS⟩ :=
      pigeonhole_close_pair (by omega : 1 ≤ H) hsub_big hgt
    have hn_mem : n ∈ largeSqDivSet f X (1 / 8) := (Finset.mem_filter.mp hnS).1
    have hnh_mem : n + h ∈ largeSqDivSet f X (1 / 8) := (Finset.mem_filter.mp hnhS).1
    unfold largeSqDivSet at hn_mem hnh_mem
    obtain ⟨q₁, hq₁_prime, hq₁_gt, hq₁_dvd⟩ := (Finset.mem_filter.mp hn_mem).2
    obtain ⟨q₂, hq₂_prime, hq₂_gt, hq₂_dvd⟩ := (Finset.mem_filter.mp hnh_mem).2
    have hn_ge1 : 1 ≤ n := by omega
    have hnh_ge1 : 1 ≤ n + h := by omega
    have hn_le_X : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show n ≤ X by omega)
    have hnh_le_X : ((n + h : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnhX
    have hfn_ne : f.eval (n : ℤ) ≠ 0 := eval_ne_zero_of_irreducible_deg_ge_two hirr hd (n : ℤ)
    have hfnh_ne : f.eval ((n + h : ℕ) : ℤ) ≠ 0 :=
      eval_ne_zero_of_irreducible_deg_ge_two hirr hd ((n + h : ℕ) : ℤ)
    have hfn_pos : 0 < (f.eval (n : ℤ)).natAbs := Int.natAbs_pos.mpr hfn_ne
    have hfnh_pos : 0 < (f.eval ((n + h : ℕ) : ℤ)).natAbs := Int.natAbs_pos.mpr hfnh_ne
    have hrad1 : (intRadical (f.eval (n : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) ≤
        B_f * (X : ℝ) ^ d := by
      have h1 : (intRadical (f.eval (n : ℤ)) : ℝ) * (q₁ : ℝ) ≤
          ((f.eval (n : ℤ)).natAbs : ℝ) := by
        exact_mod_cast radical_mul_le_of_sq_dvd hfn_pos hq₁_prime hq₁_dvd
      have h2 : ((f.eval (n : ℤ)).natAbs : ℝ) ≤ B_f * (X : ℝ) ^ d :=
        le_trans (eval_natAbs_le f hn_ge1)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X d) hBf_pos.le)
      have hq1' : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (q₁ : ℝ) := by
        have : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
        rw [← this]; exact hq₁_gt.le
      exact le_trans (mul_le_mul_of_nonneg_left hq1' (Nat.cast_nonneg _)) (le_trans h1 h2)
    have hrad2 : (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) ≤
        B_f * (X : ℝ) ^ d := by
      have h1 : (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) * (q₂ : ℝ) ≤
          ((f.eval ((n + h : ℕ) : ℤ)).natAbs : ℝ) := by
        exact_mod_cast radical_mul_le_of_sq_dvd hfnh_pos hq₂_prime hq₂_dvd
      have h2 : ((f.eval ((n + h : ℕ) : ℤ)).natAbs : ℝ) ≤ B_f * (X : ℝ) ^ d :=
        le_trans (eval_natAbs_le f hnh_ge1)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnh_le_X d) hBf_pos.le)
      have hq2' : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (q₂ : ℝ) := by
        have : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
        rw [← this]; exact hq₂_gt.le
      exact le_trans (mul_le_mul_of_nonneg_left hq2' (Nat.cast_nonneg _)) (le_trans h1 h2)
    have hrad_pair : (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) ≤
        B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ) - 7 / 4) := by
      have heval : (pairPoly f h).eval (n : ℤ) =
          f.eval (n : ℤ) * f.eval ((n + h : ℕ) : ℤ) := by
        unfold pairPoly shiftPoly
        rw [eval_mul, eval_comp, eval_add, eval_X, eval_C]
        push_cast; rfl
      have hmul_rad : (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) ≤
          (intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) := by
        unfold intRadical
        rw [heval, Int.natAbs_mul]
        exact_mod_cast radical_mul_le _ _
      have hprod :
          ((intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ)) *
            ((X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) ≤
            (B_f * (X : ℝ) ^ d) * (B_f * (X : ℝ) ^ d) := by
        have hmul := mul_le_mul hrad1 hrad2 (by positivity) (by positivity)
        have hrearr :
            ((intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ)) *
              ((X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) =
            ((intRadical (f.eval (n : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) *
              ((intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) := by ring
        rw [hrearr]
        exact hmul
      have hX74 : (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) = (X : ℝ) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hX2d : (X : ℝ) ^ d * (X : ℝ) ^ d = (X : ℝ) ^ (2 * (d : ℝ)) := by
        rw [← pow_add, ← two_mul, ← Real.rpow_natCast]
        push_cast; rfl
      rw [hX74] at hprod
      have hrhs : (B_f * (X : ℝ) ^ d) * (B_f * (X : ℝ) ^ d) =
          B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ)) := by
        calc (B_f * (X : ℝ) ^ d) * (B_f * (X : ℝ) ^ d)
            = B_f ^ 2 * ((X : ℝ) ^ d * (X : ℝ) ^ d) := by ring
          _ = B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ)) := by rw [hX2d]
      rw [hrhs] at hprod
      have hX74_pos : (0 : ℝ) < (X : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have hdiv : (intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) ≤
          B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ) - 7 / 4) := by
        rw [Real.rpow_sub hX_pos, ← mul_div_assoc]
        exact (le_div_iff₀ hX74_pos).mpr hprod
      exact le_trans hmul_rad hdiv
    have hlog_rad : Real.log (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) ≤
        (2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f := by
      have hrad_pos : (0 : ℝ) < (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) :=
        Nat.cast_pos.mpr (radical_pos _)
      calc
        Real.log (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ)
            ≤ Real.log (B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ) - 7 / 4)) :=
              Real.log_le_log hrad_pos hrad_pair
        _ = Real.log (B_f ^ 2) + Real.log ((X : ℝ) ^ (2 * (d : ℝ) - 7 / 4)) :=
              Real.log_mul (pow_pos hBf_pos 2).ne' (Real.rpow_pos_of_pos hX_pos _).ne'
        _ = (2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f := by
              rw [Real.log_pow, Real.log_rpow hX_pos]; ring
    have hthmB := hB.bound (2 * d) (by omega) (1 / 8) (by norm_num) (pairPoly f h)
      (pairPoly_natDegree hf_ne h) (pairPoly_squarefree_Q hirr (by omega) hh1)
      n hn_ge1 (pairPoly_eval_ne_zero hirr hd h n)
    have hheight := polyCoeffHeight_pairPoly_le f hh1
    have hlog_h : Real.log (h : ℝ) ≤ γ * Real.log (X : ℝ) := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      have hh_le : (h : ℝ) ≤ (X : ℝ) ^ γ :=
        le_trans (by exact_mod_cast hhH) hH_le_rpow
      calc Real.log (h : ℝ) ≤ Real.log ((X : ℝ) ^ γ) := Real.log_le_log hh_pos hh_le
        _ = γ * Real.log (X : ℝ) := Real.log_rpow hX_pos _
    have hlog_n : (1 - γ) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (n : ℝ) := by
      have hn_ge : (X : ℝ) ^ (1 - γ) / 2 ≤ (n : ℝ) :=
        le_trans hL_ge_half (by exact_mod_cast hnL)
      have hhalf_pos : (0 : ℝ) < (X : ℝ) ^ (1 - γ) / 2 := by positivity
      calc (1 - γ) * Real.log (X : ℝ) - Real.log 2
          = Real.log ((X : ℝ) ^ (1 - γ)) - Real.log 2 := by rw [Real.log_rpow hX_pos]
        _ = Real.log ((X : ℝ) ^ (1 - γ) / 2) :=
            (Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num)).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log hhalf_pos hn_ge
    have hcoeff_pos : (0 : ℝ) < 2 * (d : ℝ) - 9 / 8 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [hd2]
    have h2d_cast : ((2 * d : ℕ) : ℝ) - 1 - 1 / 8 = 2 * (d : ℝ) - 9 / 8 := by
      push_cast; ring
    rw [h2d_cast] at hthmB
    have hstep1 : (2 * (d : ℝ) - 9 / 8) * ((1 - γ) * Real.log (X : ℝ) - Real.log 2) ≤
        ((2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f) +
          C₀ * (1 + ((d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f)) := by
      have h1 : (2 * (d : ℝ) - 9 / 8) * ((1 - γ) * Real.log (X : ℝ) - Real.log 2) ≤
          (2 * (d : ℝ) - 9 / 8) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_n hcoeff_pos.le
      have h2 : polyCoeffHeight (pairPoly f h) ≤ (d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f :=
        le_trans hheight (add_le_add (mul_le_mul_of_nonneg_left hlog_h (Nat.cast_nonneg d)) le_rfl)
      have h3 : C₀ * (1 + polyCoeffHeight (pairPoly f h)) ≤
          C₀ * (1 + ((d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hC₀_pos.le
      linarith only [h1, hthmB, hlog_rad, h3]
    have hγ_prod : γ * ((d : ℝ) * (2 + C₀)) = 1 / 4 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_ne : 4 * (d : ℝ) * (2 + C₀) ≠ 0 := by positivity
      unfold γ range3Exponent
      change 1 / (4 * (d : ℝ) * (2 + C₀)) * ((d : ℝ) * (2 + C₀)) = 1 / 4
      field_simp
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsurplus : (3 / 8 : ℝ) ≤
        (2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ := by
      have heq : (2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ =
          5 / 8 - γ * ((d : ℝ) * (2 + C₀)) + 9 / 8 * γ := by ring
      rw [heq, hγ_prod]
      linarith only [hγ_pos]
    have hfinal : (3 / 8 : ℝ) * Real.log (X : ℝ) ≤ K_f := by
      have h1 : ((2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ) *
          Real.log (X : ℝ) ≤ K_f := by
        have hrearr :
            ((2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ) *
              Real.log (X : ℝ) - K_f =
            (2 * (d : ℝ) - 9 / 8) * ((1 - γ) * Real.log (X : ℝ) - Real.log 2) -
              (((2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f) +
                C₀ * (1 + ((d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f))) := by
          unfold K_f; ring
        linarith only [hstep1, hrearr]
      exact le_trans (mul_le_mul_of_nonneg_right hsurplus hlogX_pos.le) h1
    linarith only [hfinal, hlogX_large]
  have hdiv_le : (((X - L) / H : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 - γ) := by
    have h1 : (((X - L) / H : ℕ) : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
      have hnat : ((X - L) / H) * H ≤ X :=
        le_trans (by rw [mul_comm]; exact Nat.mul_div_le (X - L) H) (Nat.sub_le X L)
      exact_mod_cast hnat
    have hXγ_pos : (0 : ℝ) < (X : ℝ) ^ γ := Real.rpow_pos_of_pos hX_pos _
    have h2 : (((X - L) / H : ℕ) : ℝ) * ((X : ℝ) ^ γ / 2) ≤ (X : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hH_ge_half (Nat.cast_nonneg _)) h1
    have hsplit : (X : ℝ) = (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ := by
      rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
    have h2' : (((X - L) / H : ℕ) : ℝ) * ((X : ℝ) ^ γ / 2) ≤ (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ :=
      le_trans h2 hsplit.le
    have h3 : ((((X - L) / H : ℕ) : ℝ) / 2) * (X : ℝ) ^ γ ≤ (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ := by
      linarith only [h2']
    have h4 : (((X - L) / H : ℕ) : ℝ) / 2 ≤ (X : ℝ) ^ (1 - γ) :=
      le_of_mul_le_mul_right h3 hXγ_pos
    linarith only [h4]
  have hS_real : (S.card : ℝ) ≤ (L : ℝ) + (((X - L) / H : ℕ) : ℝ) + 1 := by
    have hnat : S.card ≤ L + ((X - L) / H + 1) :=
      le_trans hS_card (Nat.add_le_add hSmall_le hBig_le)
    have hcast : (S.card : ℝ) ≤ ((L + ((X - L) / H + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith only [hcast]
  linarith only [hS_real, hL_le_rpow, hdiv_le, hX1mγ_ge2]

/-- Immediate specialization of Range 3 to prime arguments `p ≤ X`. -/
theorem largeSqDivPrimeSet_power_saving (hB : ATGTheoremB_Affine) {f : Polynomial ℤ}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((largeSqDivPrimeSet f X (1 / 8)).card : ℝ) ≤
        4 * (X : ℝ) ^ (1 - range3Exponent hB f.natDegree) := by
  classical
  obtain ⟨X₀, hX₀⟩ := largeSqDivSet_power_saving hB hirr hd
  refine ⟨X₀, fun X hX => ?_⟩
  have hsub : largeSqDivPrimeSet f X (1 / 8) ⊆ largeSqDivSet f X (1 / 8) := by
    intro p hp
    unfold largeSqDivPrimeSet at hp
    unfold largeSqDivSet
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2.2⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hX₀ X hX)

/-! ## Step 5: Range-2 Elementary Bound & Full Power-Saving Sieve Assembly -/

/-- Count of integers `1 ≤ n ≤ X` in a fixed residue class `a (mod m)` is at most `X / m + 1`. -/
lemma card_filter_modEq_le (X m a : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => n % m = a % m)).card ≤ X / m + 1 := by
  let g : ℕ → ℕ := fun n => n / m
  have hinj : Set.InjOn g ↑((Finset.Icc 1 X).filter (fun n => n % m = a % m)) := by
    intro u hu v hv heq
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hu_div : m * (u / m) + u % m = u := Nat.div_add_mod u m
    have hv_div : m * (v / m) + v % m = v := Nat.div_add_mod v m
    have heq' : u / m = v / m := heq
    rw [← hu_div, ← hv_div, heq', hu', hv']
  have hmaps : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => n % m = a % m),
      g n ∈ Finset.range (X / m + 1) := by
    intro n hn
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn g hmaps hinj

/-- **Range-2 Elementary Bound**: Summing `B_ρ · (X / q² + 1)` over primes `Y₁ < q ≤ Y₂`
gives at most `B_ρ · (2 X / Y₁ + Y₂)`. -/
theorem range2_medium_primes_bound (X Y₁ Y₂ B_ρ : ℕ) (hY₁ : 1 ≤ Y₁) :
    ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
        (B_ρ : ℝ) * ((X : ℝ) / ((q : ℝ) ^ 2) + 1) ≤
      (B_ρ : ℝ) * (2 * (X : ℝ) / (Y₁ : ℝ) + (Y₂ : ℝ)) := by
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B_ρ)
  rw [Finset.sum_add_distrib]
  have h1 : ∑ _q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (1 : ℝ) ≤ (Y₂ : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.Ioc Y₁ Y₂).filter Nat.Prime ⊆ Finset.Icc 1 Y₂ := by
      intro q hq
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    exact_mod_cast (by omega : ((Finset.Ioc Y₁ Y₂).filter Nat.Prime).card ≤ Y₂)
  have h2 : ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (X : ℝ) / ((q : ℝ) ^ 2) ≤
      2 * (X : ℝ) / (Y₁ : ℝ) := by
    have hsub : (Finset.Ioc Y₁ Y₂).filter Nat.Prime ⊆ Finset.Ioc Y₁ Y₂ := Finset.filter_subset _ _
    have hle1 : ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (X : ℝ) / ((q : ℝ) ^ 2) ≤
        ∑ q ∈ Finset.Ioc Y₁ Y₂, (X : ℝ) / ((q : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.Ioc Y₁ (Y₁ + n), (1 : ℝ) / ((k : ℝ) ^ 2) ≤
        2 / (Y₁ : ℝ) := by
      intro n
      have hterm : ∀ k ∈ Finset.Ioc Y₁ (Y₁ + n),
          (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          have := (Finset.mem_Ioc.mp hk).1
          exact_mod_cast (by omega : 1 ≤ k)
        have hpos1 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        have hpos2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
        have hdiff : 2 * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
            2 / ((k : ℝ) * ((k : ℝ) + 1)) := by field_simp; ring
        rw [hdiff, div_le_div_iff₀ hpos1 hpos2]
        nlinarith
      have hval : ∀ t : ℕ, ∑ k ∈ Finset.Ioc Y₁ (Y₁ + t),
          ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
          (1 : ℝ) / ((Y₁ : ℝ) + 1) - (1 : ℝ) / ((Y₁ : ℝ) + (t : ℝ) + 1) := by
        intro t
        induction t with
        | zero => simp
        | succ s ihs =>
          have hs1 : Finset.Ioc Y₁ (Y₁ + (s + 1)) =
              insert (Y₁ + (s + 1)) (Finset.Ioc Y₁ (Y₁ + s)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hsnot : Y₁ + (s + 1) ∉ Finset.Ioc Y₁ (Y₁ + s) := by
            simp only [Finset.mem_Ioc]; omega
          rw [hs1, Finset.sum_insert hsnot, ihs]
          push_cast
          ring
      calc
        ∑ k ∈ Finset.Ioc Y₁ (Y₁ + n), (1 : ℝ) / ((k : ℝ) ^ 2)
            ≤ ∑ k ∈ Finset.Ioc Y₁ (Y₁ + n),
                2 * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = 2 * ∑ k ∈ Finset.Ioc Y₁ (Y₁ + n),
                ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ((1 : ℝ) / ((Y₁ : ℝ) + 1) - (1 : ℝ) / ((Y₁ : ℝ) + (n : ℝ) + 1)) := by rw [hval n]
        _ ≤ 2 * (1 / (Y₁ : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hY1_pos : (0 : ℝ) < (Y₁ : ℝ) := Nat.cast_pos.mpr (by omega)
            have ha : (1 : ℝ) / ((Y₁ : ℝ) + 1) ≤ (1 : ℝ) / (Y₁ : ℝ) :=
              one_div_le_one_div_of_le hY1_pos (by linarith)
            have hb : (0 : ℝ) ≤ (1 : ℝ) / ((Y₁ : ℝ) + (n : ℝ) + 1) := by positivity
            linarith
        _ = 2 / (Y₁ : ℝ) := by ring
    have hinv : ∑ q ∈ Finset.Ioc Y₁ Y₂, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 2 / (Y₁ : ℝ) := by
      by_cases hle : Y₁ ≤ Y₂
      · have heq : Y₁ + (Y₂ - Y₁) = Y₂ := Nat.add_sub_of_le hle
        rw [← heq]
        exact htele (Y₂ - Y₁)
      · have hemp : Finset.Ioc Y₁ Y₂ = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
    calc
      ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, (X : ℝ) / ((q : ℝ) ^ 2)
          ≤ ∑ q ∈ Finset.Ioc Y₁ Y₂, (X : ℝ) / ((q : ℝ) ^ 2) := hle1
      _ = (X : ℝ) * ∑ q ∈ Finset.Ioc Y₁ Y₂, (1 : ℝ) / ((q : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (X : ℝ) * (2 / (Y₁ : ℝ)) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg X)
      _ = 2 * (X : ℝ) / (Y₁ : ℝ) := by ring
  linarith

lemma abs_moebius_le_one (m : ℕ) : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- **Range-1 ERH Prime-Sieve Error Balance**:
Under `ATGERH_Dirichlet`, summing the Dirichlet progression error over moduli `m ≤ Y₁`
gives a total error bounded by `C_ERH · (∑_{m ≤ Y₁} ρ*(m²)) · √X · log(Y₁² X + 2)`. -/
theorem range1_ERH_sieve_error (hERH : ATGERH_Dirichlet) (X Y₁ : ℕ) (hX : 2 ≤ X)
    (roots : ℕ → Finset ℕ)
    (hcop : ∀ m ∈ Finset.Icc 1 Y₁, ∀ a ∈ roots m, Nat.Coprime a (m ^ 2)) :
    |∑ m ∈ Finset.Icc 1 Y₁, (ArithmeticFunction.moebius m : ℝ) *
        ∑ a ∈ roots m, ((piAP X (m ^ 2) a : ℝ) - discreteLi X / (Nat.totient (m ^ 2) : ℝ))| ≤
      hERH.C * (∑ m ∈ Finset.Icc 1 Y₁, ((roots m).card : ℝ)) *
        Real.sqrt (X : ℝ) * Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2) := by
  calc
    |∑ m ∈ Finset.Icc 1 Y₁, (ArithmeticFunction.moebius m : ℝ) *
        ∑ a ∈ roots m, ((piAP X (m ^ 2) a : ℝ) - discreteLi X / (Nat.totient (m ^ 2) : ℝ))|
        ≤ ∑ m ∈ Finset.Icc 1 Y₁, |(ArithmeticFunction.moebius m : ℝ) *
            ∑ a ∈ roots m, ((piAP X (m ^ 2) a : ℝ) - discreteLi X / (Nat.totient (m ^ 2) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 Y₁,
          ((roots m).card : ℝ) * (hERH.C * Real.sqrt (X : ℝ) *
            Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmY : m ≤ Y₁ := (Finset.mem_Icc.mp hm).2
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := abs_moebius_le_one m
        have hinner : |∑ a ∈ roots m,
            ((piAP X (m ^ 2) a : ℝ) - discreteLi X / (Nat.totient (m ^ 2) : ℝ))| ≤
            ((roots m).card : ℝ) * (hERH.C * Real.sqrt (X : ℝ) *
              Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2)) := by
          calc
            |∑ a ∈ roots m, ((piAP X (m ^ 2) a : ℝ) - discreteLi X / (Nat.totient (m ^ 2) : ℝ))|
                ≤ ∑ a ∈ roots m, |(piAP X (m ^ 2) a : ℝ) - discreteLi X / (Nat.totient (m ^ 2) : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a ∈ roots m, (hERH.C * Real.sqrt (X : ℝ) *
                  Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2)) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hbound := hERH.primeAP_bound X (m ^ 2) a hX (by nlinarith) (hcop m hm a ha)
                have hlog_le : Real.log (((m ^ 2 : ℕ) : ℝ) * (X : ℝ) + 2) ≤
                    Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2) := by
                  apply Real.log_le_log (by positivity)
                  push_cast
                  have hm_real : (m : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hmY
                  have hsq : (m : ℝ) ^ 2 ≤ (Y₁ : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg m) hm_real 2
                  nlinarith
                exact le_trans hbound
                  (mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hERH.C_pos.le (Real.sqrt_nonneg _)))
            _ = ((roots m).card : ℝ) * (hERH.C * Real.sqrt (X : ℝ) *
                  Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        calc
          |(ArithmeticFunction.moebius m : ℝ)| * |∑ a ∈ roots m, _|
              ≤ 1 * (((roots m).card : ℝ) * (hERH.C * Real.sqrt (X : ℝ) *
                  Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2))) := by
                apply mul_le_mul hmu hinner (abs_nonneg _) (by norm_num)
          _ = ((roots m).card : ℝ) * (hERH.C * Real.sqrt (X : ℝ) *
                Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2)) := one_mul _
    _ = hERH.C * (∑ m ∈ Finset.Icc 1 Y₁, ((roots m).card : ℝ)) *
          Real.sqrt (X : ℝ) * Real.log (((Y₁ : ℝ) ^ 2) * (X : ℝ) + 2) := by
        rw [← Finset.sum_mul]; ring

/-- **Master Power-Saving Assembly Theorem (Path 1, Primes & Integers)**:
Combines Range 1 (error `C₁ X^{1 - α₁}`), Range 2 (`B_ρ (2 X / Y₁ + Y₂)` at
`Y₁ = ⌊X^{1/4}⌋₊`, `Y₂ = ⌊X^{7/8}⌋₊`), and Range 3 (`largeSqDivSet_power_saving`
via `ATGTheoremB_Affine`) into a single power-saving exponent
`θ_d = min(α₁, min(1/8, γ_d)) > 0`. -/
theorem power_saving_assembly (hB : ATGTheoremB_Affine) {f : Polynomial ℤ}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree)
    {α₁ C₁ : ℝ} (_hα₁ : 0 < α₁) (hC₁ : 0 ≤ C₁) (B_ρ : ℕ)
    (count mainTerm : ℕ → ℝ)
    (hsieve : ∀ X : ℕ, 16 ≤ X →
      |count X - mainTerm X| ≤
        C₁ * (X : ℝ) ^ (1 - α₁) +
        (B_ρ : ℝ) * (2 * (X : ℝ) / ((⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) +
          ((⌊(X : ℝ) ^ (7 / 8 : ℝ)⌋₊ : ℕ) : ℝ)) +
        ((largeSqDivSet f X (1 / 8)).card : ℝ)) :
    ∃ (X₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ X : ℕ, X₀ ≤ X →
      |count X - mainTerm X| ≤
        K * (X : ℝ) ^ (1 - min α₁ (min (1 / 8 : ℝ) (range3Exponent hB f.natDegree))) := by
  set γ := range3Exponent hB f.natDegree
  set θ := min α₁ (min (1 / 8 : ℝ) γ)
  have hγ_pos : 0 < γ := range3Exponent_pos hB hd
  have hθ_le_α1 : θ ≤ α₁ := min_le_left _ _
  have hθ_le_18 : θ ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ_le_γ : θ ≤ γ := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨X₁, hX₁⟩ := largeSqDivSet_power_saving hB hirr hd
  refine ⟨max 16 X₁, C₁ + 5 * (B_ρ : ℝ) + 4 + 1, by positivity, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hXX1 : X₁ ≤ X := le_trans (le_max_right _ _) hX
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX14_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = (16 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  set Y₁ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set Y₂ := ⌊(X : ℝ) ^ (7 / 8 : ℝ)⌋₊
  have hY₁_ge2 : 2 ≤ Y₁ := Nat.le_floor hX14_ge2
  have hY₁_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (Y₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
    have h2 : (2 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hY₁_ge2
    linarith
  have hY₂_le : (Y₂ : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hterm2a : 2 * (X : ℝ) / (Y₁ : ℝ) ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hY₁_pos : (0 : ℝ) < (Y₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX14_pos : (0 : ℝ) < (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    rw [div_le_iff₀ hY₁_pos]
    have hsplit : (X : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    nlinarith
  have h34_le_78 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have h78_le_θ : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hα1_le_θ : (X : ℝ) ^ (1 - α₁) ≤ (X : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hγ_le_θ : (X : ℝ) ^ (1 - γ) ≤ (X : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hR3 := hX₁ X hXX1
  have hs := hsieve X hX16
  have hBρ_nonneg : (0 : ℝ) ≤ (B_ρ : ℝ) := Nat.cast_nonneg B_ρ
  have hXθ_nonneg : (0 : ℝ) ≤ (X : ℝ) ^ (1 - θ) := by positivity
  calc
    |count X - mainTerm X|
        ≤ C₁ * (X : ℝ) ^ (1 - α₁) +
          (B_ρ : ℝ) * (2 * (X : ℝ) / (Y₁ : ℝ) + (Y₂ : ℝ)) +
          ((largeSqDivSet f X (1 / 8)).card : ℝ) := hs
    _ ≤ C₁ * (X : ℝ) ^ (1 - θ) +
          (B_ρ : ℝ) * (4 * (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (7 / 8 : ℝ)) +
          4 * (X : ℝ) ^ (1 - γ) := by
          have h1 : C₁ * (X : ℝ) ^ (1 - α₁) ≤ C₁ * (X : ℝ) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left hα1_le_θ hC₁
          have h2 : (B_ρ : ℝ) * (2 * (X : ℝ) / (Y₁ : ℝ) + (Y₂ : ℝ)) ≤
              (B_ρ : ℝ) * (4 * (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (7 / 8 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hBρ_nonneg
            linarith
          linarith
    _ ≤ C₁ * (X : ℝ) ^ (1 - θ) +
          5 * (B_ρ : ℝ) * (X : ℝ) ^ (1 - θ) +
          4 * (X : ℝ) ^ (1 - θ) := by
          have h2 : (B_ρ : ℝ) * (4 * (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (7 / 8 : ℝ)) =
              5 * (B_ρ : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by ring
          rw [h2]
          have h2' : 5 * (B_ρ : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) ≤
              5 * (B_ρ : ℝ) * (X : ℝ) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left h78_le_θ (by positivity)
          have h3' : 4 * (X : ℝ) ^ (1 - γ) ≤ 4 * (X : ℝ) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left hγ_le_θ (by norm_num)
          linarith
    _ ≤ (C₁ + 5 * (B_ρ : ℝ) + 4 + 1) * (X : ℝ) ^ (1 - θ) := by nlinarith

end ATGBreakthroughs.Path1
