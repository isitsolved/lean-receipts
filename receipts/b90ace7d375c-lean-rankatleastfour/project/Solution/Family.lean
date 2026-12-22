import Mathlib

/-!
# The Lee–Inam family `E_{4,k}` and the subfamily `k = -(m² + 21)/(m² + 119)`

Everything here holds over an arbitrary field `F` (for the statements with divisions, under the
stated nonvanishing hypotheses). Notation follows the paper:

* `a = 9k + 3`, `b = 25k + 5`, `c = 64k + 16` (`Solution.ta`, `tb`, `tc`);
* `E_{4,k} : y² = f(x) = (ax + 1)(bx + 1)(cx + 1)` (`Solution.fE`);
* `D(k) = -7(k + 1)(17k + 3)` (`Solution.D`);
* `k(m) = -(m² + 21)/(m² + 119)`, `s(m) = 98m/(m² + 119)` (`Solution.kOf`, `Solution.sOf`).
-/

set_option linter.unusedSectionVars false

namespace Solution

variable {F : Type*} [Field F] [CharZero F]

/-- `a = 9k + 3`. -/
def ta (k : F) : F := 9 * k + 3
/-- `b = 25k + 5`. -/
def tb (k : F) : F := 25 * k + 5
/-- `c = 64k + 16`. -/
def tc (k : F) : F := 64 * k + 16

/-- The right-hand side `f(x) = (ax + 1)(bx + 1)(cx + 1)` of `E_{4,k} : y² = f(x)`. -/
def fE (k x : F) : F := (ta k * x + 1) * (tb k * x + 1) * (tc k * x + 1)

/-- `D(k) = -7 (k + 1)(17k + 3)`. -/
def D (k : F) : F := -7 * (k + 1) * (17 * k + 3)

/-- Section 1: `ab + 1 = (15k + 4)²`, `ac + 1 = (24k + 7)²`, `bc + 1 = (40k + 9)²`. -/
theorem triple_products (k : F) :
    ta k * tb k + 1 = (15 * k + 4) ^ 2 ∧ ta k * tc k + 1 = (24 * k + 7) ^ 2 ∧
      tb k * tc k + 1 = (40 * k + 9) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ta, tb, tc] <;> ring

/-- The linear relation `40a + 24b - 15c = 0`. -/
theorem linear_relation (k : F) : 40 * ta k + 24 * tb k - 15 * tc k = 0 := by
  simp only [ta, tb, tc]; ring

/-- The point `P = (0, 1)` lies on `E_{4,k}`. -/
theorem P_on_curve (k : F) : (1 : F) ^ 2 = fE k 0 := by simp [fE]

/-- The point `R = (3/(40(3k+1)), 7(39k+11)/(40(3k+1)))` lies on `E_{4,k}` (for `3k + 1 ≠ 0`). -/
theorem R_on_curve (k : F) (hk : 3 * k + 1 ≠ 0) :
    (7 * (39 * k + 11) / (40 * (3 * k + 1))) ^ 2 = fE k (3 / (40 * (3 * k + 1))) := by
  have hk' : k * 3 + 1 ≠ 0 := by rwa [mul_comm] at hk
  simp only [fE, ta, tb, tc]
  field_simp
  ring

/-- **Lemma 2** for `x = -8/c`: `f(x) = D(k) x²`. -/
theorem lemma2_S1 (k : F) (hc : tc k ≠ 0) : fE k (-8 / tc k) = D k * (-8 / tc k) ^ 2 := by
  simp only [fE, D, ta, tb, tc] at *
  have hc' : k * 64 + 16 ≠ 0 := by rwa [mul_comm] at hc
  field_simp
  ring

/-- **Lemma 2** for `x = -3/(10a)`: `f(x) = D(k) x²`. -/
theorem lemma2_S2 (k : F) (ha : ta k ≠ 0) :
    fE k (-3 / (10 * ta k)) = D k * (-3 / (10 * ta k)) ^ 2 := by
  simp only [fE, D, ta, tb, tc] at *
  have ha' : k * 9 + 3 ≠ 0 := by rwa [mul_comm] at ha
  field_simp
  ring

/-- **Lemma 2** for `x = -5/(12b)`: `f(x) = D(k) x²`. -/
theorem lemma2_S3 (k : F) (hb : tb k ≠ 0) :
    fE k (-5 / (12 * tb k)) = D k * (-5 / (12 * tb k)) ^ 2 := by
  simp only [fE, D, ta, tb, tc] at *
  have hb' : k * 25 + 5 ≠ 0 := by rwa [mul_comm] at hb
  field_simp
  ring

/-- Lemma 2, the intermediate values for `x = -8/c`: `cx + 1 = -7`, `ax + 1 = -8(k+1)/c`,
`bx + 1 = -8(17k+3)/c`. -/
theorem lemma2_S1_factors (k : F) (hc : tc k ≠ 0) :
    tc k * (-8 / tc k) + 1 = -7 ∧ ta k * (-8 / tc k) + 1 = -8 * (k + 1) / tc k ∧
      tb k * (-8 / tc k) + 1 = -8 * (17 * k + 3) / tc k := by
  simp only [ta, tb, tc] at *
  have h1 : k * 64 + 16 ≠ 0 := by rwa [mul_comm] at hc
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Lemma 2, intermediate values for `x = -3/(10a)`: `ax + 1 = 7/10`,
`bx + 1 = 15(k+1)/(10a)`, `cx + 1 = -6(17k+3)/(10a)`. -/
theorem lemma2_S2_factors (k : F) (ha : ta k ≠ 0) :
    ta k * (-3 / (10 * ta k)) + 1 = 7 / 10 ∧
      tb k * (-3 / (10 * ta k)) + 1 = 15 * (k + 1) / (10 * ta k) ∧
      tc k * (-3 / (10 * ta k)) + 1 = -6 * (17 * k + 3) / (10 * ta k) := by
  simp only [ta, tb, tc] at *
  have h1 : k * 9 + 3 ≠ 0 := by rwa [mul_comm] at ha
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Lemma 2, intermediate values for `x = -5/(12b)`: `bx + 1 = 7/12`,
`ax + 1 = 15(17k+3)/(12b)`, `cx + 1 = -20(k+1)/(12b)`. -/
theorem lemma2_S3_factors (k : F) (hb : tb k ≠ 0) :
    tb k * (-5 / (12 * tb k)) + 1 = 7 / 12 ∧
      ta k * (-5 / (12 * tb k)) + 1 = 15 * (17 * k + 3) / (12 * tb k) ∧
      tc k * (-5 / (12 * tb k)) + 1 = -20 * (k + 1) / (12 * tb k) := by
  simp only [ta, tb, tc] at *
  have h1 : k * 25 + 5 ≠ 0 := by rwa [mul_comm] at hb
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Section 3: in `z = 1/x` the three values `z = -c/8, -10a/3, -12b/5` are roots of
`(z + a)(z + b)(z + c) = D z`. -/
theorem line_roots (k : F) :
    (-tc k / 8 + ta k) * (-tc k / 8 + tb k) * (-tc k / 8 + tc k) = D k * (-tc k / 8) ∧
    (-10 * ta k / 3 + ta k) * (-10 * ta k / 3 + tb k) * (-10 * ta k / 3 + tc k) =
      D k * (-10 * ta k / 3) ∧
    (-12 * tb k / 5 + ta k) * (-12 * tb k / 5 + tb k) * (-12 * tb k / 5 + tc k) =
      D k * (-12 * tb k / 5) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ta, tb, tc, D] <;> ring

/-- Section 3: for arbitrary `a, b, c` the three values `-c/8, -10a/3, -12b/5` have product
`-abc`, and their sum plus `a + b + c` is `-(7/120)(40a + 24b - 15c)`; so the sum is
`-(a + b + c)` exactly when `40a + 24b - 15c = 0`. -/
theorem roots_product_sum (a b c : F) :
    (-c / 8) * (-10 * a / 3) * (-12 * b / 5) = -(a * b * c) ∧
      (-c / 8) + (-10 * a / 3) + (-12 * b / 5) + (a + b + c) =
        -(7 / 120) * (40 * a + 24 * b - 15 * c) ∧
      7 / 3 * a + 7 / 5 * b - 7 / 8 * c = 7 / 120 * (40 * a + 24 * b - 15 * c) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### The parametrisation -/

/-- `k(m) = -(m² + 21)/(m² + 119)`. -/
def kOf (m : F) : F := -(m ^ 2 + 21) / (m ^ 2 + 119)

/-- `s(m) = 98m/(m² + 119)`. -/
def sOf (m : F) : F := 98 * m / (m ^ 2 + 119)

/-- The conic `u² = D(k)`: the line `u = m(k + 1)` through `(k, u) = (-1, 0)` meets it again at
`k = k(m)`, `u = s(m)`. -/
theorem conic_param (m : F) (hu : m ^ 2 + 119 ≠ 0) :
    sOf m ^ 2 = D (kOf m) ∧ sOf m = m * (kOf m + 1) := by
  simp only [sOf, kOf, D]
  constructor <;> field_simp <;> ring

/-- Theorem 1: `a = -6(m² - 28)/(m² + 119)`, `b = -10(2m² - 7)/(m² + 119)`,
`c = -16(3m² - 35)/(m² + 119)` on `k = k(m)`. -/
theorem abc_param (m : F) (hu : m ^ 2 + 119 ≠ 0) :
    ta (kOf m) = -6 * (m ^ 2 - 28) / (m ^ 2 + 119) ∧
      tb (kOf m) = -10 * (2 * m ^ 2 - 7) / (m ^ 2 + 119) ∧
      tc (kOf m) = -16 * (3 * m ^ 2 - 35) / (m ^ 2 + 119) := by
  simp only [ta, tb, tc, kOf]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Theorem 1: `S₁ = (-8/c, -8s/c) = ((m² + 119)/(2(3m² - 35)), 49m/(3m² - 35))` lies on
`E_{4,k(m)}`. -/
theorem S1_on_curve (m : F) (hu : m ^ 2 + 119 ≠ 0) (h3 : 3 * m ^ 2 - 35 ≠ 0) :
    -8 / tc (kOf m) = (m ^ 2 + 119) / (2 * (3 * m ^ 2 - 35)) ∧
      -8 * sOf m / tc (kOf m) = 49 * m / (3 * m ^ 2 - 35) ∧
      (49 * m / (3 * m ^ 2 - 35)) ^ 2 = fE (kOf m) ((m ^ 2 + 119) / (2 * (3 * m ^ 2 - 35))) := by
  have hc : tc (kOf m) = -16 * (3 * m ^ 2 - 35) / (m ^ 2 + 119) := (abc_param m hu).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; field_simp; ring
  · rw [hc]; simp only [sOf]; field_simp; ring
  · have h3' : m ^ 2 * 3 - 35 ≠ 0 := by rwa [mul_comm] at h3
    simp only [fE, ta, tb, tc, kOf]; field_simp; ring

/-- Theorem 1: `S₂ = (-3/(10a), -3s/(10a)) = ((m² + 119)/(20(m² - 28)), 49m/(10(m² - 28)))` lies
on `E_{4,k(m)}`. -/
theorem S2_on_curve (m : F) (hu : m ^ 2 + 119 ≠ 0) (h1 : m ^ 2 - 28 ≠ 0) :
    -3 / (10 * ta (kOf m)) = (m ^ 2 + 119) / (20 * (m ^ 2 - 28)) ∧
      -3 * sOf m / (10 * ta (kOf m)) = 49 * m / (10 * (m ^ 2 - 28)) ∧
      (49 * m / (10 * (m ^ 2 - 28))) ^ 2 =
        fE (kOf m) ((m ^ 2 + 119) / (20 * (m ^ 2 - 28))) := by
  have ha : ta (kOf m) = -6 * (m ^ 2 - 28) / (m ^ 2 + 119) := (abc_param m hu).1
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]; field_simp; ring
  · rw [ha]; simp only [sOf]; field_simp; ring
  · simp only [fE, ta, tb, tc, kOf]; field_simp; ring

/-- Theorem 1: `S₃ = (-5/(12b), -5s/(12b)) = ((m² + 119)/(24(2m² - 7)), 49m/(12(2m² - 7)))` lies
on `E_{4,k(m)}`. -/
theorem S3_on_curve (m : F) (hu : m ^ 2 + 119 ≠ 0) (h2 : 2 * m ^ 2 - 7 ≠ 0) :
    -5 / (12 * tb (kOf m)) = (m ^ 2 + 119) / (24 * (2 * m ^ 2 - 7)) ∧
      -5 * sOf m / (12 * tb (kOf m)) = 49 * m / (12 * (2 * m ^ 2 - 7)) ∧
      (49 * m / (12 * (2 * m ^ 2 - 7))) ^ 2 =
        fE (kOf m) ((m ^ 2 + 119) / (24 * (2 * m ^ 2 - 7))) := by
  have hb : tb (kOf m) = -10 * (2 * m ^ 2 - 7) / (m ^ 2 + 119) := (abc_param m hu).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; field_simp; ring
  · rw [hb]; simp only [sOf]; field_simp; ring
  · have h2' : m ^ 2 * 2 - 7 ≠ 0 := by rwa [mul_comm] at h2
    simp only [fE, ta, tb, tc, kOf]; field_simp; ring

/-! ### The Weierstrass model used in Sections 4–5 -/

/-- The roots `e₁ = -bc`, `e₂ = -ac`, `e₃ = -ab` of the model `Y² = (X - e₁)(X - e₂)(X - e₃)`. -/
def e1 (k : F) : F := -(tb k * tc k)
/-- `e₂ = -ac`. -/
def e2 (k : F) : F := -(ta k * tc k)
/-- `e₃ = -ab`. -/
def e3 (k : F) : F := -(ta k * tb k)

/-- The change of variables `X = u² abc x`, `Y = u³ abc y` (any `u ≠ 0`; the paper uses `u = 1`
in Section 4 and `u = m² + 119` in Section 5) is a bijection from the affine points of
`E_{4,k} : y² = f(x)` onto those of `Y² = (X - u²e₁)(X - u²e₂)(X - u²e₃)` when `abc ≠ 0`. -/
theorem model_change (k u x y : F) (habc : ta k * tb k * tc k ≠ 0) (hu : u ≠ 0) :
    y ^ 2 = fE k x ↔
      (u ^ 3 * (ta k * tb k * tc k) * y) ^ 2 =
        (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e1 k) *
          (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e2 k) *
          (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e3 k) := by
  have key : (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e1 k) *
      (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e2 k) *
      (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e3 k) =
      (u ^ 3 * (ta k * tb k * tc k)) ^ 2 * fE k x := by
    simp only [e1, e2, e3, fE]; ring
  rw [key, mul_pow]
  have h0 : (u ^ 3 * (ta k * tb k * tc k)) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hu) habc)
  rw [← mul_pow]
  constructor
  · intro h; rw [mul_pow, h]
  · intro h
    rw [mul_pow] at h
    exact mul_left_cancel₀ h0 h

/-- For `m² < 7/2` (`m ∈ ℚ`): `-1/5 < k(m) ≤ -3/17` and `a, b, c > 0`. -/
theorem positive_triples (m : ℚ) (hm : m ^ 2 < 7 / 2) :
    -1 / 5 < kOf m ∧ kOf m ≤ -3 / 17 ∧ 0 < ta (kOf m) ∧ 0 < tb (kOf m) ∧ 0 < tc (kOf m) := by
  have hu : (0 : ℚ) < m ^ 2 + 119 := by positivity
  have h0 : (0 : ℚ) ≤ m ^ 2 := sq_nonneg m
  obtain ⟨ha, hb, hc⟩ := abc_param m hu.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [kOf]; rw [lt_div_iff₀ hu]; linarith
  · simp only [kOf]; rw [div_le_iff₀ hu]; linarith
  · rw [ha]; apply div_pos _ hu; linarith
  · rw [hb]; apply div_pos _ hu; linarith
  · rw [hc]; apply div_pos _ hu; linarith

/-- The example `m = 1`: `k = -11/60` and the triple `{27/20, 5/12, 64/15}`. -/
theorem example_m1 :
    kOf (1 : ℚ) = -11 / 60 ∧ ta (kOf (1 : ℚ)) = 27 / 20 ∧ tb (kOf (1 : ℚ)) = 5 / 12 ∧
      tc (kOf (1 : ℚ)) = 64 / 15 := by
  simp only [kOf, ta, tb, tc]; norm_num

/-- `k(0) = -3/17` and `k(1) = -11/60`: the map `m ↦ k(m)` is non-constant. -/
theorem kOf_nonconstant : kOf (0 : ℚ) = -3 / 17 ∧ kOf (1 : ℚ) = -11 / 60 := by
  simp only [kOf]; norm_num

end Solution

namespace Solution

variable {F : Type*} [Field F] [CharZero F]

/-- Section 5: on `k = k(m)`, scaling by `u = m² + 119` gives the integral model
`u²e₁ = -160(2m² - 7)(3m² - 35)`, `u²e₂ = -96(m² - 28)(3m² - 35)`,
`u²e₃ = -60(m² - 28)(2m² - 7)`. -/
theorem integral_roots (m : F) (hu : m ^ 2 + 119 ≠ 0) :
    (m ^ 2 + 119) ^ 2 * e1 (kOf m) = -160 * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35) ∧
      (m ^ 2 + 119) ^ 2 * e2 (kOf m) = -96 * (m ^ 2 - 28) * (3 * m ^ 2 - 35) ∧
      (m ^ 2 + 119) ^ 2 * e3 (kOf m) = -60 * (m ^ 2 - 28) * (2 * m ^ 2 - 7) := by
  simp only [e1, e2, e3, ta, tb, tc, kOf]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The images of `P, R, S₁, S₂, S₃` in the integral model `X = u² abc x`, `Y = u³ abc y`,
`u = m² + 119`, on `k = k(m)`:
`P ↦ (0, -960(m²-28)(2m²-7)(3m²-35))`,
`R ↦ (36(2m²-7)(3m²-35), -1176(2m²-35)(2m²-7)(3m²-35))`,
`S₁ ↦ (-480(m²-28)(2m²-7), 98m·X)`, `S₂ ↦ (-48(2m²-7)(3m²-35), 98m·X)`,
`S₃ ↦ (-40(m²-28)(3m²-35), 98m·X)`. -/
theorem integral_points (m : F) (hu : m ^ 2 + 119 ≠ 0) (h1 : m ^ 2 - 28 ≠ 0)
    (h2 : 2 * m ^ 2 - 7 ≠ 0) (h3 : 3 * m ^ 2 - 35 ≠ 0) :
    let k := kOf m
    let u := m ^ 2 + 119
    let A := ta k * tb k * tc k
    (u ^ 2 * A * 0 = 0 ∧
      u ^ 3 * A * 1 = -960 * (m ^ 2 - 28) * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35)) ∧
    (u ^ 2 * A * (3 / (40 * (3 * k + 1))) = 36 * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35) ∧
      u ^ 3 * A * (7 * (39 * k + 11) / (40 * (3 * k + 1))) =
        -1176 * (2 * m ^ 2 - 35) * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35)) ∧
    (u ^ 2 * A * (-8 / tc k) = -480 * (m ^ 2 - 28) * (2 * m ^ 2 - 7) ∧
      u ^ 3 * A * (-8 * sOf m / tc k) = 98 * m * (-480 * (m ^ 2 - 28) * (2 * m ^ 2 - 7))) ∧
    (u ^ 2 * A * (-3 / (10 * ta k)) = -48 * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35) ∧
      u ^ 3 * A * (-3 * sOf m / (10 * ta k)) =
        98 * m * (-48 * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35))) ∧
    (u ^ 2 * A * (-5 / (12 * tb k)) = -40 * (m ^ 2 - 28) * (3 * m ^ 2 - 35) ∧
      u ^ 3 * A * (-5 * sOf m / (12 * tb k)) =
        98 * m * (-40 * (m ^ 2 - 28) * (3 * m ^ 2 - 35))) := by
  intro k u A
  obtain ⟨ha, hb, hc⟩ := abc_param m hu
  have hk3 : 3 * k + 1 = -2 * (m ^ 2 - 28) / (m ^ 2 + 119) := by
    simp only [k, kOf]; field_simp; ring
  have hk39 : 39 * k + 11 = -14 * (2 * m ^ 2 - 35) / (m ^ 2 + 119) := by
    simp only [k, kOf]; field_simp; ring
  have h2' : m ^ 2 * 2 - 7 ≠ 0 := by rwa [mul_comm] at h2
  have h3' : m ^ 2 * 3 - 35 ≠ 0 := by rwa [mul_comm] at h3
  simp only [A, u, sOf]
  rw [hk3, hk39, ha, hb, hc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp <;> ring

end Solution
