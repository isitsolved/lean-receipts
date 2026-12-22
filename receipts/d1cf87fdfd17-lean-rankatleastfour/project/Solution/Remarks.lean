import Mathlib
import Solution.Family

/-!
# Remarks 1, 2 and 4, and the numerical data of Section 5

* Remark 2: the involution `σ(k) = -(47k + 12)/(180k + 47)`, its action on the singular values,
  the identity `eᵢ(σk) - eⱼ(σk) = (7/(180k+47))² (eᵢ(k) - eⱼ(k))`, the resulting isomorphism
  `E_{4,k} ≅ E_{4,σ(k)}`, and the second form of the subfamily (twist `D'`).
* Remark 4: no rational `k` makes `D(k)` and `D'(k)` both squares; the genus-one curve
  `w² = 7(m² - 14)(2m² - 21)` has no `ℚ₇`-points.
* Section 5: the specialisations at `m₀ = 1/4, 1/5, 4/3`.
-/

set_option linter.unusedSectionVars false

namespace Solution

variable {F : Type*} [Field F] [CharZero F]

/-! ### Remark 2 -/

/-- The Möbius map `σ(k) = -(47k + 12)/(180k + 47)`. -/
def sigma (k : F) : F := -(47 * k + 12) / (180 * k + 47)

/-- The second twist `D'(k) = 7(19k + 5)(37k + 9)`. -/
def Dp (k : F) : F := 7 * (19 * k + 5) * (37 * k + 9)

/-- `σ` is an involution: `180σ(k) + 47 = 49/(180k + 47)` and `σ(σ(k)) = k`. -/
theorem sigma_involution (k : F) (hk : 180 * k + 47 ≠ 0) :
    180 * sigma k + 47 = 49 / (180 * k + 47) ∧ sigma (sigma k) = k := by
  have hk' : k * 180 + 47 ≠ 0 := by rwa [mul_comm] at hk
  have h1 : 180 * sigma k + 47 = 49 / (180 * k + 47) := by
    simp only [sigma]; field_simp; ring
  refine ⟨h1, ?_⟩
  have h2 : 180 * sigma k + 47 ≠ 0 := by
    rw [h1]; exact div_ne_zero (by norm_num) hk
  have h2' : sigma k * 180 + 47 ≠ 0 := by rwa [mul_comm] at h2
  simp only [sigma] at h2' ⊢
  field_simp
  ring

/-- `σ` swaps the singular values in the pairs `{-1/3, -11/39}`, `{-1/4, -1/8}`,
`{-1/5, -13/55}`. -/
theorem sigma_swaps :
    sigma (-1 / 3 : ℚ) = -11 / 39 ∧ sigma (-11 / 39 : ℚ) = -1 / 3 ∧
      sigma (-1 / 4 : ℚ) = -1 / 8 ∧ sigma (-1 / 8 : ℚ) = -1 / 4 ∧
      sigma (-1 / 5 : ℚ) = -13 / 55 ∧ sigma (-13 / 55 : ℚ) = -1 / 5 := by
  simp only [sigma]; norm_num

/-- The pairs are the root pairs of `e₂ - e₃`, `e₁ - e₂`, `e₃ - e₁`:
`e₂ - e₃ = -(9k+3)(39k+11)`, `e₁ - e₂ = -(64k+16)(16k+2)`, `e₃ - e₁ = (25k+5)(55k+13)`. -/
theorem root_differences (k : F) :
    e2 k - e3 k = -((9 * k + 3) * (39 * k + 11)) ∧
      e1 k - e2 k = -((64 * k + 16) * (16 * k + 2)) ∧
      e3 k - e1 k = (25 * k + 5) * (55 * k + 13) := by
  simp only [e1, e2, e3, ta, tb, tc]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `eᵢ(σk) - eⱼ(σk) = (7/(180k + 47))² (eᵢ(k) - eⱼ(k))`. -/
theorem sigma_differences (k : F) (hk : 180 * k + 47 ≠ 0) :
    e1 (sigma k) - e2 (sigma k) = (7 / (180 * k + 47)) ^ 2 * (e1 k - e2 k) ∧
      e2 (sigma k) - e3 (sigma k) = (7 / (180 * k + 47)) ^ 2 * (e2 k - e3 k) ∧
      e3 (sigma k) - e1 (sigma k) = (7 / (180 * k + 47)) ^ 2 * (e3 k - e1 k) := by
  have hk' : k * 180 + 47 ≠ 0 := by rwa [mul_comm] at hk
  simp only [e1, e2, e3, ta, tb, tc, sigma]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `eᵢ(σk) = μ eᵢ(k) + τ` with `μ = (7/(180k + 47))²` and
`τ = 480(9k + 2)(10k + 3)/(180k + 47)²`, the same `τ` for `i = 1, 2, 3`. -/
theorem sigma_shift (k : F) (hk : 180 * k + 47 ≠ 0) :
    e1 (sigma k) = (7 / (180 * k + 47)) ^ 2 * e1 k + 480 * (9 * k + 2) * (10 * k + 3) /
        (180 * k + 47) ^ 2 ∧
      e2 (sigma k) = (7 / (180 * k + 47)) ^ 2 * e2 k + 480 * (9 * k + 2) * (10 * k + 3) /
        (180 * k + 47) ^ 2 ∧
      e3 (sigma k) = (7 / (180 * k + 47)) ^ 2 * e3 k + 480 * (9 * k + 2) * (10 * k + 3) /
        (180 * k + 47) ^ 2 := by
  have hk' : k * 180 + 47 ≠ 0 := by rwa [mul_comm] at hk
  simp only [e1, e2, e3, ta, tb, tc, sigma]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Remark 2: `(X, Y) ↦ (μX + τ, ν³Y)`, `ν = 7/(180k + 47)`, `μ = ν²`, maps the affine points of
`Y² = ∏(X - eᵢ(k))` bijectively onto those of `Y² = ∏(X - eᵢ(σk))`, so
`E_{4,k} ≅ E_{4,σ(k)}` over `ℚ(k)` (with `ν, τ ∈ ℚ(k)`). -/
theorem sigma_iso (k X Y : F) (hk : 180 * k + 47 ≠ 0) :
    Y ^ 2 = (X - e1 k) * (X - e2 k) * (X - e3 k) ↔
      ((7 / (180 * k + 47)) ^ 3 * Y) ^ 2 =
        ((7 / (180 * k + 47)) ^ 2 * X + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2 -
            e1 (sigma k)) *
          ((7 / (180 * k + 47)) ^ 2 * X + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2 -
            e2 (sigma k)) *
          ((7 / (180 * k + 47)) ^ 2 * X + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2 -
            e3 (sigma k)) := by
  obtain ⟨h1, h2, h3⟩ := sigma_shift k hk
  rw [h1, h2, h3]
  set ν := 7 / (180 * k + 47) with hν
  have hν0 : ν ≠ 0 := div_ne_zero (by norm_num) hk
  have key : ∀ Z : F, (ν ^ 3 * Z) ^ 2 = (ν ^ 3) ^ 2 * Z ^ 2 := fun Z => by ring
  rw [key]
  have hr : (ν ^ 2 * X + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2 -
        (ν ^ 2 * e1 k + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2)) *
      (ν ^ 2 * X + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2 -
        (ν ^ 2 * e2 k + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2)) *
      (ν ^ 2 * X + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2 -
        (ν ^ 2 * e3 k + 480 * (9 * k + 2) * (10 * k + 3) / (180 * k + 47) ^ 2)) =
      (ν ^ 3) ^ 2 * ((X - e1 k) * (X - e2 k) * (X - e3 k)) := by ring
  rw [hr]
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hν0)) h

/-- Remark 2: `D(σk) = (7/(180k + 47))² D'(k)`, so `σ` carries the twist `D` to `D'`. -/
theorem D_sigma (k : F) (hk : 180 * k + 47 ≠ 0) :
    D (sigma k) = (7 / (180 * k + 47)) ^ 2 * Dp k := by
  have hk' : k * 180 + 47 ≠ 0 := by rwa [mul_comm] at hk
  simp only [D, Dp, sigma]; field_simp; ring

/-- Remark 2: on `E_{4,k}`, the points `x = 5/(2b), 3/(4a), -8/(15c)` satisfy `f(x) = D'(k) x²`,
so `(x, √D' x)` lie on `E_{4,k}` over `ℚ(k)(√D')`. -/
theorem second_form_points (k : F) (ha : ta k ≠ 0) (hb : tb k ≠ 0) (hc : tc k ≠ 0) :
    fE k (5 / (2 * tb k)) = Dp k * (5 / (2 * tb k)) ^ 2 ∧
      fE k (3 / (4 * ta k)) = Dp k * (3 / (4 * ta k)) ^ 2 ∧
      fE k (-8 / (15 * tc k)) = Dp k * (-8 / (15 * tc k)) ^ 2 := by
  simp only [fE, Dp, ta, tb, tc] at *
  have ha' : k * 9 + 3 ≠ 0 := by rwa [mul_comm] at ha
  have hb' : k * 25 + 5 ≠ 0 := by rwa [mul_comm] at hb
  have hc' : k * 64 + 16 ≠ 0 := by rwa [mul_comm] at hc
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The second form of the subfamily: `k₂(m) = (63 - 5m²)/(19m² - 259)`. -/
def k2Of (m : F) : F := (63 - 5 * m ^ 2) / (19 * m ^ 2 - 259)

/-- `σ(k(m)) = k₂(m)`: the second form is the image of the first under `σ`. -/
theorem sigma_kOf (m : F) (hu : m ^ 2 + 119 ≠ 0) (hd : 19 * m ^ 2 - 259 ≠ 0) :
    180 * kOf m + 47 = -7 * (19 * m ^ 2 - 259) / (m ^ 2 + 119) ∧ sigma (kOf m) = k2Of m := by
  have hd' : m ^ 2 * 19 - 259 ≠ 0 := by rwa [mul_comm] at hd
  have h1 : 180 * kOf m + 47 = -7 * (19 * m ^ 2 - 259) / (m ^ 2 + 119) := by
    simp only [kOf]; field_simp; ring
  refine ⟨h1, ?_⟩
  simp only [sigma, k2Of]
  rw [h1]
  simp only [kOf]
  field_simp
  ring

/-- `D'(k₂(m)) = (98m/(19m² - 259))²`, so `√D' ∈ ℚ(m)` on the second form. -/
theorem Dp_k2Of (m : F) (hd : 19 * m ^ 2 - 259 ≠ 0) :
    Dp (k2Of m) = (98 * m / (19 * m ^ 2 - 259)) ^ 2 := by
  have hd' : m ^ 2 * 19 - 259 ≠ 0 := by rwa [mul_comm] at hd
  simp only [Dp, k2Of]; field_simp; ring

/-- The second form contains positive `k`: `63/5 < m² < 259/19` gives `k₂(m) > 0`. -/
theorem k2Of_pos (m : ℚ) (h1 : 63 / 5 < m ^ 2) (h2 : m ^ 2 < 259 / 19) : 0 < k2Of m := by
  simp only [k2Of]
  apply div_pos_of_neg_of_neg <;> linarith

/-- The example `m = 18/5`: `k = 45/319` and the triple `{1362/319, 2720/319, 7984/319}`. -/
theorem example_m18_5 :
    k2Of (18 / 5 : ℚ) = 45 / 319 ∧ ta (k2Of (18 / 5 : ℚ)) = 1362 / 319 ∧
      tb (k2Of (18 / 5 : ℚ)) = 2720 / 319 ∧ tc (k2Of (18 / 5 : ℚ)) = 7984 / 319 := by
  simp only [k2Of, ta, tb, tc]; norm_num

/-! ### Remark 4 -/

/-- `D'(k(m)) = 1372 (m² - 14)(2m² - 21)/(m² + 119)²`, `1372 = 2²·7³`. -/
theorem Dp_kOf (m : F) (hu : m ^ 2 + 119 ≠ 0) :
    Dp (kOf m) = 1372 * (m ^ 2 - 14) * (2 * m ^ 2 - 21) / (m ^ 2 + 119) ^ 2 := by
  simp only [Dp, kOf]; field_simp; ring

/-- `-119` is not a square in `ℚ` (the fibre `k = ∞`). -/
theorem neg119_not_square : ¬ IsSquare (-119 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

/-! ### Section 5: the specialisations -/

/-- At `m₀ = 1/4`: `k₀ = -337/1905`, the triple `{894/635, 220/381, 8912/1905}`. -/
theorem spec_quarter_k :
    kOf (1 / 4 : ℚ) = -337 / 1905 ∧ ta (kOf (1 / 4 : ℚ)) = 894 / 635 ∧
      tb (kOf (1 / 4 : ℚ)) = 220 / 381 ∧ tc (kOf (1 / 4 : ℚ)) = 8912 / 1905 := by
  simp only [kOf, ta, tb, tc]; norm_num

end Solution
