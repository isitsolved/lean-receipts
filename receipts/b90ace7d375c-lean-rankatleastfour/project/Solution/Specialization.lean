import Mathlib

/-!
# Section 4 (cross-check) and Section 5: the specialisations `m₀ = 1/4, 1/5, 4/3`

Finite computations over `ℚ` and `ℤ`. The ones over many cases are done by `decide +kernel`
(named in the paper): the Gusić–Tadić non-square check (`gt_check_quarter`, `gt_check_fifth`,
`gt_check_four_thirds`), the `𝔽₂`-rank of the specialised descent images
(`spec_images_rank_six`), and the point counts (`spec_point_counts`, `spec_gcd_four`).
-/

namespace Solution

/-- The integral model over `ℤ[m]`: `E₁(m) = -160(2m²-7)(3m²-35)`. -/
def E1q (m : ℚ) : ℚ := -160 * (2 * m ^ 2 - 7) * (3 * m ^ 2 - 35)
/-- `E₂(m) = -96(m²-28)(3m²-35)`. -/
def E2q (m : ℚ) : ℚ := -96 * (m ^ 2 - 28) * (3 * m ^ 2 - 35)
/-- `E₃(m) = -60(m²-28)(2m²-7)`. -/
def E3q (m : ℚ) : ℚ := -60 * (m ^ 2 - 28) * (2 * m ^ 2 - 7)

/-- At `m₀ = 1/4`, after scaling by `32²`, the specialised curve is
`Y² = (X + 39212800)(X + 95607936)(X + 11800800)`. -/
theorem spec_curve_quarter :
    32 ^ 2 * E1q (1 / 4) = -39212800 ∧ 32 ^ 2 * E2q (1 / 4) = -95607936 ∧
      32 ^ 2 * E3q (1 / 4) = -11800800 := by
  simp only [E1q, E2q, E3q]; norm_num

/-- At `m₀ = 1/5`, after scaling by `625²`: `(e₁, e₂, e₃) = (-15085600000, -36571680000,
-4534762500)`. -/
theorem spec_curve_fifth :
    625 ^ 2 * E1q (1 / 5) = -15085600000 ∧ 625 ^ 2 * E2q (1 / 5) = -36571680000 ∧
      625 ^ 2 * E3q (1 / 5) = -4534762500 := by
  simp only [E1q, E2q, E3q]; norm_num

/-- At `m₀ = 4/3`, after scaling by `27²`: `(e₁, e₂, e₃) = (-11918880, -54442368, -3950640)`. -/
theorem spec_curve_four_thirds :
    27 ^ 2 * E1q (4 / 3) = -11918880 ∧ 27 ^ 2 * E2q (4 / 3) = -54442368 ∧
      27 ^ 2 * E3q (4 / 3) = -3950640 := by
  simp only [E1q, E2q, E3q]; norm_num

/-! ### The Gusić–Tadić hypothesis -/

/-- The three products `(Eᵢ - Eⱼ)(Eᵢ - Eₗ)` of Section 5 as (content, primes of the content,
irreducible factors `(α, β) ↦ αm² + β`):
`31360 (m²+7)(2m²-7)(3m²-35)(3m²-28)`, `-18816 (m²-28)(m²+7)(2m²-35)(3m²-35)`,
`11760 (m²-28)(2m²-35)(2m²-7)(3m²-28)`. -/
def gtData : List (ℤ × List ℚ × List (ℚ × ℚ)) :=
  [(31360, [2, 5, 7], [(1, 7), (2, -7), (3, -35), (3, -28)]),
   (-18816, [2, 3, 7], [(1, -28), (1, 7), (2, -35), (3, -35)]),
   (11760, [2, 3, 5, 7], [(1, -28), (2, -35), (2, -7), (3, -28)])]

/-- The contents factor as `2⁷·5·7²`, `-2⁷·3·7²`, `2⁴·3·5·7²`. -/
theorem gt_contents :
    (31360 : ℤ) = 2 ^ 7 * 5 * 7 ^ 2 ∧ (-18816 : ℤ) = -(2 ^ 7 * 3 * 7 ^ 2) ∧
      (11760 : ℤ) = 2 ^ 4 * 3 * 5 * 7 ^ 2 := by norm_num

/-- The nonconstant square-free divisors `h ∈ ℤ[m]` of the three products, with both signs:
`± ∏_{p ∈ S} p · ∏_{f ∈ T} f` for `S` a set of primes of the content and `T` a nonempty set of
irreducible factors. `GTCriterion m₀` says that `h(m₀)` is never a square in `ℚ`. -/
def GTCriterion (m₀ : ℚ) : Prop :=
  ∀ d ∈ gtData, ∀ S ∈ d.2.1.sublists, ∀ T ∈ d.2.2.sublists, T ≠ [] →
    ∀ s ∈ ([1, -1] : List ℚ), ¬ IsSquare (s * S.prod * (T.map fun q => q.1 * m₀ ^ 2 + q.2).prod)

/-- There are `960` such signed divisors. -/
theorem gt_divisor_count :
    (gtData.map fun d => 2 * d.2.1.sublists.length * (d.2.2.sublists.length - 1)).sum = 960 := by
  decide

/-- The Gusić–Tadić hypothesis holds at `m₀ = 1/4` (finite computation, `decide +kernel`). -/
theorem gt_check_quarter : GTCriterion (1 / 4) := by
  unfold GTCriterion; decide +kernel

/-- The Gusić–Tadić hypothesis holds at `m₀ = 1/5` (finite computation, `decide +kernel`). -/
theorem gt_check_fifth : GTCriterion (1 / 5) := by
  unfold GTCriterion; decide +kernel

/-- The Gusić–Tadić hypothesis holds at `m₀ = 4/3` (finite computation, `decide +kernel`). -/
theorem gt_check_four_thirds : GTCriterion (4 / 3) := by
  unfold GTCriterion; decide +kernel

/-! ### The specialised descent images at `m₀ = 1/4` (Section 4, cross-check) -/

/-- `e₁, e₂, e₃` of the specialised curve at `m₀ = 1/4` (scaled by `32²`). -/
def se1 : ℚ := -39212800
/-- `e₂` at `m₀ = 1/4`. -/
def se2 : ℚ := -95607936
/-- `e₃` at `m₀ = 1/4`. -/
def se3 : ℚ := -11800800

/-- The `X`-coordinates of `P, R, S₁, S₂` at `m₀ = 1/4` (scaled by `32²`). -/
def sX : Fin 4 → ℚ := ![0, 8822880, -94406400, -11763840]

/-- They are the specialisations of the `X`-coordinates over `ℚ(m)`:
`0`, `36(2m²-7)(3m²-35)`, `-480(m²-28)(2m²-7)`, `-48(2m²-7)(3m²-35)` at `m = 1/4`, times `32²`. -/
theorem sX_spec :
    sX 1 = 32 ^ 2 * (36 * (2 * (1 / 4 : ℚ) ^ 2 - 7) * (3 * (1 / 4) ^ 2 - 35)) ∧
      sX 2 = 32 ^ 2 * (-480 * ((1 / 4 : ℚ) ^ 2 - 28) * (2 * (1 / 4) ^ 2 - 7)) ∧
      sX 3 = 32 ^ 2 * (-48 * (2 * (1 / 4 : ℚ) ^ 2 - 7) * (3 * (1 / 4) ^ 2 - 35)) := by
  simp only [sX, Matrix.cons_val]; norm_num

/-- The specialised points lie on the specialised curve: their `Y`-coordinates are
`32³ Y(1/4)`, and `Y² = (X - e₁)(X - e₂)(X - e₃)`. -/
theorem spec_points_on_curve :
    (32 ^ 3 * (-960 * ((1 / 4 : ℚ) ^ 2 - 28) * (2 * (1 / 4) ^ 2 - 7) * (3 * (1 / 4) ^ 2 - 35))) ^ 2
        = (sX 0 - se1) * (sX 0 - se2) * (sX 0 - se3) ∧
    (32 ^ 3 * (-1176 * (2 * (1 / 4 : ℚ) ^ 2 - 35) * (2 * (1 / 4) ^ 2 - 7) *
        (3 * (1 / 4) ^ 2 - 35))) ^ 2 = (sX 1 - se1) * (sX 1 - se2) * (sX 1 - se3) ∧
    (32 * (98 * (1 / 4 : ℚ)) * sX 2) ^ 2 = (sX 2 - se1) * (sX 2 - se2) * (sX 2 - se3) ∧
    (32 * (98 * (1 / 4 : ℚ)) * sX 3) ^ 2 = (sX 3 - se1) * (sX 3 - se2) * (sX 3 - se3) := by
  simp only [sX, se1, se2, se3, Matrix.cons_val]; norm_num

/-- The descent images `(X - e₁, X - e₂)` of `P, R, S₁, S₂, T₁, T₂` at `m₀ = 1/4`, with
`(e₁ - e₂)(e₁ - e₃)` and `(e₂ - e₁)(e₂ - e₃)` at the 2-torsion points. -/
def specImage : Fin 6 → ℚ × ℚ :=
  ![(sX 0 - se1, sX 0 - se2), (sX 1 - se1, sX 1 - se2), (sX 2 - se1, sX 2 - se2),
    (sX 3 - se1, sX 3 - se2), ((se1 - se2) * (se1 - se3), se1 - se2),
    (se2 - se1, (se2 - se1) * (se2 - se3))]

/-- Section 4: the six images in `(ℚ^*/ℚ^{*2})²` have `𝔽₂`-rank 6, i.e. no nonempty subproduct
is a square in both coordinates (finite computation, `decide +kernel`). -/
theorem spec_images_rank_six :
    ∀ c : Fin 6 → Bool, c ≠ (fun _ => false) →
      ¬ (IsSquare (∏ i, if c i then (specImage i).1 else 1) ∧
        IsSquare (∏ i, if c i then (specImage i).2 else 1)) := by
  decide +kernel

/-! ### Point counts modulo `p` at `m₀ = 1/4` -/

/-- The cubic `(X - e₁)(X - e₂)(X - e₃)` of the specialised curve at `m₀ = 1/4`, over `ℤ`. -/
def specCubic (x : ℤ) : ℤ := (x + 39212800) * (x + 95607936) * (x + 11800800)

/-- `#E(𝔽_p)`: one point at infinity plus the pairs `(x, y) ∈ 𝔽_p²` with
`y² = (x - e₁)(x - e₂)(x - e₃)`. -/
def pointCount (p : ℕ) : ℕ :=
  1 + ((List.range p ×ˢ List.range p).filter fun xy =>
    ((xy.2 : ℤ) ^ 2 - specCubic xy.1) % (p : ℤ) = 0).length

/-- The primes `13 ≤ p ≤ 113` of good reduction: those not dividing
`2 (e₁ - e₂)(e₁ - e₃)(e₂ - e₃)`. -/
def goodPrimes : List ℕ :=
  ((List.range 114).filter fun p => 13 ≤ p ∧ p.Prime ∧
    ¬ (p : ℤ) ∣ 2 * (95607936 - 39212800) * (11800800 - 39212800) * (11800800 - 95607936))

theorem goodPrimes_eq :
    goodPrimes = [13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101,
      103, 107, 109] := by
  decide +kernel

/-- The counts `#E_{1/4}(𝔽_p)` at the good primes `13 ≤ p ≤ 113`. -/
theorem spec_point_counts :
    goodPrimes.map pointCount = [20, 24, 24, 32, 32, 36, 48, 40, 44, 64, 72, 68, 72, 84, 88, 88,
      84, 112, 92, 112, 120, 120] := by
  decide +kernel

/-- Section 5: `gcd #E_{1/4}(𝔽_p) = 4` over the good primes `13 ≤ p ≤ 113`. -/
theorem spec_gcd_four : (goodPrimes.map pointCount).foldr Nat.gcd 0 = 4 := by
  decide +kernel

end Solution
