import Mathlib
import Solution.Extras

/-!
# `j(E_{4,k(m)})` is not a constant of `ℚ(m)`

With `Q = E₁² + E₂² + E₃² - E₁E₂ - E₁E₃ - E₂E₃` and `P = (E₁ - E₂)(E₁ - E₃)(E₂ - E₃)` in the
integral model, `j = 256 Q³/P²`. The valuation at `2m² - 7` gives `v(Q) = 0` and `v(P) = 1`,
so `v(j) = -2`. Every nonzero constant has valuation `0`.
-/

open Polynomial WeierstrassCurve IsDedekindDomain

namespace Solution

instance : (Defs.E4k Defs.kSub).IsElliptic := ⟨isUnit_iff_ne_zero.2 source_discriminant_ne_zero⟩

/-- `Q = 5488 (108m⁸ - 2268m⁶ + 16807m⁴ - 137200m² + 960400)`. -/
noncomputable def Qpol : ℚ[X] :=
  5488 * (108 * X ^ 8 - 2268 * X ^ 6 + 16807 * X ^ 4 - 137200 * X ^ 2 + 960400)

/-- `P = -2634240 (m²-28)(m²+7)(2m²-35)(2m²-7)(3m²-35)(3m²-28)`. -/
noncomputable def Ppol : ℚ[X] :=
  C (-2634240) * quad 1 (-28) * quad 1 7 * quad 2 (-35) * quad 2 (-7) * quad 3 (-35) * quad 3 (-28)

lemma Qpol_not_dvd : ¬ quad 2 (-7) ∣ Qpol := by
  intro hd
  have h : Qpol = quad 2 (-7) *
      (296352 * X ^ 6 - 5186160 * X ^ 4 + 27966848 * X ^ 2 - 278592832) + C 3320525376 := by
    have h2 : (C (2 : ℚ)) = (2 : ℚ[X]) := map_ofNat C 2
    have h7 : (C (7 : ℚ)) = (7 : ℚ[X]) := map_ofNat C 7
    have h3 : (C (3320525376 : ℚ)) = (3320525376 : ℚ[X]) := map_ofNat C 3320525376
    norm_num [Qpol, quad]; rw [h2, h7, h3]; ring
  have : quad 2 (-7) ∣ C (3320525376 : ℚ) := by
    have h2 := dvd_sub hd (dvd_mul_right (quad 2 (-7))
      (296352 * X ^ 6 - 5186160 * X ^ 4 + 27966848 * X ^ 2 - 278592832))
    rwa [h, add_sub_cancel_left] at h2
  exact not_dvd_C prime_A (by norm_num) this

lemma j_source_eq : (Defs.E4k Defs.kSub).j =
    algebraMap ℚ[X] Qm (256 * Qpol ^ 3) / algebraMap ℚ[X] Qm (Ppol ^ 2) := by
  rw [split_source'.j_eq]
  have hu : uInv ^ 12 ≠ 0 := pow_ne_zero _ uInv_ne
  have hQ : (uInv ^ 2 * E1) ^ 2 + (uInv ^ 2 * E2) ^ 2 + (uInv ^ 2 * E3) ^ 2 -
      uInv ^ 2 * E1 * (uInv ^ 2 * E2) - uInv ^ 2 * E1 * (uInv ^ 2 * E3) -
      uInv ^ 2 * E2 * (uInv ^ 2 * E3) = uInv ^ 4 * algebraMap ℚ[X] Qm Qpol := by
    simp only [Qpol, map_mul, map_add, map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X]
    simp only [E1, E2, E3, qd_eq]; push_cast; ring
  have hP : (uInv ^ 2 * E1 - uInv ^ 2 * E2) * (uInv ^ 2 * E1 - uInv ^ 2 * E3) *
      (uInv ^ 2 * E2 - uInv ^ 2 * E3) = uInv ^ 6 * algebraMap ℚ[X] Qm Ppol := by
    simp only [Ppol, map_mul, algebraMap_quad, RatFunc.algebraMap_C]
    simp only [E1, E2, E3, qd_eq]
    have : RatFunc.C (-2634240 : ℚ) = ((-2634240 : ℚ) : Qm) := by
      rw [← RatFunc.algebraMap_C]; simp
    rw [this]; push_cast; ring
  rw [hQ, hP, map_mul, map_pow, map_pow, map_ofNat]
  rw [show 256 * (uInv ^ 4 * algebraMap ℚ[X] Qm Qpol) ^ 3 =
      uInv ^ 12 * (256 * algebraMap ℚ[X] Qm Qpol ^ 3) by ring,
    show (uInv ^ 6 * algebraMap ℚ[X] Qm Ppol) ^ 2 = uInv ^ 12 * algebraMap ℚ[X] Qm Ppol ^ 2 by ring,
    mul_div_mul_left _ _ hu]

/-- **`j(E_{4,k(m)})` is not a constant:** for every `q ∈ ℚ`, `j ≠ q` in `ℚ(m)`. So the curve over
`ℚ(m)` is not isotrivial. -/
theorem j_source_nonconstant (q : ℚ) : (Defs.E4k Defs.kSub).j ≠ (q : Qm) := by
  intro hq
  have hv := congrArg (vA.valuation Qm) hq
  rw [j_source_eq, map_div₀, vA.valuation_of_algebraMap, vA.valuation_of_algebraMap] at hv
  have hQ : vA.intValuation (256 * Qpol ^ 3) = 1 := by
    rw [map_mul, map_pow, HeightOneSpectrum.intValuation_eq_one_iff.2,
      HeightOneSpectrum.intValuation_eq_one_iff.2]
    · simp
    all_goals first
      | (show Qpol ∉ Ideal.span {quad 2 (-7)}
         rw [Ideal.mem_span_singleton]; exact Qpol_not_dvd)
      | (show (256 : ℚ[X]) ∉ Ideal.span {quad 2 (-7)}
         rw [Ideal.mem_span_singleton, (map_ofNat C 256).symm]
         exact not_dvd_C prime_A (by norm_num))
  have hnot : ∀ {γ δ : ℚ}, 2 * δ - (-7) * γ ≠ 0 → vA.intValuation (quad γ δ) = 1 := by
    intro γ δ h
    apply HeightOneSpectrum.intValuation_eq_one_iff.2
    show quad γ δ ∉ Ideal.span {quad 2 (-7)}
    rw [Ideal.mem_span_singleton]; exact quad_not_dvd prime_A h
  have hP : vA.intValuation Ppol = WithZero.exp (-1 : ℤ) := by
    simp only [Ppol, map_mul]
    rw [HeightOneSpectrum.intValuation_eq_one_iff.2, hnot (by norm_num), hnot (by norm_num),
      hnot (by norm_num), vA.intValuation_singleton (quad_ne_zero (by norm_num)) rfl,
      hnot (by norm_num), hnot (by norm_num)]
    · simp
    · show C (-2634240 : ℚ) ∉ Ideal.span {quad 2 (-7)}
      rw [Ideal.mem_span_singleton]; exact not_dvd_C prime_A (by norm_num)
  rw [hQ, map_pow, hP] at hv
  have hc : (q : Qm) = algebraMap ℚ[X] Qm (C q) := by simp
  rw [hc, vA.valuation_of_algebraMap] at hv
  by_cases hq0 : q = 0
  · subst hq0; simp at hv
  · rw [HeightOneSpectrum.intValuation_eq_one_iff.2] at hv
    · rw [← WithZero.exp_nsmul, one_div, ← WithZero.exp_neg, WithZero.exp_eq_one] at hv
      norm_num at hv
    · show C q ∉ Ideal.span {quad 2 (-7)}
      rw [Ideal.mem_span_singleton]; exact not_dvd_C prime_A hq0

end Solution
