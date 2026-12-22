import Mathlib
import Solution.Jinv

/-!
# The numbered lemmas of the paper, each as one theorem
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace Solution

/-- **Lemma 1.** (i) `(x, y)` is on `E_{4,k(m)} : y² = (ax+1)(bx+1)(cx+1)` iff `(abc x, abc y)` is on
the model; (ii) the same for any scaling `X = u² abc x`, `Y = u³ abc y`, `u ≠ 0`, over any field of
characteristic 0; (iii) the model over `ℚ(m)` is nonsingular; (iv) `k(m)` is not a constant, with
`k(0) = -3/17`, `k(1) = -11/60`. -/
theorem lemma1_model :
    ModelIsSourceCurve ∧
    (∀ (F : Type) [Field F] [CharZero F] (k u x y : F), ta k * tb k * tc k ≠ 0 → u ≠ 0 →
      (y ^ 2 = fE k x ↔
        (u ^ 3 * (ta k * tb k * tc k) * y) ^ 2 =
          (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e1 k) *
            (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e2 k) *
            (u ^ 2 * (ta k * tb k * tc k) * x - u ^ 2 * e3 k))) ∧
    (Defs.E4k Defs.kSub).Δ ≠ 0 ∧
    (∀ q : ℚ, Defs.kSub ≠ (q : Qm)) ∧
    kOf (0 : ℚ) = -3 / 17 ∧ kOf (1 : ℚ) = -11 / 60 :=
  ⟨modelIsSourceCurve, fun _ _ _ k u x y habc hu => model_change k u x y habc hu,
    source_discriminant_ne_zero, kSub_nonconstant, kOf_nonconstant.1, kOf_nonconstant.2⟩

/-- **Lemma 2 (formulas on the subfamily).** Over any field of characteristic 0:
the triple products, `40a + 24b - 15c = 0`, `s² = D(k(m))` and `s = m(k(m)+1)`, the formulas for
`a, b, c` on `k = k(m)`, the points `S₁, S₂, S₃` on `E_{4,k(m)}`; over `ℚ`: positivity for
`m² < 7/2` and the example `m = 1`. -/
theorem lemma2_formulas :
    (∀ (F : Type) [Field F] [CharZero F] (k : F),
      ta k * tb k + 1 = (15 * k + 4) ^ 2 ∧ ta k * tc k + 1 = (24 * k + 7) ^ 2 ∧
        tb k * tc k + 1 = (40 * k + 9) ^ 2) ∧
    (∀ (F : Type) [Field F] [CharZero F] (k : F), 40 * ta k + 24 * tb k - 15 * tc k = 0) ∧
    (∀ (F : Type) [Field F] [CharZero F] (m : F), m ^ 2 + 119 ≠ 0 →
      sOf m ^ 2 = D (kOf m) ∧ sOf m = m * (kOf m + 1)) ∧
    (∀ (F : Type) [Field F] [CharZero F] (m : F), m ^ 2 + 119 ≠ 0 →
      ta (kOf m) = -6 * (m ^ 2 - 28) / (m ^ 2 + 119) ∧
        tb (kOf m) = -10 * (2 * m ^ 2 - 7) / (m ^ 2 + 119) ∧
        tc (kOf m) = -16 * (3 * m ^ 2 - 35) / (m ^ 2 + 119)) ∧
    (∀ (F : Type) [Field F] [CharZero F] (m : F), m ^ 2 + 119 ≠ 0 → 3 * m ^ 2 - 35 ≠ 0 →
      -8 / tc (kOf m) = (m ^ 2 + 119) / (2 * (3 * m ^ 2 - 35)) ∧
        -8 * sOf m / tc (kOf m) = 49 * m / (3 * m ^ 2 - 35) ∧
        (49 * m / (3 * m ^ 2 - 35)) ^ 2 = fE (kOf m) ((m ^ 2 + 119) / (2 * (3 * m ^ 2 - 35)))) ∧
    (∀ (F : Type) [Field F] [CharZero F] (m : F), m ^ 2 + 119 ≠ 0 → m ^ 2 - 28 ≠ 0 →
      -3 / (10 * ta (kOf m)) = (m ^ 2 + 119) / (20 * (m ^ 2 - 28)) ∧
        -3 * sOf m / (10 * ta (kOf m)) = 49 * m / (10 * (m ^ 2 - 28)) ∧
        (49 * m / (10 * (m ^ 2 - 28))) ^ 2 = fE (kOf m) ((m ^ 2 + 119) / (20 * (m ^ 2 - 28)))) ∧
    (∀ (F : Type) [Field F] [CharZero F] (m : F), m ^ 2 + 119 ≠ 0 → 2 * m ^ 2 - 7 ≠ 0 →
      -5 / (12 * tb (kOf m)) = (m ^ 2 + 119) / (24 * (2 * m ^ 2 - 7)) ∧
        -5 * sOf m / (12 * tb (kOf m)) = 49 * m / (12 * (2 * m ^ 2 - 7)) ∧
        (49 * m / (12 * (2 * m ^ 2 - 7))) ^ 2 = fE (kOf m) ((m ^ 2 + 119) / (24 * (2 * m ^ 2 - 7)))) ∧
    (∀ m : ℚ, m ^ 2 < 7 / 2 →
      -1 / 5 < kOf m ∧ kOf m ≤ -3 / 17 ∧ 0 < ta (kOf m) ∧ 0 < tb (kOf m) ∧ 0 < tc (kOf m)) ∧
    (kOf (1 : ℚ) = -11 / 60 ∧ ta (kOf (1 : ℚ)) = 27 / 20 ∧ tb (kOf (1 : ℚ)) = 5 / 12 ∧
      tc (kOf (1 : ℚ)) = 64 / 15) :=
  ⟨fun _ _ _ k => triple_products k, fun _ _ _ k => linear_relation k,
    fun _ _ _ m hu => conic_param m hu, fun _ _ _ m hu => abc_param m hu,
    fun _ _ _ m hu h3 => S1_on_curve m hu h3, fun _ _ _ m hu h1 => S2_on_curve m hu h1,
    fun _ _ _ m hu h2 => S3_on_curve m hu h2, positive_triples, example_m1⟩

/-- **Lemma 3 (three collinear points).** Over any field of characteristic 0, for
`x ∈ {-8/c, -3/(10a), -5/(12b)}` (when defined), `f(x) = D(k) x²`. -/
theorem lemma3_points :
    ∀ (F : Type) [Field F] [CharZero F] (k : F),
      (tc k ≠ 0 → fE k (-8 / tc k) = D k * (-8 / tc k) ^ 2) ∧
      (ta k ≠ 0 → fE k (-3 / (10 * ta k)) = D k * (-3 / (10 * ta k)) ^ 2) ∧
      (tb k ≠ 0 → fE k (-5 / (12 * tb k)) = D k * (-5 / (12 * tb k)) ^ 2) :=
  fun _ _ _ k => ⟨lemma2_S1 k, lemma2_S2 k, lemma2_S3 k⟩

/-- **Lemma 5 (the bridge).** `(X, Y) ↦ (u⁻²X, u⁻³Y)`, `u = m² + 119`, is a group isomorphism
from the integral model onto the source's model `E_{4,k(m)}` over `ℚ(m)`. -/
theorem lemma5_bridge :
    uInv = (mK ^ 2 + 119)⁻¹ ∧
    (∀ (x y : Qm) (h : Wm.toAffine.Nonsingular x y),
      ∃ h' : (Defs.E4k Defs.kSub).toAffine.Nonsingular (uInv ^ 2 * x) (uInv ^ 3 * y),
        toSource (.some x y h) = .some _ _ h') ∧
    Function.Bijective toSource :=
  ⟨rfl, fun _ _ _ => ⟨_, rfl⟩, scaleHom_injective split1 split_source' uInv_ne,
    scaleHom_surjective split1 split_source' uInv_ne⟩

/-- **Proposition (2-primary torsion).** In `E_{4,k(m)}(ℚ(m))` every point of `2`-power order has
order at most 2, and the points of order dividing 2 are `O, T₁, T₂, T₃`, which are distinct; so
the 2-primary torsion is `{O, T₁, T₂, T₃} ≅ ℤ/2 × ℤ/2`. -/
theorem two_primary_torsion :
    (∀ (g : Defs.Points) (n : ℕ), 2 ^ n • g = 0 → 2 • g = 0) ∧
    (∀ g : Defs.Points, 2 • g = 0 →
      g = 0 ∨ g = toSource ptT1 ∨ g = toSource ptT2 ∨ g = toSource ptT3) ∧
    (2 • toSource ptT1 = 0 ∧ 2 • toSource ptT2 = 0 ∧ 2 • toSource ptT3 = 0) ∧
    (toSource ptT1 ≠ 0 ∧ toSource ptT2 ≠ 0 ∧ toSource ptT3 ≠ 0 ∧
      toSource ptT1 ≠ toSource ptT2 ∧ toSource ptT1 ≠ toSource ptT3 ∧
      toSource ptT2 ≠ toSource ptT3) := by
  have inj := scaleHom_injective split1 split_source' uInv_ne
  obtain ⟨h1, h2, h3, h12, h13, h23, n1, n2, n3⟩ := T_order_two
  refine ⟨?_, two_torsion_source, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g n
    induction n generalizing g with
    | zero => intro h; rw [pow_zero, one_smul] at h; rw [h]; exact nsmul_zero 2
    | succ n ih =>
      intro h
      apply no_four_torsion_source
      apply ih
      rw [smul_smul, ← pow_succ]; exact h
  · rw [← map_nsmul, two_nsmul, h1, map_zero]
  · rw [← map_nsmul, two_nsmul, h2, map_zero]
  · rw [← map_nsmul, two_nsmul, h3, map_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact n1 (inj (h.trans (map_zero _).symm))
    · intro h; exact n2 (inj (h.trans (map_zero _).symm))
    · intro h; exact n3 (inj (h.trans (map_zero _).symm))
    · exact fun h => h12 (inj h)
    · exact fun h => h13 (inj h)
    · exact fun h => h23 (inj h)

end Solution
