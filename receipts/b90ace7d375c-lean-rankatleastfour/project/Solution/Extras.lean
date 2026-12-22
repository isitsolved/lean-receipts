import Mathlib
import Solution.Bridge

/-!
# The bridge is an isomorphism; torsion on the source's curve; the `j`-invariant

* The scaling `(X, Y) ↦ (u²X, u³Y)` is bijective (`scaleHom_surjective`), so the integral model and
  the source's model `Defs.E4k (k(m))` have isomorphic groups of points over `ℚ(m)`.
* The 2-torsion and the absence of 4-torsion hold for `Defs.Points` itself
  (`two_torsion_source`, `no_four_torsion_source`).
* `j(E_{4,k})` as an explicit rational function of `k`, nonconstant (`j_E4k_nonconstant`).
* The constants of the descent table and their square classes (`table_constants`).
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace Solution

section scale

variable {K : Type*} [Field K] [DecidableEq K]
variable {W W' : WeierstrassCurve.Affine K} {e₁ e₂ e₃ u : K}

theorem scaleHom_surjective (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0) :
    Function.Surjective (scaleHom h h' hu) := by
  have hc : ∀ e : K, u⁻¹ ^ 2 * (u ^ 2 * e) = e := fun e => by field_simp
  have h'' : IsSplit W (u⁻¹ ^ 2 * (u ^ 2 * e₁)) (u⁻¹ ^ 2 * (u ^ 2 * e₂))
      (u⁻¹ ^ 2 * (u ^ 2 * e₃)) := by rw [hc, hc, hc]; exact h
  rintro (_ | ⟨X, Y, hXY⟩)
  · exact ⟨0, rfl⟩
  · refine ⟨.some _ _ (scale_nonsingular h' h'' (inv_ne_zero hu) hXY), ?_⟩
    change Point.some _ _ _ = Point.some _ _ _
    simp only [Point.some.injEq]
    constructor <;> field_simp

end scale

/-- `E_{4,k(m)}(ℚ(m))` is isomorphic, as a group, to the integral model. -/
noncomputable def sourceEquiv : Wm.toAffine.Point ≃+ Defs.Points :=
  AddEquiv.ofBijective toSource
    ⟨scaleHom_injective split1 split_source' uInv_ne,
      scaleHom_surjective split1 split_source' uInv_ne⟩

/-- **Lemma 7 (2-torsion), for the source's curve.** The points of `E_{4,k(m)}(ℚ(m))` with
`2g = O` are `O` and the images of `T₁, T₂, T₃`, i.e. `(-bc, 0)`, `(-ac, 0)`, `(-ab, 0)`. -/
theorem two_torsion_source (g : Defs.Points) (hg : 2 • g = 0) :
    g = 0 ∨ g = toSource ptT1 ∨ g = toSource ptT2 ∨ g = toSource ptT3 := by
  obtain ⟨g', rfl⟩ := (sourceEquiv).surjective g
  have hg' : 2 • g' = 0 := by
    apply (sourceEquiv).injective
    rw [map_nsmul, map_zero]; exact hg
  change toSource g' = 0 ∨ toSource g' = _ ∨ _
  rcases two_torsion_eq g' hg' with h | h | h | h <;> subst h
  · exact Or.inl (map_zero _)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- **No 4-torsion, for the source's curve.** `4g = O` implies `2g = O` in `E_{4,k(m)}(ℚ(m))`;
so its 2-primary torsion is `{O, T₁, T₂, T₃} ≅ ℤ/2 × ℤ/2`. -/
theorem no_four_torsion_source (g : Defs.Points) (hg : 2 • (2 • g) = 0) : 2 • g = 0 := by
  obtain ⟨g', rfl⟩ := (sourceEquiv).surjective g
  have hg' : 2 • (2 • g') = 0 := by
    apply (sourceEquiv).injective
    rw [map_nsmul, map_nsmul, map_zero]; exact hg
  rw [← map_nsmul, no_four_torsion g' hg', map_zero]

/-! ### The `j`-invariant -/

/-- `j` of `Y² = (X - e₁)(X - e₂)(X - e₃)` is
`256 (e₁² + e₂² + e₃² - e₁e₂ - e₁e₃ - e₂e₃)³ / ((e₁ - e₂)(e₁ - e₃)(e₂ - e₃))²`. -/
lemma IsSplit.j_eq {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} {e₁ e₂ e₃ : K}
    (h : IsSplit W e₁ e₂ e₃) [WeierstrassCurve.IsElliptic (W : WeierstrassCurve K)] :
    (W : WeierstrassCurve K).j = 256 * (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 - e₁ * e₂ - e₁ * e₃ - e₂ * e₃) ^ 3 /
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have hΔ : (W : WeierstrassCurve K).Δ ≠ 0 :=
    (WeierstrassCurve.isUnit_Δ (W := (W : WeierstrassCurve K))).ne_zero
  have hP : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := by
    intro h0; apply hΔ; rw [h.Δ_eq, h0]; ring
  have h12 : e₁ - e₂ ≠ 0 := fun h0 => hP (by rw [h0]; ring)
  have h13 : e₁ - e₃ ≠ 0 := fun h0 => hP (by rw [h0]; ring)
  have h23 : e₂ - e₃ ≠ 0 := fun h0 => hP (by rw [h0]; ring)
  have hc4 : (W : WeierstrassCurve K).c₄ =
      16 * (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 - e₁ * e₂ - e₁ * e₃ - e₂ * e₃) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, h.ha₁, h.ha₂,
      h.ha₃, h.ha₄]
    ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', h.Δ_eq, hc4]
  field_simp
  ring

lemma split_E4k {F : Type*} [Field F] (k : F) :
    IsSplit (Defs.E4k k).toAffine (-(Defs.b k * Defs.c k)) (-(Defs.a k * Defs.c k))
      (-(Defs.a k * Defs.b k)) :=
  ⟨rfl, rfl, by show _ = _; simp only [Defs.E4k]; ring, by show _ = _; simp only [Defs.E4k]; ring,
    by show _ = _; simp only [Defs.E4k]; ring⟩

instance : (Defs.E4k (0 : ℚ)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  rw [(split_E4k (0 : ℚ)).Δ_eq]; simp only [Defs.a, Defs.b, Defs.c]; norm_num

instance : (Defs.E4k (1 : ℚ)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  rw [(split_E4k (1 : ℚ)).Δ_eq]; simp only [Defs.a, Defs.b, Defs.c]; norm_num

/-- **`j(E_{4,k})` is nonconstant in `k`.** On every elliptic member, `j(E_{4,k})` is the rational
function `256 (e₁² + e₂² + e₃² - e₁e₂ - e₁e₃ - e₂e₃)³ / ((e₁-e₂)(e₁-e₃)(e₂-e₃))²` of `k`
(`e₁ = -bc`, `e₂ = -ac`, `e₃ = -ab`), and it takes different values at `k = 0` and `k = 1`. -/
theorem j_E4k_nonconstant :
    (∀ (F : Type*) [Field F] (k : F) [(Defs.E4k k).IsElliptic],
      (Defs.E4k k).j =
        256 * ((Defs.b k * Defs.c k) ^ 2 + (Defs.a k * Defs.c k) ^ 2 + (Defs.a k * Defs.b k) ^ 2 -
          (Defs.b k * Defs.c k) * (Defs.a k * Defs.c k) -
          (Defs.b k * Defs.c k) * (Defs.a k * Defs.b k) -
          (Defs.a k * Defs.c k) * (Defs.a k * Defs.b k)) ^ 3 /
        ((Defs.a k * Defs.c k - Defs.b k * Defs.c k) * (Defs.a k * Defs.b k - Defs.b k * Defs.c k) *
          (Defs.a k * Defs.b k - Defs.a k * Defs.c k)) ^ 2) ∧
    (Defs.E4k (0 : ℚ)).j ≠ (Defs.E4k (1 : ℚ)).j := by
  refine ⟨fun F _ k _ => ?_, ?_⟩
  · rw [(split_E4k k).j_eq]; ring
  · rw [(split_E4k (0 : ℚ)).j_eq, (split_E4k (1 : ℚ)).j_eq]
    simp only [Defs.a, Defs.b, Defs.c]; norm_num

/-! ### The constants of the descent table -/

/-- The constants of the table in Section 5 and their square classes:
`160 = 10·4²`, `96 = 6·4²`, `196 = 14²`, `84 = 21·2²`, `7840 = 10·28²`, `-672 = -42·4²`,
`112 = 7·4²`, `-2352 = -3·28²`, `31360 = 10·56²`, `-224 = -14·4²`, `224 = 14·4²`,
`-18816 = -6·56²`. -/
theorem table_constants :
    (160 : ℤ) = 10 * 4 ^ 2 ∧ (96 : ℤ) = 6 * 4 ^ 2 ∧ (196 : ℤ) = 14 ^ 2 ∧ (84 : ℤ) = 21 * 2 ^ 2 ∧
    (7840 : ℤ) = 10 * 28 ^ 2 ∧ (-672 : ℤ) = -42 * 4 ^ 2 ∧ (112 : ℤ) = 7 * 4 ^ 2 ∧
    (-2352 : ℤ) = -3 * 28 ^ 2 ∧ (31360 : ℤ) = 10 * 56 ^ 2 ∧ (-224 : ℤ) = -14 * 4 ^ 2 ∧
    (224 : ℤ) = 14 * 4 ^ 2 ∧ (-18816 : ℤ) = -6 * 56 ^ 2 := by
  norm_num

end Solution
