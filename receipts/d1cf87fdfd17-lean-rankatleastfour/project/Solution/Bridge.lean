import Mathlib
import Solution.Descent
import Solution.RankFour
import Solution.Defs
import Solution.Statement

/-!
# From the rescaled model back to the source's curve

The change of variables `(X, Y) ↦ (u²X, u³Y)` (`u ≠ 0`) is an injective group homomorphism from
`Y² = ∏(X - eᵢ)` to `Y² = ∏(X - u²eᵢ)` (`Solution.scaleHom`). With `u = 1/(m² + 119)` it carries
the integral model of `Solution/RankFour.lean` into the source's Weierstrass model `Defs.E4k` at
`k = k(m)`, so `Solution.rankAtLeastFour : RankAtLeastFour` holds for the source's curve.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace Solution

section scale

variable {K : Type*} [Field K] [DecidableEq K]
variable {W W' : WeierstrassCurve.Affine K} {e₁ e₂ e₃ u : K}

lemma scale_nonsingular (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0) {x y : K}
    (hxy : W.Nonsingular x y) : W'.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [nonsingular_iff'] at hxy ⊢
  obtain ⟨heq, hns⟩ := hxy
  refine ⟨h'.equation.2 ?_, ?_⟩
  · have := h.equation.1 heq; linear_combination u ^ 6 * this
  · rw [h.ha₁, h.ha₂, h.ha₄, h.ha₃] at hns
    rw [h'.ha₁, h'.ha₂, h'.ha₄, h'.ha₃]
    rcases hns with hns | hns
    · left; contrapose! hns
      apply mul_left_cancel₀ (pow_ne_zero 4 hu); linear_combination hns
    · right; contrapose! hns
      apply mul_left_cancel₀ (pow_ne_zero 3 hu); linear_combination hns

/-- `(X, Y) ↦ (u²X, u³Y)` on points, `O ↦ O`. -/
noncomputable def scaleFun (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0) :
    W.Point → W'.Point
  | .zero => .zero
  | .some _ _ hxy => .some _ _ (scale_nonsingular h h' hu hxy)

lemma scale_slope (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0)
    {x₁ x₂ y₁ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    W'.slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * W.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.negY x₂ y₂ := fun hh => hxy ⟨hx, hh⟩
    have hyy := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx hyy
    have hy' : u ^ 3 * y₁ ≠ W'.negY (u ^ 2 * x₁) (u ^ 3 * y₁) := by
      rw [h'.negY]; rw [h.negY] at hy
      intro hh; apply hy; apply mul_left_cancel₀ (pow_ne_zero 3 hu); linear_combination hh
    rw [slope_of_Y_ne rfl hy, slope_of_Y_ne rfl hy', h.negY, h'.negY, h.ha₁, h.ha₂, h.ha₄,
      h'.ha₁, h'.ha₂, h'.ha₄]
    rw [h.negY] at hy
    have hd : y₁ - -y₁ ≠ 0 := sub_ne_zero.2 hy
    have hd' : u ^ 3 * y₁ - -(u ^ 3 * y₁) ≠ 0 := by
      rw [show u ^ 3 * y₁ - -(u ^ 3 * y₁) = u ^ 3 * (y₁ - -y₁) by ring]
      exact mul_ne_zero (pow_ne_zero 3 hu) hd
    field_simp
    ring
  · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun hh => hx (mul_left_cancel₀ (pow_ne_zero 2 hu) hh)
    rw [slope_of_X_ne hx, slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    field_simp

theorem scaleFun_add (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0) (P Q : W.Point) :
    scaleFun h h' hu (P + Q) = scaleFun h h' hu P + scaleFun h h' hu Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · show scaleFun h h' hu (0 + _) = 0 + _
    rw [zero_add, zero_add]
  · show scaleFun h h' hu (_ + 0) = _ + 0
    rw [add_zero, add_zero]
  · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      show (0 : W'.Point) = _
      symm
      apply Point.add_of_Y_eq
      · rw [hxy.1]
      · rw [h'.negY, hxy.2, h.negY]; ring
    · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ = W'.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        rintro ⟨a, b⟩
        apply hxy
        refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) a, ?_⟩
        rw [h.negY]; rw [h'.negY] at b
        exact mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination b)
      rw [Point.add_some hxy]
      show Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
      rw [Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [scale_slope h h' hu h₁.1 h₂.1 hxy]
      simp only [addY, negAddY, addX, WeierstrassCurve.Affine.negY, h.ha₁, h.ha₂, h.ha₃,
        h'.ha₁, h'.ha₂, h'.ha₃]
      constructor <;> ring

/-- The change of variables `(X, Y) ↦ (u²X, u³Y)` as a group homomorphism. -/
noncomputable def scaleHom (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0) :
    W.Point →+ W'.Point where
  toFun := scaleFun h h' hu
  map_zero' := rfl
  map_add' := scaleFun_add h h' hu

theorem scaleHom_injective (h : IsSplit W e₁ e₂ e₃)
    (h' : IsSplit W' (u ^ 2 * e₁) (u ^ 2 * e₂) (u ^ 2 * e₃)) (hu : u ≠ 0) :
    Function.Injective (scaleHom h h' hu) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hPQ
  · rfl
  · exact absurd hPQ.symm (Point.some_ne_zero _)
  · exact absurd hPQ (Point.some_ne_zero _)
  · change Point.some _ _ _ = Point.some _ _ _ at hPQ
    simp only [Point.some.injEq] at hPQ ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) hPQ.1, mul_left_cancel₀ (pow_ne_zero 3 hu) hPQ.2⟩

omit [DecidableEq K] in
/-- The discriminant of `Y² = (X - e₁)(X - e₂)(X - e₃)` is `16((e₁-e₂)(e₁-e₃)(e₂-e₃))²`. -/
lemma IsSplit.Δ_eq (h : IsSplit W e₁ e₂ e₃) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, h.ha₁, h.ha₂, h.ha₃, h.ha₄, h.ha₆]
  ring

end scale

/-! ### The source's curve at `k = k(m)` -/

lemma qd'_ne_zero {α β : ℚ} (hα : α ≠ 0) : (α : Qm) * mK ^ 2 + (β : Qm) ≠ 0 :=
  qd_ne_zero (β := β) hα

lemma U_ne : (mK ^ 2 + 119 : Qm) ≠ 0 := by
  have := qd'_ne_zero (α := 1) (β := 119) one_ne_zero; simpa using this

/-- `u = 1/(m² + 119)`. -/
noncomputable def uInv : Qm := (mK ^ 2 + 119)⁻¹

lemma uInv_ne : uInv ≠ 0 := inv_ne_zero U_ne

lemma uInv_E1 : uInv ^ 2 * E1 = -(Defs.b Defs.kSub * Defs.c Defs.kSub) := by
  rw [E_eq_scaled.1, uInv]; field_simp [U_ne]; rfl

lemma uInv_E2 : uInv ^ 2 * E2 = -(Defs.a Defs.kSub * Defs.c Defs.kSub) := by
  rw [E_eq_scaled.2.1, uInv]; field_simp [U_ne]; rfl

lemma uInv_E3 : uInv ^ 2 * E3 = -(Defs.a Defs.kSub * Defs.b Defs.kSub) := by
  rw [E_eq_scaled.2.2, uInv]; field_simp [U_ne]; rfl

/-- The source's model at `k(m)` is `Y² = (X + bc)(X + ac)(X + ab)`. -/
lemma split_source : IsSplit (Defs.E4k Defs.kSub).toAffine
    (-(Defs.b Defs.kSub * Defs.c Defs.kSub)) (-(Defs.a Defs.kSub * Defs.c Defs.kSub))
    (-(Defs.a Defs.kSub * Defs.b Defs.kSub)) :=
  ⟨rfl, rfl, by show _ = _; simp only [Defs.E4k]; ring, by show _ = _; simp only [Defs.E4k]; ring,
    by show _ = _; simp only [Defs.E4k]; ring⟩

lemma split_source' : IsSplit (Defs.E4k Defs.kSub).toAffine
    (uInv ^ 2 * E1) (uInv ^ 2 * E2) (uInv ^ 2 * E3) := by
  rw [uInv_E1, uInv_E2, uInv_E3]; exact split_source

/-- The injective homomorphism from the integral model `Wm` into `E_{4,k(m)}(ℚ(m))`
(`X ↦ X/(m² + 119)²`, `Y ↦ Y/(m² + 119)³`). -/
noncomputable def toSource : Wm.toAffine.Point →+ Defs.Points :=
  scaleHom split1 split_source' uInv_ne

/-- **Theorem 1 (rank at least four).** `rank E_{4,k(m)}(ℚ(m)) ≥ 4` for the source's curve
`E_{4,k}` at `k = -(m² + 21)/(m² + 119)`; the images of `P, R, S₁, S₂` are independent. -/
theorem rankAtLeastFour : RankAtLeastFour := by
  have li := rank_ge_four_points.map' toSource.toIntLinearMap
    (LinearMap.ker_eq_bot.2 (scaleHom_injective split1 split_source' uInv_ne))
  have := li.cardinal_le_rank
  unfold RankAtLeastFour
  simpa using this

lemma abc_ne : Defs.a Defs.kSub * Defs.b Defs.kSub * Defs.c Defs.kSub ≠ 0 := by
  obtain ⟨ha, hb, hc⟩ := abc_param mK U_ne
  have h1 : (mK ^ 2 - 28 : Qm) ≠ 0 := by
    have := qd'_ne_zero (α := 1) (β := -28) one_ne_zero; simpa [sub_eq_add_neg] using this
  have h2 : (2 * mK ^ 2 - 7 : Qm) ≠ 0 := by
    have := qd'_ne_zero (α := 2) (β := -7) two_ne_zero; simpa [sub_eq_add_neg] using this
  have h3 : (3 * mK ^ 2 - 35 : Qm) ≠ 0 := by
    have := qd'_ne_zero (α := 3) (β := -35) three_ne_zero; simpa [sub_eq_add_neg] using this
  change ta (kOf mK) * tb (kOf mK) * tc (kOf mK) ≠ 0
  rw [ha, hb, hc]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    refine div_ne_zero (mul_ne_zero (by norm_num) ?_) U_ne <;> assumption

/-- The source's equation and its Weierstrass model: `(x, y)` is on
`E_{4,k(m)} : y² = (ax+1)(bx+1)(cx+1)` iff `(abc x, abc y)` is on `Defs.E4k (k(m))`. -/
theorem modelIsSourceCurve : ModelIsSourceCurve := by
  intro x y
  rw [split_source.equation]
  simp only [Defs.OnE4k]
  have hA := abc_ne
  set A := Defs.a Defs.kSub * Defs.b Defs.kSub * Defs.c Defs.kSub with hAdef
  constructor
  · intro hh; rw [hAdef] at hA ⊢; linear_combination (Defs.a Defs.kSub * Defs.b Defs.kSub *
      Defs.c Defs.kSub) ^ 2 * hh
  · intro hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hA)
    rw [hAdef] at hh ⊢; linear_combination hh

/-- The curve is nonsingular over `ℚ(m)`: its discriminant is nonzero. -/
theorem source_discriminant_ne_zero : (Defs.E4k Defs.kSub).Δ ≠ 0 := by
  rw [split_source'.Δ_eq]
  have h := mul_ne_zero hne1 hne2
  have hu := uInv_ne
  have : (uInv ^ 2 * E1 - uInv ^ 2 * E2) * (uInv ^ 2 * E1 - uInv ^ 2 * E3) *
      (uInv ^ 2 * E2 - uInv ^ 2 * E3) = uInv ^ 6 * ((E1 - E2) * (E1 - E3) * (E2 - E3)) := by ring
  rw [this]
  have h23 : E2 - E3 ≠ 0 := by
    intro h0; apply hne2; rw [h0, mul_zero]
  have h12 : (E1 - E2) * (E1 - E3) ≠ 0 := hne1
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 6 hu)
    (mul_ne_zero h12 h23)))

/-- `k(m)` is not a constant: `m ↦ k(m)` is a nonconstant map from the base `ℙ¹`. -/
theorem kSub_nonconstant (q : ℚ) : Defs.kSub ≠ (q : Qm) := by
  intro hq
  have h : (Defs.m ^ 2 + 21 : Qm) + q * (Defs.m ^ 2 + 119) = 0 := by
    have := hq; simp only [Defs.kSub] at this
    rw [neg_div, neg_eq_iff_eq_neg, div_eq_iff U_ne] at this
    linear_combination this
  by_cases h1 : (1 + q : ℚ) = 0
  · have hq1 : q = -1 := by linarith
    rw [hq1] at h; push_cast at h
    have : (-98 : Qm) = 0 := by linear_combination h
    norm_num at this
  · have := qd'_ne_zero (α := 1 + q) (β := 21 + 119 * q) h1
    apply this; push_cast; linear_combination h

end Solution
