import Mathlib
import Solution.RankFour
import Solution.Remarks

/-!
# Remark 2: the second form of the subfamily, `k = (63 - 5m²)/(19m² - 259)`

The same proof as `Solution/RankFour.lean`, for the second form (twist `D'`), in its integral model
`Y² = (X - E₁)(X - E₂)(X - E₃)` over `ℚ(m)` with
`E₁ = -160(m² + 7)(3m² - 28)`, `E₂ = 96(m² + 7)(2m² - 35)`, `E₃ = 60(2m² - 35)(3m² - 28)`
(scaling `u = 19m² - 259`). The points: `P ↦ (0, 960(m²+7)(2m²-35)(3m²-28))`,
`R ↦ (36(m²+7)(3m²-28), 1176(m²-28)(m²+7)(3m²-28))`, and the images of `x = 5/(2b)`,
`3/(4a)`, `-8/(15c)`: `S₁' ↦ (-240(m²+7)(2m²-35), 98m·X)`, `S₂' ↦ (120(m²+7)(3m²-28), 98m·X)`,
`S₃' ↦ (32(2m²-35)(3m²-28), 98m·X)`. All declarations live in the namespace `Solution.Second`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain

set_option linter.unusedSimpArgs false

namespace Solution.Second

/-- `E₁ = -160(m² + 7)(3m² - 28)`. -/
noncomputable def E1 : Qm := -160 * qd 1 7 * qd 3 (-28)
/-- `E₂ = 96(m² + 7)(2m² - 35)`. -/
noncomputable def E2 : Qm := 96 * qd 1 7 * qd 2 (-35)
/-- `E₃ = 60(2m² - 35)(3m² - 28)`. -/
noncomputable def E3 : Qm := 60 * qd 2 (-35) * qd 3 (-28)

/-- The curve `E_{4,k(m)}` over `ℚ(m)` in the integral model `Y² = (X - E₁)(X - E₂)(X - E₃)`. -/
noncomputable def Wm : WeierstrassCurve Qm where
  a₁ := 0
  a₂ := -(E1 + E2 + E3)
  a₃ := 0
  a₄ := E1 * E2 + E1 * E3 + E2 * E3
  a₆ := -(E1 * E2 * E3)


/-- The model is the paper's for the second form: `Eᵢ = (19m² - 259)² eᵢ(k₂(m))`,
`k₂(m) = (63 - 5m²)/(19m² - 259)`. -/
theorem E_eq_scaled :
    E1 = (19 * mK ^ 2 - 259) ^ 2 * e1 (k2Of mK) ∧ E2 = (19 * mK ^ 2 - 259) ^ 2 * e2 (k2Of mK) ∧
      E3 = (19 * mK ^ 2 - 259) ^ 2 * e3 (k2Of mK) := by
  have hd : 19 * mK ^ 2 - 259 ≠ 0 := by
    have := qd_ne_zero (α := 19) (β := -259) (by norm_num)
    simpa [qd_eq, sub_eq_add_neg] using this
  have hd' : mK ^ 2 * 19 - 259 ≠ 0 := by rwa [mul_comm] at hd
  simp only [E1, E2, E3, qd_eq, e1, e2, e3, ta, tb, tc, k2Of]; push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma split1 : IsSplit Wm.toAffine E1 E2 E3 := ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma split2 : IsSplit Wm.toAffine E2 E1 E3 := split1.swap

lemma split3 : IsSplit Wm.toAffine E3 E1 E2 :=
  ⟨rfl, rfl, by show -(E1 + E2 + E3) = _; ring, by show E1 * E2 + E1 * E3 + E2 * E3 = _; ring,
    by show -(E1 * E2 * E3) = _; ring⟩

/-! ### Factorisations (Section 5) -/

/-- `(E₁ - E₂)(E₁ - E₃) = 31360 (m² + 7)(2m² - 7)(3m² - 35)(3m² - 28)`. -/
lemma prod1 : (E1 - E2) * (E1 - E3) = prodQ 31360 [(1, 7), (2, -7), (3, -35), (3, -28)] := by
  simp only [prodQ, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring

/-- `(E₂ - E₁)(E₂ - E₃) = -18816 (m² - 28)(m² + 7)(2m² - 35)(3m² - 35)`. -/
lemma prod2 : (E2 - E1) * (E2 - E3) = prodQ (-18816) [(1, -28), (1, 7), (2, -35), (3, -35)] := by
  simp only [prodQ, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring

/-- `(E₃ - E₁)(E₃ - E₂) = 11760 (m² - 28)(2m² - 35)(2m² - 7)(3m² - 28)`. -/
lemma prod3 : (E3 - E1) * (E3 - E2) = prodQ 11760 [(1, -28), (2, -35), (2, -7), (3, -28)] := by
  simp only [prodQ, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring

lemma hne1 : (E1 - E2) * (E1 - E3) ≠ 0 := by
  rw [prod1]; exact prodQ_ne_zero (by norm_num) (by simp)

lemma hne2 : (E2 - E1) * (E2 - E3) ≠ 0 := by
  rw [prod2]; exact prodQ_ne_zero (by norm_num) (by simp)

lemma hne3 : (E3 - E1) * (E3 - E2) ≠ 0 := by
  rw [prod3]; exact prodQ_ne_zero (by norm_num) (by simp)

/-! ### The points -/

/-- `X(P) = 0`. -/
noncomputable def XP : Qm := 0
/-- `Y(P) = -960 (m² - 28)(2m² - 7)(3m² - 35)`. -/
noncomputable def YP : Qm := 960 * qd 1 7 * qd 2 (-35) * qd 3 (-28)
/-- `X(R) = 36 (2m² - 7)(3m² - 35)`. -/
noncomputable def XR : Qm := 36 * qd 1 7 * qd 3 (-28)
/-- `Y(R) = -1176 (2m² - 35)(2m² - 7)(3m² - 35)`. -/
noncomputable def YR : Qm := 1176 * qd 1 (-28) * qd 1 7 * qd 3 (-28)
/-- `X(S₁) = -480 (m² - 28)(2m² - 7)`. -/
noncomputable def XS1 : Qm := -240 * qd 1 7 * qd 2 (-35)
/-- `X(S₂) = -48 (2m² - 7)(3m² - 35)`. -/
noncomputable def XS2 : Qm := 120 * qd 1 7 * qd 3 (-28)
/-- `X(S₃) = -40 (m² - 28)(3m² - 35)`. -/
noncomputable def XS3 : Qm := 32 * qd 2 (-35) * qd 3 (-28)

/-- The slope `98m` of the line `Y = 98m X` through `S₁, S₂, S₃` (it is `y = s x` with
`s = 98m/(m² + 119)` in the original coordinates). -/
theorem P_on : YP ^ 2 = (XP - E1) * (XP - E2) * (XP - E3) := by
  simp only [XP, YP, E1, E2, E3, qd_eq]; ring

theorem R_on : YR ^ 2 = (XR - E1) * (XR - E2) * (XR - E3) := by
  simp only [XR, YR, E1, E2, E3, qd_eq]; push_cast; ring

theorem S1_on : (lam * XS1) ^ 2 = (XS1 - E1) * (XS1 - E2) * (XS1 - E3) := by
  simp only [lam, XS1, E1, E2, E3, qd_eq]; push_cast; ring

theorem S2_on : (lam * XS2) ^ 2 = (XS2 - E1) * (XS2 - E2) * (XS2 - E3) := by
  simp only [lam, XS2, E1, E2, E3, qd_eq]; push_cast; ring

theorem S3_on : (lam * XS3) ^ 2 = (XS3 - E1) * (XS3 - E2) * (XS3 - E3) := by
  simp only [lam, XS3, E1, E2, E3, qd_eq]; push_cast; ring

lemma YP_ne : YP ≠ 0 := by
  simp only [YP]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_ <;>
    exact qd_ne_zero (by norm_num)

lemma YR_ne : YR ≠ 0 := by
  simp only [YR]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_ <;>
    exact qd_ne_zero (by norm_num)

lemma nsP : Wm.toAffine.Nonsingular XP YP := split1.nonsingular_of_Y_ne P_on YP_ne
lemma nsR : Wm.toAffine.Nonsingular XR YR := split1.nonsingular_of_Y_ne R_on YR_ne
lemma nsS1 : Wm.toAffine.Nonsingular XS1 (lam * XS1) :=
  split1.nonsingular_of_Y_ne S1_on (lamX_ne (a := (1, 7)) (b := (2, -35)) (by norm_num)
    (by norm_num) (by norm_num))
lemma nsS2 : Wm.toAffine.Nonsingular XS2 (lam * XS2) :=
  split1.nonsingular_of_Y_ne S2_on (lamX_ne (a := (1, 7)) (b := (3, -28)) (by norm_num)
    (by norm_num) (by norm_num))
lemma nsS3 : Wm.toAffine.Nonsingular XS3 (lam * XS3) :=
  split1.nonsingular_of_Y_ne S3_on (lamX_ne (a := (2, -35)) (b := (3, -28)) (by norm_num)
    (by norm_num) (by norm_num))

/-- `P = (0, 1)` in the integral model. -/
noncomputable def ptP : Wm.toAffine.Point := .some _ _ nsP
/-- `R` in the integral model. -/
noncomputable def ptR : Wm.toAffine.Point := .some _ _ nsR
/-- `S₁ = (-8/c, -8s/c)` in the integral model. -/
noncomputable def ptS1 : Wm.toAffine.Point := .some _ _ nsS1
/-- `S₂ = (-3/(10a), -3s/(10a))` in the integral model. -/
noncomputable def ptS2 : Wm.toAffine.Point := .some _ _ nsS2
/-- `S₃ = (-5/(12b), -5s/(12b))` in the integral model. -/
noncomputable def ptS3 : Wm.toAffine.Point := .some _ _ nsS3

/-- The 2-torsion point `T₁ = (e₁, 0)`. -/
noncomputable def ptT1 : Wm.toAffine.Point := .some _ _ (split1.nonsingular_root hne1)
/-- The 2-torsion point `T₂ = (e₂, 0)`. -/
noncomputable def ptT2 : Wm.toAffine.Point := .some _ _ (split2.nonsingular_root hne2)
/-- The 2-torsion point `T₃ = (e₃, 0)`. -/
noncomputable def ptT3 : Wm.toAffine.Point := .some _ _ (split3.nonsingular_root hne3)

/-! ### `S₁ + S₂ + S₃ = O` -/

lemma XS1_sub_XS2 : XS1 - XS2 = -840 * qd 1 7 * qd 1 (-14) := by
  simp only [XS1, XS2, qd_eq]; push_cast; ring

/-- **Remark 2**: `S₁' + S₂' + S₃' = O` (the three points lie on the line `Y = 98m X`). -/
theorem S_sum : ptS1 + ptS2 + ptS3 = 0 := by
  have hx : XS1 ≠ XS2 := by
    rw [← sub_ne_zero, XS1_sub_XS2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (qd_ne_zero (by norm_num)))
      (qd_ne_zero (by norm_num))
  have hslope : Wm.toAffine.slope XS1 XS2 (lam * XS1) (lam * XS2) = lam := by
    rw [slope_of_X_ne hx, ← mul_sub, mul_div_assoc, div_self (sub_ne_zero.2 hx), mul_one]
  have h12 : ptS1 + ptS2 = -ptS3 := by
    simp only [ptS1, ptS2, ptS3]
    rw [Point.add_of_X_ne hx, Point.neg_some]
    simp only [Point.some.injEq]
    have hX : Wm.toAffine.addX XS1 XS2 lam = XS3 := by
      simp only [addX, Wm, lam, XS1, XS2, XS3, E1, E2, E3, qd_eq]; push_cast; ring
    rw [hslope, addY, negAddY, hX]
    simp only [negY, Wm]
    refine ⟨trivial, ?_⟩
    · simp only [lam, XS1, XS3, qd_eq]; push_cast; ring
  rw [h12, neg_add_cancel]

/-! ### The descent maps -/

/-- First descent coordinate `X - E₁`, read at the valuation `v`. -/
noncomputable def d1 (v : HeightOneSpectrum ℚ[X]) : Wm.toAffine.Point →+ ZMod 2 :=
  descentHom split1 hne1 (parity v) (parity_mul v)

/-- Second descent coordinate `X - E₂`, read at the valuation `v`. -/
noncomputable def d2 (v : HeightOneSpectrum ℚ[X]) : Wm.toAffine.Point →+ ZMod 2 :=
  descentHom split2 hne2 (parity v) (parity_mul v)

/-- The descent map `E(ℚ(m)) → 𝔽₂⁸`: parities of `X - E₁` at `2m²-7, 3m²-35, m²+7, 3m²-28` and of
`X - E₂` at `m²-28, 3m²-35, m²+7, 2m²-35`. -/
noncomputable def descentVec : Wm.toAffine.Point →+ (Fin 8 → ZMod 2) where
  toFun P := ![d1 vA P, d1 vC P, d1 vF P, d1 vG P, d2 vB P, d2 vC P, d2 vF P, d2 vH P]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' P Q := by funext i; fin_cases i <;> simp [map_add]

lemma vec_some {x y : Qm} (h : Wm.toAffine.Nonsingular x y) :
    descentVec (.some x y h) = ![
      descentX (parity vA) E1 E2 E3 x, descentX (parity vC) E1 E2 E3 x,
      descentX (parity vF) E1 E2 E3 x, descentX (parity vG) E1 E2 E3 x,
      descentX (parity vB) E2 E1 E3 x, descentX (parity vC) E2 E1 E3 x,
      descentX (parity vF) E2 E1 E3 x, descentX (parity vH) E2 E1 E3 x] := rfl

/-- `P`. -/
theorem vec_P : descentVec ptP = ![0, 0, 1, 1, 0, 0, 1, 1] := by
  have h1 : XP - E1 = prodQ (160) [(1, 7), (3, -28)] := by
    simp only [prodQ, XP, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  have h2 : XP - E2 = prodQ (-96) [(1, 7), (2, -35)] := by
    simp only [prodQ, XP, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptP, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_prodQ _ h1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_prodQ _ h2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-- `R`. -/
theorem vec_R : descentVec ptR = ![0, 0, 1, 1, 1, 0, 1, 0] := by
  have h1 : XR - E1 = prodQ (196) [(1, 7), (3, -28)] := by
    simp only [prodQ, XR, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  have h2 : XR - E2 = prodQ (-84) [(1, -28), (1, 7)] := by
    simp only [prodQ, XR, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptR, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_prodQ _ h1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_prodQ _ h2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-- `S1`. -/
theorem vec_S1 : descentVec ptS1 = ![0, 0, 1, 0, 0, 0, 1, 1] := by
  have h1 : XS1 - E1 = prodQ (3920) [(1, 7)] := by
    simp only [prodQ, XS1, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  have h2 : XS1 - E2 = prodQ (-336) [(1, 7), (2, -35)] := by
    simp only [prodQ, XS1, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptS1, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_prodQ _ h1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_prodQ _ h2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-- `S2`. -/
theorem vec_S2 : descentVec ptS2 = ![0, 0, 1, 1, 0, 0, 1, 0] := by
  have h1 : XS2 - E1 = prodQ (280) [(1, 7), (3, -28)] := by
    simp only [prodQ, XS2, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  have h2 : XS2 - E2 = prodQ (168) [(1, 0), (1, 7)] := by
    simp only [prodQ, XS2, E1, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptS2, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_prodQ _ h1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_prodQ _ h2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-- `T₁ = (E₁, 0)`: `(E₁ - E₂)(E₁ - E₃) = 31360(m²+7)(2m²-7)(3m²-35)(3m²-28)`,
`E₁ - E₂ = -224(m²+7)(3m²-35)`. -/
theorem vec_T1 : descentVec ptT1 = ![1, 1, 1, 1, 0, 1, 1, 0] := by
  have h2 : E1 - E2 = prodQ (-224) [(1, 7), (3, -35)] := by
    simp only [prodQ, E1, E2, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptT1, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_root_prodQ _ prod1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_prodQ _ h2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-- `T₂ = (E₂, 0)`: `E₂ - E₁ = 224(m²+7)(3m²-35)`,
`(E₂ - E₁)(E₂ - E₃) = -18816(m²-28)(m²+7)(2m²-35)(3m²-35)`. -/
theorem vec_T2 : descentVec ptT2 = ![0, 1, 1, 0, 1, 1, 1, 1] := by
  have h1 : E2 - E1 = prodQ 224 [(1, 7), (3, -35)] := by
    simp only [prodQ, E1, E2, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptT2, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_prodQ _ h1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_root_prodQ _ prod2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-- `T₃ = (E₃, 0)`: `E₃ - E₁ = 140(2m²-7)(3m²-28)`, `E₃ - E₂ = 84(m²-28)(2m²-35)`. -/
theorem vec_T3 : descentVec ptT3 = ![1, 0, 0, 1, 1, 0, 0, 1] := by
  have h1 : E3 - E1 = prodQ 140 [(2, -7), (3, -28)] := by
    simp only [prodQ, E1, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  have h2 : E3 - E2 = prodQ 84 [(1, -28), (2, -35)] := by
    simp only [prodQ, E2, E3, qd_eq, List.map, List.prod_cons, List.prod_nil]; push_cast; ring
  rw [ptT3, vec_some]
  funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    first
    | rw [descentX_prodQ _ h1 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))
    | rw [descentX_prodQ _ h2 (by norm_num) (by simp)]; (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, par_A_A, par_C_C,
      par_F_F, par_G_G, par_B_B, par_H_H] <;>
      (try simp (disch := norm_num) only [par_other]) <;> (try decide))

/-! ### Torsion -/

/-- The 2-torsion of `E(ℚ(m))` is `{O, T₁, T₂, T₃}`. -/
theorem two_torsion_eq (g : Wm.toAffine.Point) (hg : 2 • g = 0) :
    g = 0 ∨ g = ptT1 ∨ g = ptT2 ∨ g = ptT3 := by
  rw [two_nsmul] at hg
  rcases two_torsion split1 g hg with h | ⟨x, hx, rfl, h | h | h⟩
  · exact Or.inl h
  · subst h; exact Or.inr (Or.inl rfl)
  · subst h; exact Or.inr (Or.inr (Or.inl rfl))
  · subst h; exact Or.inr (Or.inr (Or.inr rfl))

/-- `T₁, T₂, T₃` are distinct points of order 2. -/
theorem T_order_two :
    ptT1 + ptT1 = 0 ∧ ptT2 + ptT2 = 0 ∧ ptT3 + ptT3 = 0 ∧ ptT1 ≠ ptT2 ∧ ptT1 ≠ ptT3 ∧
      ptT2 ≠ ptT3 ∧ ptT1 ≠ 0 ∧ ptT2 ≠ 0 ∧ ptT3 ≠ 0 := by
  have h12 : ptT1 ≠ ptT2 := fun h => by
    have := congrArg descentVec h; rw [vec_T1, vec_T2] at this
    exact absurd this (by decide)
  have h13 : ptT1 ≠ ptT3 := fun h => by
    have := congrArg descentVec h; rw [vec_T1, vec_T3] at this
    exact absurd this (by decide)
  have h23 : ptT2 ≠ ptT3 := fun h => by
    have := congrArg descentVec h; rw [vec_T2, vec_T3] at this
    exact absurd this (by decide)
  refine ⟨Point.add_self_of_Y_eq (by simp [negY, Wm]), Point.add_self_of_Y_eq (by simp [negY, Wm]),
    Point.add_self_of_Y_eq (by simp [negY, Wm]), h12, h13, h23, Point.some_ne_zero _,
    Point.some_ne_zero _, Point.some_ne_zero _⟩

/-- No point of `E(ℚ(m))` has order 4: `4g = O` implies `2g = O`. Hence the 2-primary torsion of
`E(ℚ(m))` is `{O, T₁, T₂, T₃} ≅ ℤ/2 × ℤ/2`. -/
theorem no_four_torsion (g : Wm.toAffine.Point) (hg : 2 • (2 • g) = 0) : 2 • g = 0 := by
  rcases two_torsion_eq _ hg with h | h | h | h
  · exact h
  all_goals
    exfalso
    have := congrArg descentVec h
    rw [map_nsmul] at this
    first | rw [vec_T1] at this | rw [vec_T2] at this | rw [vec_T3] at this
    have h2 : ∀ v : Fin 8 → ZMod 2, 2 • v = 0 := fun v => by
      funext i; simp only [Pi.smul_apply, Pi.zero_apply, two_nsmul]
      generalize v i = a; revert a; decide
    rw [h2] at this
    exact absurd this (by decide)

/-! ### The main theorem -/

/-- **Remark 2 (second form)**: `P, R, S₁, S₂` are linearly independent over `ℤ` in `E_{4,k}(ℚ(m))`,
`k = -(m² + 21)/(m² + 119)` (no nontrivial integer relation, hence none modulo torsion). -/
theorem rank_ge_four_points : LinearIndependent ℤ ![ptP, ptR, ptS1, ptS2] := by
  apply linearIndependent_of_descent descentVec
  · intro g hg hg0
    rcases two_torsion_eq g hg with h | h | h | h
    · exact absurd h hg0
    all_goals
      subst h
      first | rw [vec_T1] | rw [vec_T2] | rw [vec_T3]
      decide
  · intro c g hg hsum
    rw [Fin.sum_univ_four] at hsum
    change c 0 • descentVec ptP + c 1 • descentVec ptR + c 2 • descentVec ptS1 +
      c 3 • descentVec ptS2 = descentVec g at hsum
    rw [vec_P, vec_R, vec_S1, vec_S2] at hsum
    rcases two_torsion_eq g hg with h | h | h | h <;> subst h
    · rw [map_zero] at hsum; revert hsum; revert c; decide
    · rw [vec_T1] at hsum; revert hsum; revert c; decide
    · rw [vec_T2] at hsum; revert hsum; revert c; decide
    · rw [vec_T3] at hsum; revert hsum; revert c; decide

/-- **Remark 2 (second form)**, as a statement about the rank: `rank E_{4,k}(ℚ(m)) ≥ 4`, where the rank of
the abelian group `E(ℚ(m))` is its rank as a `ℤ`-module. -/
theorem rank_ge_four : (4 : Cardinal) ≤ Module.rank ℤ Wm.toAffine.Point := by
  have := rank_ge_four_points.cardinal_le_rank
  simpa using this

end Solution.Second
