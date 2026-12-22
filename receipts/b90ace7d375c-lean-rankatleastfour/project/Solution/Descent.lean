import Mathlib

/-!
# Complete 2-descent on a curve `Y² = (X - e)(X - e')(X - e'')`

This file proves, for an arbitrary field `K`, the two general facts used in Section 4 of the
paper:

* the 2-descent map `P ↦ (x(P) - e) mod squares` (with the value `(e - e')(e - e'')` at the
  2-torsion point `(e, 0)`) is a group homomorphism `E(K) → K^*/K^{*2}`
  [Silverman, Prop. X.1.4]; we prove it after composing with any "square-class parity"
  `π : K → ZMod 2`, that is any function with `π (a * b) = π a + π b` for `a, b ≠ 0`
  (`Solution.descentHom`);
* the 2-torsion of `E(K)` consists of `O` and the three points `(e, 0)`, `(e', 0)`, `(e'', 0)`
  (`Solution.two_torsion`);
* Lemma 3 of the paper, in the abstract form: if the descent images of `Q₁, …, Qₙ` are
  independent modulo the descent images of the 2-torsion, and the descent map is nonzero on the
  nonzero 2-torsion, then `Q₁, …, Qₙ` are linearly independent over `ℤ`
  (`Solution.linearIndependent_of_descent`).
-/

open Polynomial

namespace Solution

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- The Weierstrass curve `W` is `Y² = (X - e)(X - e')(X - e'')`, i.e. `a₁ = a₃ = 0`,
`a₂ = -(e + e' + e'')`, `a₄ = e e' + e e'' + e' e''`, `a₆ = -e e' e''`. -/
structure IsSplit (W : WeierstrassCurve.Affine K) (e e' e'' : K) : Prop where
  ha₁ : W.a₁ = 0
  ha₃ : W.a₃ = 0
  ha₂ : W.a₂ = -(e + e' + e'')
  ha₄ : W.a₄ = e * e' + e * e'' + e' * e''
  ha₆ : W.a₆ = -(e * e' * e'')

variable {W : WeierstrassCurve.Affine K} {e e' e'' : K}

lemma IsSplit.equation (h : IsSplit W e e' e'') {x y : K} :
    W.Equation x y ↔ y ^ 2 = (x - e) * (x - e') * (x - e'') := by
  rw [equation_iff, h.ha₁, h.ha₃, h.ha₂, h.ha₄, h.ha₆]
  constructor <;> intro hh <;> linear_combination hh

lemma IsSplit.swap (h : IsSplit W e e' e'') : IsSplit W e' e e'' :=
  ⟨h.ha₁, h.ha₃, by rw [h.ha₂]; ring, by rw [h.ha₄]; ring, by rw [h.ha₆]; ring⟩

lemma IsSplit.negY (h : IsSplit W e e' e'') (x y : K) : W.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, h.ha₁, h.ha₃]

/-- A point `(x, y)` with `y ≠ 0` on a split curve is nonsingular (in characteristic `≠ 2`). -/
lemma IsSplit.nonsingular_of_Y_ne (h : IsSplit W e e' e'') [NeZero (2 : K)] {x y : K}
    (hxy : y ^ 2 = (x - e) * (x - e') * (x - e'')) (hy : y ≠ 0) : W.Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨h.equation.2 hxy, Or.inr ?_⟩
  rw [h.ha₁, h.ha₃]
  simpa using And.intro (NeZero.ne (2 : K)) hy

/-- The 2-torsion point `(e, 0)` is nonsingular when `e ≠ e'` and `e ≠ e''`. -/
lemma IsSplit.nonsingular_root (h : IsSplit W e e' e'') (hne : (e - e') * (e - e'') ≠ 0) :
    W.Nonsingular e 0 := by
  rw [nonsingular_iff']
  refine ⟨h.equation.2 (by ring), Or.inl ?_⟩
  rw [h.ha₁, h.ha₂, h.ha₄]
  intro h0
  apply hne
  linear_combination -h0

/-! ### The descent map -/

/-- The value of the descent map at a point with `X`-coordinate `x`, composed with a parity `π`:
`π (x - e)`, or `π ((e - e')(e - e''))` at `x = e`. -/
noncomputable def descentX (π : K → ZMod 2) (e e' e'' x : K) : ZMod 2 := by
  classical
  exact if x = e then π ((e - e') * (e - e'')) else π (x - e)

/-- The descent map `E(K) → ZMod 2`, `O ↦ 0`, `(x, y) ↦ descentX π e e' e'' x`. -/
noncomputable def descentFun (W : WeierstrassCurve.Affine K) (π : K → ZMod 2) (e e' e'' : K) :
    W.Point → ZMod 2
  | .zero => 0
  | .some x _ _ => descentX π e e' e'' x

lemma descentX_of_ne (π : K → ZMod 2) {x : K} (hx : x ≠ e) :
    descentX π e e' e'' x = π (x - e) := by
  simp [descentX, hx]

lemma descentX_self (π : K → ZMod 2) :
    descentX π e e' e'' e = π ((e - e') * (e - e'')) := by
  simp [descentX]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

section addition

variable [DecidableEq K]

/-- The key identity behind complete 2-descent: if the line of slope `L` through `(x₁, y₁)`
meets the curve again at `(x₂, y₂)` and at `x₃ = addX`, then
`(L (e - x₁) + y₁)² = (x₁ - e)(x₂ - e)(x₃ - e)`. -/
lemma line_sq_eq (h : IsSplit W e e' e'') {x₁ x₂ y₁ y₂ : K} (h₁ : W.Equation x₁ y₁)
    (h₂ : W.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (W.slope x₁ x₂ y₁ y₂ * (e - x₁) + y₁) ^ 2 =
      (x₁ - e) * (x₂ - e) * (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) - e) := by
  have key := congrArg (Polynomial.eval e) (W.addPolynomial_slope h₁ h₂ hxy)
  rw [addPolynomial_eq] at key
  simp only [Cubic.toPoly, eval_neg, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    eval_sub] at key
  rw [h.ha₁, h.ha₃, h.ha₂, h.ha₄, h.ha₆] at key
  linear_combination key

theorem descentX_add (h : IsSplit W e e' e'') (hne : (e - e') * (e - e'') ≠ 0)
    (π : K → ZMod 2) (hπ : ∀ a b : K, a ≠ 0 → b ≠ 0 → π (a * b) = π a + π b)
    {x₁ x₂ y₁ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    descentX π e e' e'' (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) =
      descentX π e e' e'' x₁ + descentX π e e' e'' x₂ := by
  have hπ2 : ∀ a : K, a ≠ 0 → π (a * a) = 0 := fun a ha => by
    rw [hπ a a ha ha, zmod2_add_self]
  have hline := line_sq_eq h h₁ h₂ hxy
  set L := W.slope x₁ x₂ y₁ y₂ with hL
  set x₃ := W.addX x₁ x₂ L with hx₃def
  have hx₃ : x₃ = L ^ 2 + e + e' + e'' - x₁ - x₂ := by
    simp only [hx₃def, addX, h.ha₁, h.ha₂]; ring
  have e₁ := h.equation.1 h₁
  have e₂ := h.equation.1 h₂
  by_cases h1e : x₁ = e
  · -- `(x₁, y₁) = (e, 0)`
    have hy₁ : y₁ = 0 := by
      rw [h1e] at e₁; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [e₁]; ring)
    have h2e : x₂ ≠ e := by
      intro h2e
      have hy₂ : y₂ = 0 := by
        rw [h2e] at e₂; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [e₂]; ring)
      exact hxy ⟨h1e.trans h2e.symm, by rw [h.negY, hy₁, hy₂, neg_zero]⟩
    have hx12 : x₁ ≠ x₂ := fun h12 => h2e (h12 ▸ h1e)
    have hLv : L = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx12
    have hsub : x₂ - e ≠ 0 := sub_ne_zero.2 h2e
    have hLm : L * (x₁ - x₂) = y₁ - y₂ := by
      rw [hLv]; field_simp [sub_ne_zero.2 hx12]
    rw [h1e, hy₁] at hLm
    have hL2 : L ^ 2 * (x₂ - e) = (x₂ - e') * (x₂ - e'') := by
      apply mul_left_cancel₀ hsub
      linear_combination (L * (e - x₂) - y₂) * hLm + e₂
    have hprod : (x₂ - e) * (x₃ - e) = (e - e') * (e - e'') := by
      rw [hx₃, h1e]
      linear_combination hL2
    have h3 : x₃ - e ≠ 0 := by
      intro h3; apply hne; rw [← hprod, h3, mul_zero]
    rw [descentX_of_ne π h2e, descentX_of_ne π (sub_ne_zero.1 h3), h1e, descentX_self,
      ← hprod, hπ _ _ hsub h3]
    generalize π (x₂ - e) = A; generalize π (x₃ - e) = B; revert A B; decide
  by_cases h2e : x₂ = e
  · -- `(x₂, y₂) = (e, 0)`
    have hy₂ : y₂ = 0 := by
      rw [h2e] at e₂; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [e₂]; ring)
    have hx12 : x₁ ≠ x₂ := fun h12 => h1e (h12 ▸ h2e)
    have hLv : L = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx12
    have hsub : x₁ - e ≠ 0 := sub_ne_zero.2 h1e
    have hLm : L * (x₁ - x₂) = y₁ - y₂ := by
      rw [hLv]; field_simp [sub_ne_zero.2 hx12]
    rw [h2e, hy₂] at hLm
    have hL1 : L ^ 2 * (x₁ - e) = (x₁ - e') * (x₁ - e'') := by
      apply mul_left_cancel₀ hsub
      linear_combination (L * (x₁ - e) + y₁) * hLm + e₁
    have hprod : (x₁ - e) * (x₃ - e) = (e - e') * (e - e'') := by
      rw [hx₃, h2e]
      linear_combination hL1
    have h3 : x₃ - e ≠ 0 := by
      intro h3; apply hne; rw [← hprod, h3, mul_zero]
    rw [descentX_of_ne π h1e, descentX_of_ne π (sub_ne_zero.1 h3), h2e, descentX_self,
      ← hprod, hπ _ _ hsub h3]
    generalize π (x₁ - e) = A; generalize π (x₃ - e) = B; revert A B; decide
  have hs1 : x₁ - e ≠ 0 := sub_ne_zero.2 h1e
  have hs2 : x₂ - e ≠ 0 := sub_ne_zero.2 h2e
  by_cases h3e : x₃ = e
  · -- the sum is `(e, 0)`
    have hl0 : L * (e - x₁) + y₁ = 0 := by
      have : (L * (e - x₁) + y₁) ^ 2 = 0 := by rw [hline, h3e, sub_self, mul_zero]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hy₁ : y₁ = L * (x₁ - e) := by linear_combination hl0
    have hc : L ^ 2 * (x₁ - e) = (x₁ - e') * (x₁ - e'') := by
      apply mul_left_cancel₀ hs1
      linear_combination e₁ - (L * (x₁ - e) + y₁) * hy₁
    have hprod : (x₁ - e) * (x₂ - e) = (e - e') * (e - e'') := by
      have hL2 : L ^ 2 = x₁ + x₂ - e' - e'' := by linear_combination (hx₃.symm.trans h3e)
      linear_combination hc - (x₁ - e) * hL2
    rw [h3e, descentX_self, descentX_of_ne π h1e, descentX_of_ne π h2e, ← hprod,
      hπ _ _ hs1 hs2]
  · have hs3 : x₃ - e ≠ 0 := sub_ne_zero.2 h3e
    have hl : L * (e - x₁) + y₁ ≠ 0 := by
      intro hl0
      have : (x₁ - e) * (x₂ - e) * (x₃ - e) = 0 := by rw [← hline, hl0]; ring
      exact mul_ne_zero (mul_ne_zero hs1 hs2) hs3 this
    have hsq := hπ2 _ hl
    rw [← pow_two, hline, hπ _ _ (mul_ne_zero hs1 hs2) hs3, hπ _ _ hs1 hs2] at hsq
    rw [descentX_of_ne π h1e, descentX_of_ne π h2e, descentX_of_ne π h3e]
    revert hsq
    generalize π (x₁ - e) = A; generalize π (x₂ - e) = B; generalize π (x₃ - e) = C
    revert A B C; decide

theorem descentFun_add (h : IsSplit W e e' e'') (hne : (e - e') * (e - e'') ≠ 0)
    (π : K → ZMod 2) (hπ : ∀ a b : K, a ≠ 0 → b ≠ 0 → π (a * b) = π a + π b)
    (P Q : W.Point) :
    descentFun W π e e' e'' (P + Q) = descentFun W π e e' e'' P + descentFun W π e e' e'' Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · show descentFun W π e e' e'' (0 + _) = 0 + _
    rw [zero_add, zero_add]
  · show descentFun W π e e' e'' (_ + 0) = _ + 0
    rw [add_zero, add_zero]
  · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      show (0 : ZMod 2) = descentX π e e' e'' x₁ + descentX π e e' e'' x₂
      rw [hxy.1, zmod2_add_self]
    · rw [Point.add_some hxy]
      exact descentX_add h hne π hπ h₁.1 h₂.1 hxy

/-- The 2-descent map (composed with the parity `π`) as a group homomorphism `E(K) → ZMod 2`. -/
noncomputable def descentHom (h : IsSplit W e e' e'') (hne : (e - e') * (e - e'') ≠ 0)
    (π : K → ZMod 2) (hπ : ∀ a b : K, a ≠ 0 → b ≠ 0 → π (a * b) = π a + π b) :
    W.Point →+ ZMod 2 where
  toFun := descentFun W π e e' e''
  map_zero' := rfl
  map_add' := descentFun_add h hne π hπ

lemma descentHom_some (h : IsSplit W e e' e'') (hne : (e - e') * (e - e'') ≠ 0)
    (π : K → ZMod 2) (hπ : ∀ a b : K, a ≠ 0 → b ≠ 0 → π (a * b) = π a + π b)
    {x y : K} (hxy : W.Nonsingular x y) :
    descentHom h hne π hπ (.some x y hxy) = descentX π e e' e'' x := rfl

/-! ### 2-torsion -/

/-- The 2-torsion of `Y² = (X - e)(X - e')(X - e'')`: a point `P` with `P + P = O` is `O` or has
`Y = 0` and `X ∈ {e, e', e''}`. -/
theorem two_torsion (h : IsSplit W e e' e'') [NeZero (2 : K)] (P : W.Point) (hP : P + P = 0) :
    P = 0 ∨ ∃ (x : K) (hx : W.Nonsingular x 0), P = .some x 0 hx ∧ (x = e ∨ x = e' ∨ x = e'') := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl rfl
  right
  by_cases hy : y = W.negY x y
  · rw [h.negY] at hy
    have hy0 : y = 0 := by
      have : (2 : K) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.1 this).resolve_left (NeZero.ne 2)
    subst hy0
    refine ⟨x, hxy, rfl, ?_⟩
    have := h.equation.1 hxy.1
    have h0 : (x - e) * (x - e') * (x - e'') = 0 := by rw [← this]; ring
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.1 h0)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h0))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h0))
  · rw [Point.add_self_of_Y_ne hy] at hP
    exact absurd hP (Point.some_ne_zero _)

end addition

/-! ### Lemma 3: independence from the descent images -/

private lemma two_smul_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    2 • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [this, zero_smul]

/-- **Lemma 3** (abstract form). Let `Φ : G → V` be a homomorphism to an `𝔽₂`-vector space that
is nonzero on every nonzero element of order 2. If for every `c ∈ 𝔽₂ⁿ` and every `g` with
`2g = 0`, `∑ cᵢ Φ(Qᵢ) = Φ(g)` forces `c = 0`, then `Q₁, …, Qₙ` are linearly independent
over `ℤ`. -/
theorem linearIndependent_of_descent {G V ι : Type*} [AddCommGroup G] [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype ι] (Φ : G →+ V) (Q : ι → G)
    (htors : ∀ g : G, 2 • g = 0 → g ≠ 0 → Φ g ≠ 0)
    (hind : ∀ (c : ι → ZMod 2) (g : G), 2 • g = 0 → ∑ i, c i • Φ (Q i) = Φ g → c = 0) :
    LinearIndependent ℤ Q := by
  have h4 : ∀ g : G, 2 • (2 • g) = 0 → 2 • g = 0 := by
    intro g hg
    by_contra hne
    apply htors (2 • g) hg hne
    rw [map_nsmul, two_smul_zmod2]
  have main : ∀ N : ℕ, ∀ n : ι → ℤ, ∑ i, (n i).natAbs = N →
      2 • (∑ i, n i • Q i) = 0 → n = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro n hN hg
    by_cases heven : ∀ i, Even (n i)
    · choose m hm using heven
      have hsum : ∑ i, n i • Q i = 2 • ∑ i, m i • Q i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hm i, add_smul, two_nsmul]
      have h2 : 2 • ∑ i, m i • Q i = 0 := h4 _ (by rw [← hsum]; exact hg)
      by_cases hn0 : n = 0
      · exact hn0
      have hNm : ∑ i, (m i).natAbs < N := by
        have hn' : ∑ i, (n i).natAbs = 2 * ∑ i, (m i).natAbs := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hm i]; omega
        have hpos : 0 < ∑ i, (m i).natAbs := by
          by_contra hz
          apply hn0
          funext i
          have : (m i).natAbs = 0 := by
            have := Finset.sum_eq_zero_iff.1 (Nat.eq_zero_of_not_pos hz) i (Finset.mem_univ _)
            exact this
          simp [hm i, Int.natAbs_eq_zero.1 this]
        omega
      have hm0 := ih _ hNm m rfl h2
      funext i
      simp [hm i, hm0]
    · exfalso
      simp only [not_forall] at heven
      obtain ⟨i, hi⟩ := heven
      have hc := hind (fun i => (n i : ZMod 2)) (∑ i, n i • Q i) hg (by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, Int.cast_smul_eq_zsmul])
      have : ((n i : ℤ) : ZMod 2) = 0 := congrFun hc i
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      exact hi (even_iff_two_dvd.2 (by exact_mod_cast this))
  rw [Fintype.linearIndependent_iff]
  intro n hn i
  have := main _ n rfl (by rw [hn, smul_zero])
  rw [this]; rfl

end Solution
