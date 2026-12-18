import LeanFull.Defs
import LeanFull.Poly

/-!
# The dictionary (Lemma 1 of the note), dehomogenised

Ternary forms are `MvPolynomial (Fin 3) ℝ` in the variables `a = X 0`, `b = X 1`, `c = X 2`.
`res F = F(1, t, t²) ∈ ℝ[t]` is the restriction to the conic `ac = b²` in the chart `x = 1`
(the note's `F̃(x,y) = F(x², xy, y²)` with `t = y/x`). For a form of degree 5, the note's functional
`Λ = [x⁶y⁴]` becomes `p ↦ p.coeff 4`.

`Represents S γ` says: `∑_{v ∈ S} γ_v F(v) = Λ(F̃)` for every quintic form `F`. By Lemma 1 this is
equivalent to `H = ∑_{v∈S} γ_v v^{⊗5}`; `represents_of_entries` proves the direction we need.
-/

open MvPolynomial Finset

namespace Comon

abbrev Pt := Fin 3 → ℝ

/-- Restriction to the conic, dehomogenised: `F ↦ F(1, t, t²)`. -/
noncomputable def res : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval ![1, Polynomial.X, Polynomial.X ^ 2]

/-- `∑_{v ∈ S} γ_v v^{⊗m}` and `hankel m k` agree as functionals on forms of degree `m`:
`∑ γ_v F(v) = [t^k] F(1,t,t²)`. -/
def RepresentsG (m k : ℕ) (S : Finset Pt) (γ : Pt → ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 3) ℝ, F.IsHomogeneous m → ∑ v ∈ S, γ v * eval v F = (res F).coeff k

/-- The case of Theorem 2: order 5, `δ₄`. -/
abbrev Represents (S : Finset Pt) (γ : Pt → ℝ) : Prop := RepresentsG 5 4 S γ

@[simp] lemma res_X0 : res (X 0) = 1 := by simp [res]
@[simp] lemma res_X1 : res (X 1) = Polynomial.X := by simp [res]
@[simp] lemma res_X2 : res (X 2) = Polynomial.X ^ 2 := by simp [res]

lemma res_monomial_prod (d : Fin 3 →₀ ℕ) :
    ∏ k, (![1, Polynomial.X, Polynomial.X ^ 2] k : Polynomial ℝ) ^ d k =
      Polynomial.X ^ (d 1 + 2 * d 2) := by
  simp [Fin.prod_univ_three, ← pow_mul, ← pow_add, mul_comm]

/-- Entry of `v^{⊗5}` at the index tuple with `a` zeros, then `b` ones, then `c` twos. -/
def tuple {m : ℕ} (a b : ℕ) (l : Fin m) : Fin 3 :=
  if (l : ℕ) < a then 0 else if (l : ℕ) < a + b then 1 else 2

lemma prod_tuple {m : ℕ} (v : Pt) (a b c : ℕ) (h : a + b + c = m) :
    ∏ l : Fin m, v (tuple a b l) = v 0 ^ a * v 1 ^ b * v 2 ^ c := by
  have key : ∏ l : Fin m, v (tuple a b l) =
      ∏ m ∈ range (a + (b + c)),
        v (if m < a then 0 else if m < a + b then 1 else 2) := by
    rw [show a + (b + c) = m by omega, ← Fin.prod_univ_eq_prod_range]
    rfl
  rw [key, prod_range_add, prod_range_add]
  have h1 : ∏ x ∈ range a, v (if x < a then 0 else if x < a + b then 1 else 2) = v 0 ^ a := by
    rw [Finset.prod_congr rfl (g := fun _ => v 0), prod_const, card_range]
    intro x hx; simp [mem_range.mp hx]
  have h2 : ∏ x ∈ range b, v (if a + x < a then 0 else if a + x < a + b then 1 else 2) = v 1 ^ b := by
    rw [Finset.prod_congr rfl (g := fun _ => v 1), prod_const, card_range]
    intro x hx; have := mem_range.mp hx; simp [this]
  have h3 : ∏ x ∈ range c,
      v (if a + (b + x) < a then 0 else if a + (b + x) < a + b then 1 else 2) = v 2 ^ c := by
    rw [Finset.prod_congr rfl (g := fun _ => v 2), prod_const, card_range]
    intro x _
    have e1 : ¬ a + (b + x) < a := by omega
    have e2 : ¬ a + (b + x) < a + b := by omega
    simp [e1, e2]
  rw [h1, h2, h3]; ring

lemma sum_tuple {m : ℕ} (a b c : ℕ) (h : a + b + c = m) :
    ∑ l : Fin m, (tuple a b l : ℕ) = b + 2 * c := by
  have key : ∑ l : Fin m, (tuple a b l : ℕ) =
      ∑ m ∈ range (a + (b + c)),
        ((if m < a then 0 else if m < a + b then 1 else 2 : Fin 3) : ℕ) := by
    rw [show a + (b + c) = m by omega, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [key, sum_range_add, sum_range_add]
  have h1 : ∑ x ∈ range a, ((if x < a then 0 else if x < a + b then 1 else 2 : Fin 3) : ℕ) = 0 := by
    apply Finset.sum_eq_zero; intro x hx; simp [mem_range.mp hx]
  have h2 : ∑ x ∈ range b,
      ((if a + x < a then 0 else if a + x < a + b then 1 else 2 : Fin 3) : ℕ) = b := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    intro x hx; have := mem_range.mp hx; simp [this]
  have h3 : ∑ x ∈ range c,
      ((if a + (b + x) < a then 0 else if a + (b + x) < a + b then 1 else 2 : Fin 3) : ℕ) = 2 * c := by
    rw [Finset.sum_congr rfl (g := fun _ => 2)]
    · simp [mul_comm]
    intro x _
    have e1 : ¬ a + (b + x) < a := by omega
    have e2 : ¬ a + (b + x) < a + b := by omega
    simp [e1, e2]
  rw [h1, h2, h3]; ring

/-- From the entries to the monomials (Lemma 1, one direction). -/
lemma monomial_eq_of_entries {m k : ℕ} (S : Finset Pt) (γ : Pt → ℝ)
    (h : ∀ i : Fin m → Fin 3, hankel m k i = ∑ v ∈ S, γ v * ∏ l, v (i l))
    (a b c : ℕ) (habc : a + b + c = m) :
    ∑ v ∈ S, γ v * (v 0 ^ a * v 1 ^ b * v 2 ^ c) = if b + 2 * c = k then 1 else 0 := by
  have := h (tuple a b)
  simp only [prod_tuple _ a b c habc] at this
  rw [← this, hankel, sum_tuple a b c habc]

/-- Lemma 1 (Dictionary), the direction used: a decomposition of `H` represents `Λ`. -/
theorem represents_of_entries {m k : ℕ} (S : Finset Pt) (γ : Pt → ℝ)
    (h : ∀ i : Fin m → Fin 3, hankel m k i = ∑ v ∈ S, γ v * ∏ l, v (i l)) : RepresentsG m k S γ := by
  intro F hF
  have hdeg : ∀ d ∈ F.support, d 0 + d 1 + d 2 = m := by
    intro d hd
    have := hF (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have lhs : ∑ v ∈ S, γ v * eval v F =
      ∑ d ∈ F.support, F.coeff d * ∑ v ∈ S, γ v * (v 0 ^ d 0 * v 1 ^ d 1 * v 2 ^ d 2) := by
    simp only [eval_eq', Fin.prod_univ_three, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro d _; apply sum_congr rfl; intro v _; ring
  have rhs : (res F).coeff k = ∑ d ∈ F.support, F.coeff d * (if d 1 + 2 * d 2 = k then 1 else 0) := by
    rw [res, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
    apply sum_congr rfl; intro d _
    rw [res_monomial_prod, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    congr 1
    by_cases hd : d 1 + 2 * d 2 = k
    · simp [hd]
    · simp [hd, Ne.symm hd]
  rw [lhs, rhs]
  apply sum_congr rfl; intro d hd
  rw [monomial_eq_of_entries S γ h _ _ _ (hdeg d hd)]

/-- If a quintic vanishes on every point of a representing set, `Λ` vanishes on it. -/
lemma coeff_eq_zero_of_vanish {m k : ℕ} {S : Finset Pt} {γ : Pt → ℝ} (hS : RepresentsG m k S γ)
    {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous m) (hv : ∀ v ∈ S, eval v F = 0) :
    (res F).coeff k = 0 := by
  rw [← hS F hF]
  exact sum_eq_zero fun v hv' => by rw [hv v hv', mul_zero]

lemma coeff_four_eq_zero {S : Finset Pt} {γ : Pt → ℝ} (hS : Represents S γ)
    {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous 5) (hv : ∀ v ∈ S, eval v F = 0) :
    (res F).coeff 4 = 0 :=
  coeff_eq_zero_of_vanish hS hF hv

end Comon
