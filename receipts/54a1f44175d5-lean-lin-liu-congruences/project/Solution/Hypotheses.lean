import Solution.GenFun

/-!
# The three classical identities, in textbook form

Statements only, as `Prop` definitions; the proofs are in `Solution.Jacobi`
(`gaussPhi_holds`, `gaussPsi_holds`, `jacobiCube_holds`). Each is a classical special case of
the Jacobi triple product identity. They are stated with Mathlib's `tsum`/`tprod` in the
X-adic (coefficientwise) topology on `ℤ⟦X⟧`. The lemmas below evaluate these sums and products
as the series used in the rest of the project.

* `GaussPhi`:   `φ(-q) · (q²;q²)_∞ = (q;q)_∞²`, with `φ(-q) = 1 + 2 ∑_{n≥1} (-1)^n q^{n²}`;
* `GaussPsi`:   `ψ(q) · (q;q)_∞ = (q²;q²)_∞²`, with `ψ(q) = ∑_{n≥0} q^{n(n+1)/2}`;
* `JacobiCube`: `(q;q)_∞³ = ∑_{n≥0} (-1)^n (2n+1) q^{n(n+1)/2}`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Solution

noncomputable section

/-- Gauss: `(1 + 2 ∑_{n≥1} (-1)^n q^{n²}) · ∏_{n≥1} (1 - q^{2n}) = (∏_{n≥1} (1 - q^n))²`. -/
def GaussPhi : Prop :=
  (1 + 2 * ∑' n : ℕ, (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2)) *
      ∏' n : ℕ, (1 - X ^ (2 * (n + 1)) : ℤ⟦X⟧) =
    (∏' n : ℕ, (1 - X ^ (n + 1) : ℤ⟦X⟧)) ^ 2

/-- Gauss: `(∑_{n≥0} q^{n(n+1)/2}) · ∏_{n≥1} (1 - q^n) = (∏_{n≥1} (1 - q^{2n}))²`. -/
def GaussPsi : Prop :=
  (∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (n + 1) / 2)) * ∏' n : ℕ, (1 - X ^ (n + 1) : ℤ⟦X⟧) =
    (∏' n : ℕ, (1 - X ^ (2 * (n + 1)) : ℤ⟦X⟧)) ^ 2

/-- Jacobi: `(∏_{n≥1} (1 - q^n))³ = ∑_{n≥0} (-1)^n (2n+1) q^{n(n+1)/2}`. -/
def JacobiCube : Prop :=
  (∏' n : ℕ, (1 - X ^ (n + 1) : ℤ⟦X⟧)) ^ 3 =
    ∑' n : ℕ, (-1 : ℤ⟦X⟧) ^ n * (2 * (n : ℤ⟦X⟧) + 1) * X ^ (n * (n + 1) / 2)

/-- The three classical identities together. -/
def Classical : Prop := GaussPhi ∧ GaussPsi ∧ JacobiCube

/-! ## Translation to the internal series -/

theorem hasSum_ser' (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g : ℕ → ℤ) (f : ℕ → ℤ⟦X⟧)
    (hf : ∀ j, f j = C (g j)) : HasSum (fun j => f j * X ^ (e j)) (ser e g) := by
  have h := hasSum_ser e he g
  convert h using 2 with j
  rw [hf j]
  ext n
  rw [coeff_monomial, coeff_C_mul_X_pow]

theorem tsum_VM : ∑' n : ℕ, (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2) = VM :=
  (hasSum_ser' sqe le_sqe _ _ fun j => by simp).tsum_eq

theorem tsum_psi : ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (n + 1) / 2) = psi := by
  have h := hasSum_ser' tri le_tri (fun _ => 1) (fun _ => 1) fun j => by simp
  simp only [one_mul] at h
  exact h.tsum_eq

theorem tsum_jac :
    ∑' n : ℕ, (-1 : ℤ⟦X⟧) ^ n * (2 * (n : ℤ⟦X⟧) + 1) * X ^ (n * (n + 1) / 2) = jac :=
  (hasSum_ser' tri le_tri _ _ fun j => by simp).tsum_eq

theorem hasProd_e2 {g : ℕ → ℤ⟦X⟧} {a : ℤ⟦X⟧} (h : HasProd g a) :
    HasProd (fun i => e2 (g i)) (e2 a) := by
  unfold HasProd at h ⊢
  rw [WithPiTopology.tendsto_iff_coeff_tendsto] at h ⊢
  intro d
  simp_rw [← map_prod]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · simp_rw [coeff_e2_two_mul]; exact h k
  · simp_rw [coeff_e2_odd]; exact tendsto_const_nhds

theorem tprod_F : ∏' n : ℕ, (1 - X ^ (n + 1) : ℤ⟦X⟧) = F :=
  WithPiTopology.tprod_one_sub_X_pow ℤ

theorem tprod_e2F : ∏' n : ℕ, (1 - X ^ (2 * (n + 1)) : ℤ⟦X⟧) = e2 F := by
  have h := hasProd_e2 (WithPiTopology.hasProd_one_sub_X_pow ℤ)
  have hf : (fun i : ℕ => e2 (1 - X ^ (i + 1))) = fun n => (1 - X ^ (2 * (n + 1)) : ℤ⟦X⟧) := by
    funext i; simp [expand_X, pow_mul]
  rw [hf] at h
  exact h.tprod_eq

end

end Solution
