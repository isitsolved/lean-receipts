import E19.Basic

/-!
# Operations on the separable cone

These closure proofs adapt Locc.lean to the finite product sum in `E19.Basic`.
-/
noncomputable section
namespace E19
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {m n : Type}

/-- A product of two positive matrices is unentangled. -/
theorem separable_product {α : Matrix m m ℂ} {β : Matrix n n ℂ} (hα : α.PosSemidef)
    (hβ : β.PosSemidef) : Separable (α ⊗ₖ β) :=
  ⟨Unit, inferInstance, fun _ => α, fun _ => β, fun _ => hα, fun _ => hβ, by simp⟩

/-- The zero matrix counts as unentangled. It is the empty sum. -/
theorem Separable.zero : Separable (0 : Matrix (m × n) (m × n) ℂ) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun k => k.elim, fun k => k.elim, by simp⟩

/-- Two unentangled states add up to an unentangled state. -/
theorem Separable.add {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (hσ : Separable σ) : Separable (ρ + σ) := by
  obtain ⟨κ₁, _, α₁, β₁, hα₁, hβ₁, rfl⟩ := hρ
  obtain ⟨κ₂, _, α₂, β₂, hα₂, hβ₂, rfl⟩ := hσ
  refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim α₁ α₂, Sum.elim β₁ β₂, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hα₁ k
    · exact hα₂ k
  · rintro (k | k)
    · exact hβ₁ k
    · exact hβ₂ k
  · exact (Fintype.sum_sum_type fun k => Sum.elim α₁ α₂ k ⊗ₖ Sum.elim β₁ β₂ k).symm

/-- Any finite sum of unentangled states is unentangled. -/
theorem Separable.sum {ι : Type} (s : Finset ι) (ρ : ι → Matrix (m × n) (m × n) ℂ)
    (h : ∀ i ∈ s, Separable (ρ i)) : Separable (∑ i ∈ s, ρ i) :=
  Finset.sum_induction ρ Separable (fun _ _ => Separable.add) Separable.zero h

/-- A multiple of an unentangled state by a number that is not negative is unentangled. -/
theorem Separable.smul {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) {c : ℝ}
    (hc : 0 ≤ c) : Separable ((c : ℂ) • ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => (c : ℂ) • α k, β, fun k => ?_, hβ, ?_⟩
  · exact (hα k).smul (Complex.zero_le_real.mpr hc)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (Matrix.smul_kronecker _ _ _).symm

/-- **Local maps that change the size of a system keep a state unentangled.** Alice applies
`A`, which may take her system to a system of another size, and Bob applies `B`. -/
theorem Separable.map {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (A : Matrix m' m ℂ) (B : Matrix n' n ℂ) :
    Separable ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => A * α k * Aᴴ, fun k => B * β k * Bᴴ,
    fun k => (hα k).mul_mul_conjTranspose_same A,
    fun k => (hβ k).mul_mul_conjTranspose_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem Separable.scale {ρ : Joint m n} (h : Separable ρ) {c : ℝ} (hc : 0 ≤ c) :
    Separable (c • ρ) := by
  rw [← Complex.coe_smul]
  exact h.smul hc

theorem Separable.pos [Fintype m] [Fintype n] {ρ : Joint m n} (h : Separable ρ) : ρ.PosSemidef := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := h
  exact Matrix.posSemidef_sum _ fun i _ => (hα i).kronecker (hβ i)

theorem separable_one [DecidableEq m] [DecidableEq n] : Separable (1 : Joint m n) := by
  simpa using separable_product (Matrix.PosSemidef.one (n := m) (R := ℂ))
    (Matrix.PosSemidef.one (n := n) (R := ℂ))

end E19
