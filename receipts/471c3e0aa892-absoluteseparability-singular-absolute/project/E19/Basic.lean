import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Absolute separability and absolute PPT

The finite-sum definition and the partial transpose convention follow
Locc.lean and WernerPair.lean. No trace normalization
is built into either cone. Density matrices are specified separately.
-/
noncomputable section
namespace E19
open Matrix
open scoped ComplexOrder Kronecker
abbrev Joint (m n : Type) := Matrix (m × n) (m × n) ℂ

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def Separable (ρ : Joint m n) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ),
    (∀ k, (α k).PosSemidef) ∧ (∀ k, (β k).PosSemidef) ∧ ρ = ∑ k, α k ⊗ₖ β k

def pt (X : Joint m n) : Joint m n :=
  Matrix.of fun i j => X (i.1,j.2) (j.1,i.2)

omit [DecidableEq m] [DecidableEq n] in
theorem separable_ppt {X : Joint m n} (h : Separable X) : (pt X).PosSemidef := by
  obtain ⟨ι,_,a,b,ha,hb,rfl⟩ := h
  have he : pt (∑ i, a i ⊗ₖ b i) = ∑ i, a i ⊗ₖ (b i)ᵀ := by
    ext ⟨x,y⟩ ⟨z,w⟩
    simp [pt, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun i _ => (ha i).kronecker (hb i).transpose

def APPT (ρ : Joint m n) : Prop :=
  ∀ U : Matrix.unitaryGroup (m × n) ℂ,
    (pt ((U : Joint m n) * ρ * (U : Joint m n)ᴴ)).PosSemidef

def ASep (ρ : Joint m n) : Prop :=
  ∀ U : Matrix.unitaryGroup (m × n) ℂ,
    Separable ((U : Joint m n) * ρ * (U : Joint m n)ᴴ)

def Question (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] : Prop :=
  ∀ ρ : Joint m n, ρ.PosSemidef → ρ.trace = 1 → (APPT ρ ↔ ASep ρ)

theorem necessary {ρ : Joint m n} (h : ASep ρ) : APPT ρ :=
  fun U => separable_ppt (h U)

def BlockPositive (W : Joint m n) : Prop :=
  ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
    A.PosSemidef → B.PosSemidef → 0 ≤ (trace (W * (A ⊗ₖ B))).re

omit [DecidableEq m] [DecidableEq n] in
theorem BlockPositive.test {ρ W : Joint m n} (hw : BlockPositive W)
    (hs : Separable ρ) : 0 ≤ (trace (W * ρ)).re := by
  obtain ⟨ι, _, a, b, h₁, h₂, he⟩ := hs
  rw [he, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hw (a i) (b i) (h₁ i) (h₂ i)

theorem counterexample {ρ W : Joint m n} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : APPT ρ) (hw : BlockPositive W) (bad : (trace (W * ρ)).re < 0) :
    ¬ Question m n := by
  intro yes
  have hs : Separable ρ := by simpa using (yes ρ hp ht).mp h 1
  exact (not_le_of_gt bad) (hw.test hs)

end E19
