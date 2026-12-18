import Mathlib

/-!
# Real Hankel tensors in dimension 3 with a single-spike generating sequence, and their decompositions

Indices are `0`-based, as in the note (Section 2): a tensor of order `m` and dimension `3` is a function
`(Fin m → Fin 3) → ℝ`, and the Hankel tensor with generating sequence `h` has entry `h (i₁ + ⋯ + i_m)`.
-/

open Finset

namespace Comon

/-- The real order-`m`, dimension-3 Hankel tensor with generating sequence `δ_k`
(a single `1` at index `k`): its entry at `(i₁,…,i_m)` is `1` if `i₁+⋯+i_m = k`, else `0`. -/
noncomputable def hankel (m k : ℕ) (i : Fin m → Fin 3) : ℝ := if ∑ l, (i l : ℕ) = k then 1 else 0

/-- Theorem 2: order 5, generating sequence `δ₄`. -/
noncomputable abbrev H : (Fin 5 → Fin 3) → ℝ := hankel 5 4

/-- Theorem 1: order 6, generating sequence `δ₆`. -/
noncomputable abbrev H6 : (Fin 6 → Fin 3) → ℝ := hankel 6 6

/-- `T` has a real symmetric decomposition with `k` terms: `T = ∑_{j<k} λ_j v_j^{⊗m}`
with `λ_j ∈ ℝ` and `v_j ∈ ℝ³`. Terms with `λ_j = 0` are allowed, so this says "at most `k` terms". -/
def HasSymDecomp {m : ℕ} (T : (Fin m → Fin 3) → ℝ) (k : ℕ) : Prop :=
  ∃ (lam : Fin k → ℝ) (v : Fin k → Fin 3 → ℝ), ∀ i : Fin m → Fin 3, T i = ∑ j, lam j * ∏ l, v j (i l)

/-- `T` has a real CP decomposition with `k` terms: `T = ∑_{j<k} a_{j,1} ⊗ ⋯ ⊗ a_{j,m}`
with `a_{j,l} ∈ ℝ³`. -/
def HasCPDecomp {m : ℕ} (T : (Fin m → Fin 3) → ℝ) (k : ℕ) : Prop :=
  ∃ a : Fin k → Fin m → Fin 3 → ℝ, ∀ i : Fin m → Fin 3, T i = ∑ j, ∏ l, a j l (i l)

/-- Real symmetric rank: the least number of terms of a symmetric decomposition. -/
noncomputable def symRank {m : ℕ} (T : (Fin m → Fin 3) → ℝ) : ℕ := sInf {k | HasSymDecomp T k}

/-- Real CP rank: the least number of terms of a CP decomposition. -/
noncomputable def cpRank {m : ℕ} (T : (Fin m → Fin 3) → ℝ) : ℕ := sInf {k | HasCPDecomp T k}

end Comon
