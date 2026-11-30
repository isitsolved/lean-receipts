import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic

namespace HohnGraph

abbrev Row := Fin 4 → ℤ
abbrev Frame := Fin 4 → Row
abbrev Radii := Fin 4 → ℕ
abbrev Vec := Fin 4 → ℚ

def dotQ (u : Row) (x : Vec) : ℚ := ∑ k, (u k : ℚ) * x k
def curvature (r : Radii) : Vec := fun k => 1 / (r k : ℚ)

structure SourceValid (r : Radii) : Prop where
  pos : ∀ i, 0 < r i
  primitive : ∀ p : ℕ, Nat.Prime p → ∃ i, ¬ p ∣ r i
  descartes : (∑ i, curvature r i)^2 = 3 * ∑ i, (curvature r i)^2

def basisFrame : Frame := fun i k => if i = k then 1 else 0

def step (j : Fin 4) (f : Frame) : Frame :=
  fun i k => if i = j then (∑ t, f t k) - 2 * f j k else f i k

def frame (w : ℕ → Fin 4) : ℕ → Frame
  | 0 => basisFrame
  | n + 1 => step (w n) (frame w n)

def ArbitraryRealizations (w : ℕ → Fin 4) : Prop :=
  ∀ N M : ℕ, ∃ r : ℕ → Radii,
    (∀ i, M < r 0 i) ∧
    (∀ j < max 1 N, SourceValid (r j)) ∧
    (∀ j < N, ∀ i, dotQ (frame w j i) (curvature (r 0)) = curvature (r j) i)

end HohnGraph
