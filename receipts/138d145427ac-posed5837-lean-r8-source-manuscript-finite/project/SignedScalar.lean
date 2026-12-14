import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
A signed coefficient bound implies the central-binomial budget.
The argument works for any natural exponent.
-/
namespace Trinomial

theorem signed_scalar {q e : ℕ} {s t c f : ℤ}
    (hq : 1 ≤ q) (_he : 3 ≤ e) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hf : f = 0 ∨ (f = 1 ∧ t = 1)) (hc : c = 1 ∨ c = -1)
    (hb : (f - (q:ℤ)*c)^2 - s*t*(f - (q:ℤ)*c) ≤
      (Nat.choose (2*e) e : ℤ) - 2^e - (1-s)*q) :
    q*(q-1) + 2^e ≤ Nat.choose (2*e) e := by
  have hpos : (0:ℤ) ≤ q := by omega
  have hz : (q:ℤ)*((q:ℤ)-1) + 2^e ≤ (Nat.choose (2*e) e : ℤ) := by
    rcases hf with rfl|⟨rfl,rfl⟩
    · rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hc with rfl|rfl <;> linarith
    · rcases hs with rfl|rfl <;> rcases hc with rfl|rfl <;> linarith
  rw [← Int.ofNat_le]
  push_cast [Nat.cast_sub hq]
  exact hz

theorem budget31 : Nat.choose (2*6) 6 < 31*(31-1)+2^6 := by decide

theorem budget59 : Nat.choose (2*7) 7 < 59*(59-1)+2^7 := by decide

#print axioms signed_scalar
#print axioms budget31
#print axioms budget59
end Trinomial
