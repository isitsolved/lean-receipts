import RollerCoaster.Search

/-!
# The weight of one sequence of natural numbers

`Wn g N` is the weight `W` for a sequence of natural numbers. The Lean kernel can calculate
`Wn g N` in a short time.
-/

namespace RC

open Finset

/-- `X` for natural numbers. -/
def Xn (a b c : Nat) : Nat := if decide (a < b) = decide (b < c) then 0 else 1

/-- `W f 0 0 N` for a sequence `g` of natural numbers. -/
def Wn (g : Nat → Nat) (N : Nat) : Nat :=
  sumTo N (fun k => 2 ^ (N - 1 - k) * sumTo k (fun j => sumTo j (fun i => 2 ^ i * Xn (g i) (g j) (g k))))

theorem W_eq_Wn (g : ℕ → ℕ) (N : ℕ) : W (fun i => ((g i : ℕ) : ℤ)) 0 0 N = Wn g N := by
  unfold W Wn
  rw [sumTo_eq, ← Finset.range_eq_Ico]
  apply Finset.sum_congr rfl
  intro k _
  rw [sumTo_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [sumTo_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [X, Xn]

theorem W_congr {f f' : ℕ → ℤ} {N : ℕ} (h : ∀ i, i < N → f i = f' i) :
    W f 0 0 N = W f' 0 0 N := by
  unfold W
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hkN := (Finset.mem_Ico.1 hk).2
  have hjk := Finset.mem_range.1 hj
  have hij := Finset.mem_range.1 hi
  rw [h i (by omega), h j (by omega), h k hkN]

/-- The counterexample as a function. The value at position `i` is a 5-bit field of one
number. -/
def pi0Fun (i : Nat) : Nat := (11376593028227267826257352 >>> (5 * i)) % 32

/-- The weight of the counterexample. The Lean kernel calculates this value. -/
theorem Wn_pi0 : Wn pi0Fun 17 = 667865 := by
  decide +kernel

end RC
