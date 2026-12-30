import RCore

/-! The binary labels and the diagonal in blocks of length five. -/
namespace FiveHan

theorem bit_cases (n : ℕ) : bit n = 0 ∨ bit n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bit]
    split
    · exact ih (n/5) (by omega)
    · split <;> simp

@[simp] theorem bit_zero : bit 0 = 0 := by rw [bit]; simp
@[simp] theorem bit_five (k : ℕ) : bit (5*k) = 0 := by
  rw [bit, dif_neg (by omega), if_neg (by omega)]
@[simp] theorem bit_five_one (k : ℕ) : bit (5*k+1) = 0 := by
  rw [bit, dif_neg (by omega), if_neg (by omega)]
@[simp] theorem bit_five_two (k : ℕ) : bit (5*k+2) = bit k := by
  rw [bit, dif_pos (by omega), show (5*k+2)/5 = k by omega]
@[simp] theorem bit_five_three (k : ℕ) : bit (5*k+3) = 1 := by
  rw [bit, dif_neg (by omega), if_pos (by omega)]
@[simp] theorem bit_five_four (k : ℕ) : bit (5*k+4) = 1 := by
  rw [bit, dif_neg (by omega), if_pos (by omega)]

theorem a_five (k : ℕ) (hk : 1 ≤ k) : a (5*k) = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 5*(m+1) = (5*m+4)+1 by omega, a_next, bit_five_four,
    show 5*m+4+1 = 5*(m+1) by omega, bit_five, sub_zero]
@[simp] theorem a_five_one (k : ℕ) : a (5*k+1) = 0 := by
  rw [a_next, bit_five, bit_five_one, sub_zero]
@[simp] theorem a_five_two (k : ℕ) : a (5*k+2) = -bit k := by
  change bit (5*k+1) - bit (5*k+2) = _
  rw [bit_five_one, bit_five_two, zero_sub]
@[simp] theorem a_five_three (k : ℕ) : a (5*k+3) = bit k - 1 := by
  change bit (5*k+2) - bit (5*k+3) = _
  rw [bit_five_two, bit_five_three]
@[simp] theorem a_five_four (k : ℕ) : a (5*k+4) = 0 := by
  change bit (5*k+3) - bit (5*k+4) = _
  rw [bit_five_three, bit_five_four, sub_self]

end FiveHan
