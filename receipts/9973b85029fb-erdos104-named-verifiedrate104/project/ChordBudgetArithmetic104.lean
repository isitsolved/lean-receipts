import Std

namespace Erdos104M0.ChordBudgetArithmetic

theorem loss {D C n b : Nat}
    (large : D * D * C ≤ n) (small : b ^ 2 ≤ C * n ^ 3) :
    D * b ≤ n ^ 2 := by
  have h : (D * b) ^ 2 ≤ (n ^ 2) ^ 2 := by
    calc
      (D * b)^2 = (D * D) * b^2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
      _ ≤ (D * D) * (C * n^3) := Nat.mul_le_mul_left _ small
      _ = (D * D * C) * n^3 := by ac_rfl
      _ ≤ n * n^3 := Nat.mul_le_mul_right _ large
      _ = (n^2)^2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
  by_cases hs : D * b ≤ n ^ 2
  · exact hs
  · exact False.elim (Nat.not_lt_of_ge h
      (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hs) (by decide : (2 : Nat) ≠ 0)))

theorem combine {D C n all kept dropped : Nat}
    (large : D * D * C ≤ n) (discard : dropped ^ 2 ≤ C * n ^ 3)
    (retain : D * kept ≤ n ^ 2) (split : all = kept + dropped) :
    D * all ≤ 2 * n ^ 2 := by
  have hd : D * dropped ≤ n ^ 2 := loss large discard
  rw [split, Nat.mul_add]
  omega

theorem power {D M s n L : Nat}
    (hs : 0 < s) (hn : 0 < n) (large : (D * M) ^ s ≤ n)
    (small : L ^ s * n ≤ M ^ s * (n ^ 2) ^ s) :
    D * L ≤ n ^ 2 := by
  have h : (D * L) ^ s * n ≤ n * (n ^ 2) ^ s := by
    calc
      (D * L)^s * n = D^s * (L^s * n) := by
        rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ D^s * (M^s * (n^2)^s) := Nat.mul_le_mul_left _ small
      _ = (D*M)^s * (n^2)^s := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ n * (n^2)^s := Nat.mul_le_mul_right _ large
  by_cases hDL : D * L ≤ n ^ 2
  · exact hDL
  · have hp := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hDL) (Nat.ne_of_gt hs)
    have hpn := Nat.mul_lt_mul_of_pos_right hp hn
    rw [Nat.mul_comm ((n ^ 2) ^ s) n] at hpn
    exact False.elim (Nat.not_lt_of_ge h hpn)

end Erdos104M0.ChordBudgetArithmetic
