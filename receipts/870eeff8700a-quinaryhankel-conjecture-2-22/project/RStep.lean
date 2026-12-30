import RBits

/-! Five steps of the tridiagonal recurrence, including the exceptional top row. -/
namespace FiveHan
set_option maxHeartbeats 3500000

theorem u_top_exact (t : ℕ) :
    u (t+5) 0 = -75 * u t 0 - 56 * u t 1 - 16 * u t 2 -
      16 * u t 3 - 8 * u t 4 - 2 * u t 5 := by
  have A : a 0 = -3 := rfl
  have B : a 1 = 0 := a_five_one 0
  have C : a 2 = 0 := by simpa only [bit_zero, neg_zero] using a_five_two 0
  have E : a 3 = -1 := by simpa only [bit_zero, zero_sub] using a_five_three 0
  have F : a 4 = 0 := a_five_four 0
  simp only [u, c_head, c_next, A, B, C, E, F, Nat.reduceAdd]
  ring

theorem u_bulk_exact (t k : ℕ) :
    u (t+5) (5*k+5) =
      u t (5*k) + (bit k - bit (k+1)) * u t (5*k+5) - u t (5*k+10) +
      4 * (-u t (5*k+2) - bit k * u t (5*k+3) + u t (5*k+4) +
        2*u t (5*k+5) - u t (5*k+6) + (bit (k+1)-1) * u t (5*k+7) +
        u t (5*k+8)) := by
  have A : a (5*k+5) = 1 := by
    rw [show 5*k+5 = 5*(k+1) by omega, a_five _ (by omega)]
  have B : a (5*k+6) = 0 := by
    rw [show 5*k+6 = 5*(k+1)+1 by omega, a_five_one]
  have C : a (5*k+7) = -bit (k+1) := by
    rw [show 5*k+7 = 5*(k+1)+2 by omega, a_five_two]
  have E : a (5*k+8) = bit (k+1)-1 := by
    rw [show 5*k+8 = 5*(k+1)+3 by omega, a_five_three]
  have F : a (5*k+9) = 0 := by
    rw [show 5*k+9 = 5*(k+1)+4 by omega, a_five_four]
  simp only [u, c_next, A, B, C, E, F, a_five_one, a_five_two, a_five_three, a_five_four,
    Nat.add_assoc, Nat.reduceAdd]
  rcases bit_cases k with h|h <;> rcases bit_cases (k+1) with g|g <;>
    rw [h,g] <;> ring

end FiveHan
