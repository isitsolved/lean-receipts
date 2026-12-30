import HOrthoBase
import HPair

/-! Modulo two, the binary lifts become a second order recurrence. Taking
three steps in the orthogonal-polynomial recurrence yields the same pair. -/
namespace Han.Ortho
open Polynomial
open scoped CharTwo
noncomputable section

def rd : ℤ[X] →+* R := mapRingHom (Int.castRingHom F)

@[simp] theorem rd_X : rd X = X := Polynomial.map_X _

theorem comp_square (p : R) : p.comp (X^2) = p^2 := by
  induction p using by_powers with
  | z => simp
  | x i =>
    rw [pow_comp, X_comp, ← pow_mul, ← pow_mul, Nat.mul_comm]
  | a p q hp hq => rw [add_comp, hp, hq, CharTwo.add_sq]

@[simp] theorem rd_dbl (p : ℤ[X]) : rd (dbl p) = rd p ^ 2 := by
  change Polynomial.map _ (p.comp (X^2)) = _
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, comp_square]
  rfl

def τ : R := X^2+X^3
@[simp] theorem rd_T : rd T = τ := by simp [T, τ]

theorem red_step (n : ℕ) :
    rd (P (n+1)) = τ * rd (P n) + rd (Q n) ∧ rd (Q (n+1)) = rd (P n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
      rw [P_odd, Q_odd, P_even, Q_even]
      simp only [map_mul, rd_T, rd_dbl, map_add, CharTwo.add_sq]
      rw [mul_add, CharTwo.add_cancel_right]
      exact ⟨rfl, trivial⟩
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+1 := ⟨n/2, by omega⟩
      have h := ih j (by omega)
      rw [show 2*j+1+1 = 2*(j+1) by omega, P_even, Q_even, P_odd, Q_odd]
      simp only [map_mul, rd_T, rd_dbl, map_add, h.1, h.2, CharTwo.add_sq, mul_pow]
      exact ⟨by ring, trivial⟩

theorem op_pair (n : ℕ) :
    op (n+2)+op (n+1) = X*op (n+1) + op n := by
  rw [op_next, add_mul, one_mul, add_right_comm, CharTwo.add_cancel_right]

theorem op_jump (n : ℕ) :
    op (n+3) = X*(op (n+2)+op (n+1)) + op n := by
  rw [op_next (n+1), add_mul, one_mul, add_assoc, mul_add,
    add_assoc (X*op (n+2)) (X*op (n+1)) (op n)]
  exact congrArg (fun y => X*op (n+2)+y) (op_pair n)

theorem op_bigjump (n : ℕ) :
    op (n+5) + op (n+4) =
       (τ+1)*(op (n+2)+op (n+1)) + X*(X+1)*op n := by
  have hx : (X : R)*op (n+2) = (X+1)*(op (n+2)+op (n+1)) + op n := by
    rw [add_mul, one_mul, mul_add, add_assoc (X * _), op_pair n, ← add_assoc,
      ← add_assoc, CharTwo.add_cancel_right, CharTwo.add_cancel_right]
  rw [op_pair (n+3), op_next (n+2), mul_add, hx, op_jump n]
  calc
    _ = (τ+1)*(op (n+2)+op (n+1)) + X*(X+1)*op n +
          2*(X*(op (n+2)+op (n+1)) + op n) := by unfold τ; ring
    _ = _ := by rw [show (2 : R) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]

theorem triple (l : ℕ) :
    op (3*l+1) = X*(rd (P l) + rd (Q l)) ∧
    op (3*l+3)+op (3*l+2) = τ * rd (P l) := by
  induction l with
  | zero =>
    constructor
    · simp
    · change op 3 + op 2 = _
      rw [op_pair 1, op_next 0, op_one, op_zero, P_zero, map_one, mul_one]
      calc
        _ = τ + 2*X := by unfold τ; ring
        _ = _ := by rw [show (2 : R) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]
  | succ l ih =>
    have hs := red_step l
    constructor
    · rw [show 3*(l+1)+1 = 3*l+1+3 by omega, op_jump (3*l+1), ih.1, ih.2, hs.1, hs.2]
      ring
    · rw [show 3*(l+1)+3 = 3*l+1+5 by omega, show 3*(l+1)+2 = 3*l+1+4 by omega,
        op_bigjump (3*l+1), ih.1, ih.2, hs.1]
      calc
        _ = τ*(τ*rd (P l)+rd (Q l)) + 2*(τ*rd (P l)) := by unfold τ; ring
        _ = _ := by rw [show (2 : R) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]

theorem first_pair (l : ℕ) :
    X*(X+1)*rd (P l + Q l) = op (3*l+2) + op (3*l) := by
  rw [← op_back, (triple l).1, map_add]
  ring

theorem second_pair (l : ℕ) :
    X*(X+1)*rd (X*P l) = op (3*l+3) + op (3*l+2) := by
  rw [(triple l).2, map_mul, rd_X]
  unfold τ
  ring

end
end Han.Ortho
