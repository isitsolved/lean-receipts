import RStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
The compressed vector has precision eight at the origin and precision
four elsewhere. The exceptional superdiagonal coefficient restores
the higher precision on returning to the top.
-/
namespace FiveHan

theorem u_top_mod (t : ℕ) :
    u (t+5) 0 ≡ -3 * u t 0 + -2 * u t 5 [ZMOD 8] := by
  rw [u_top_exact]
  unfold Int.ModEq
  omega

theorem u_bulk_mod (t k : ℕ) :
    u (t+5) (5*(k+1)) ≡
    u t (5*k) + a (k+1) * u t (5*(k+1)) - u t (5*(k+2)) [ZMOD 4] := by
  rw [show 5*(k+1) = 5*k+5 by omega, show 5*(k+2) = 5*k+10 by omega,
    u_bulk_exact, a_next]
  unfold Int.ModEq
  omega

theorem u_above (t i : ℕ) (hi : t < i) : u t i = 0 := by
  induction t generalizing i with
  | zero => rw [u, if_neg (by omega)]
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [u, ih i (by omega), ih (i+1) (by omega), ih (i+2) (by omega)]
      ring

private theorem origin (r : ℕ) (hr : r < 5) : u r 0 ≡ weight r [ZMOD 8] := by
  have A : a 0 = -3 := rfl
  have B : a 1 = 0 := a_five_one 0
  have C : a 2 = 0 := by simpa only [bit_zero, neg_zero] using a_five_two 0
  have E : a 3 = -1 := by simpa only [bit_zero, zero_sub] using a_five_three 0
  interval_cases r <;> norm_num [u, c_head, c_next, A, B, C, E, weight, Int.ModEq]

private theorem lift_two {a b : ℤ} (h : a ≡ b [ZMOD 4]) :
    (-2)*a ≡ (-2)*b [ZMOD 8] := by
  unfold Int.ModEq at *
  omega

theorem compress (t r : ℕ) (hr : r < 5) :
    u (5*t+r) 0 ≡ weight r * u t 0 [ZMOD 8] ∧
    ∀ i, u (5*t+r) (5*i) ≡ weight r * u t i [ZMOD 4] := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, zero_add]
    constructor
    · simpa only [u, if_true, mul_one] using origin r hr
    · intro i
      by_cases h : i = 0
      · subst i
        simpa only [Nat.mul_zero, u, if_true, mul_one] using
          (origin r hr).of_dvd (by decide : (4:ℤ) ∣ 8)
      · rw [u_above r _ (by omega), u_above 0 i (by omega), mul_zero]
  | succ t ih =>
    rw [show 5*(t+1)+r = 5*t+r+5 by omega]
    have htop : u (5*t+r+5) 0 ≡ weight r * u (t+1) 0 [ZMOD 8] := by
      refine (u_top_mod _).trans ?_
      refine ((ih.1.mul_left (-3)).add (lift_two (ih.2 1))).trans ?_
      rw [u, a_head, c_head]
      unfold Int.ModEq
      congr 1
      ring
    refine ⟨htop, ?_⟩
    intro i
    cases i with
    | zero => exact htop.of_dvd (by decide : (4:ℤ) ∣ 8)
    | succ i =>
      refine (u_bulk_mod _ i).trans ?_
      refine (((ih.2 i).add ((ih.2 (i+1)).mul_left (a (i+1)))).sub (ih.2 (i+2))).trans ?_
      rw [u, c_next]
      unfold Int.ModEq
      congr 1
      ring

theorem model_digit : DigitLaw moment := by
  refine ⟨?_, fun k r hr => (compress k r hr).1⟩
  exact moment_zero

theorem DigitLaw.match_moment {s : ℕ → ℤ} (h : DigitLaw s) (n : ℕ) :
    s n ≡ moment n [ZMOD 8] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; rw [h.1, model_digit.1]
    let q := n/5
    let r := n%5
    have hr : r < 5 := by omega
    have hi := ih q (by omega)
    have e := ((h.2 q r hr).trans (hi.mul_left (weight r))).trans (model_digit.2 q r hr).symm
    rwa [show 5*q+r = n by omega] at e

theorem DigitLaw.odd {s : ℕ → ℤ} (h : DigitLaw s) (n : ℕ) :
    s n ≡ 1 [ZMOD 2] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; rw [h.1]
    let q := n/5
    let r := n%5
    have w : weight r ≡ 1 [ZMOD 2] := by
      unfold weight
      split
      · decide
      split <;> decide
    have e := ((h.2 q r (by omega)).of_dvd (by decide : (2:ℤ) ∣ 8)).trans
      (w.mul (ih q (by omega)))
    rwa [show 5*q+r = n by omega, mul_one] at e

end FiveHan
