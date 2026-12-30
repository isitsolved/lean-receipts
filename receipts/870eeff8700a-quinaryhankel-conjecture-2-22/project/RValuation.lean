import RGram
import RDigit
import RContinuant
import RTransfer
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The two-bit congruence and exact valuation for every sequence with the digit law. -/
namespace FiveHan

theorem residue_of_digit {s : ℕ → ℤ} (h : DigitLaw s) (n : ℕ) (hn : 1 ≤ n) :
    (hankel s n).det ≡ (2:ℤ)^(n-1) * sign n * D n [ZMOD (2:ℤ)^(n+1)] := by
  rw [← model_det n hn]
  apply odd_det_transfer hn
  · exact fun _ _ => h.odd _
  · exact fun _ _ => h.match_moment _

private theorem sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 := by
  unfold sign
  generalize n * (n - 1) / 2 = k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; rcases ih with h | h <;> simp [h]

private theorem val_spec (z : ℤ) (n : ℕ) :
    (2:ℤ)^n ∣ z ↔ z = 0 ∨ n ≤ padicValInt 2 z := by
  exact padicValInt_dvd_iff (p := 2) n z

theorem value_of_residue {z : ℤ} (n : ℕ) (hn : 1 ≤ n)
    (hz : z ≡ (2:ℤ)^(n-1) * sign n * D n [ZMOD (2:ℤ)^(n+1)]) :
    z ≠ 0 ∧ padicValInt 2 z = n - 1 + extra n := by
  obtain ⟨k,hk⟩ := hz.symm.dvd
  let q := sign n * D n + 4*k
  have hp : (2:ℤ)^(n+1) = (2:ℤ)^(n-1) * 4 := by
    rw [show n+1 = n-1+2 by omega, pow_add]
    ring
  have hq : z = (2:ℤ)^(n-1) * q := by
    rw [hp] at hk
    unfold q
    rw [sub_eq_iff_eq_add.mp hk]
    ring
  have hD := D_nonzero n
  unfold Int.ModEq at hD
  have hu : ¬ (4:ℤ) ∣ q := by
    unfold q
    rcases sign_cases n with h|h <;> rw [h] <;> simp only [one_mul, neg_mul] <;> omega
  have he : (2:ℤ) ∣ q ↔ (2:ℤ) ∣ D n := by
    unfold q
    rcases sign_cases n with h|h <;> rw [h] <;> simp only [one_mul, neg_mul] <;> omega
  have hk0 : (2:ℤ)^(n-1) ≠ 0 := pow_ne_zero _ (by decide)
  have top : ¬ (2:ℤ)^(n+1) ∣ z := by
    rw [hp, hq, mul_dvd_mul_iff_left hk0]
    exact hu
  have base : (2:ℤ)^(n-1) ∣ z := ⟨q,hq⟩
  have mid : (2:ℤ)^n ∣ z ↔ (2:ℤ) ∣ D n := by
    have e : (2:ℤ)^n = (2:ℤ)^(n-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [e,hq,mul_dvd_mul_iff_left hk0]
    exact he
  rw [val_spec] at base mid top
  unfold extra
  split <;> omega

theorem exact_of_digit {s : ℕ → ℤ} (h : DigitLaw s) (n : ℕ) (hn : 1 ≤ n) :
    (hankel s n).det ≠ 0 ∧ padicValInt 2 (hankel s n).det = n - 1 + extra n :=
  value_of_residue n hn (residue_of_digit h n hn)

end FiveHan
