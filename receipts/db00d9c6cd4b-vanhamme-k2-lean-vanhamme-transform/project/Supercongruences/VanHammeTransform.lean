import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Supercongruences.Bridge

/-!
# Identity (3.1) of the Van Hamme note, for every `n`

`S(n) = 32 n c_n B_{2n}(n - 1/2)`, where `c_n = C(2n,n)/16^n`, `B_L(X) = ∑_{j<L} C(X,j)^2` and
`C(X,j) = X(X-1)⋯(X-j+1)/j!` for `X ∈ ℚ`. The proof follows Lemma 3.1 of the note.
-/

namespace Supercongruences

open Finset

/-- Generalized binomial coefficient `C(X,j) = X(X-1)⋯(X-j+1)/j!`. -/
def gbinom (X : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => gbinom X j * (X - j) / (j + 1)

/-- `B_L(X) = ∑_{j<L} C(X,j)^2`. -/
def Bsum (L : ℕ) (X : ℚ) : ℚ := ∑ j ∈ range L, gbinom X j ^ 2

/-- `c_n = C(2n,n)/16^n`. -/
def c (n : ℕ) : ℚ := ((2 * n).choose n : ℚ) / 16 ^ n

theorem gbinom_succ (X : ℚ) (j : ℕ) : gbinom X (j + 1) = gbinom X j * (X - j) / (j + 1) := rfl

theorem c_succ (n : ℕ) : c (n + 1) = c n * (2 * n + 1) / (8 * (n + 1)) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have hq : ((n : ℚ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℚ)
      = 2 * (2 * n + 1) * ((2 * n).choose n : ℚ) := by exact_mod_cast h
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hc : ((2 * (n + 1)).choose (n + 1) : ℚ) = 2 * (2 * n + 1) * ((2 * n).choose n : ℚ) / (n + 1) := by
    rw [eq_div_iff hn, mul_comm]; exact hq
  unfold c
  rw [hc, pow_succ]
  field_simp
  ring

theorem poch_half (k : ℕ) : poch (1 / 2) k = c k * 4 ^ k * k.factorial := by
  induction k with
  | zero => simp [poch, c]
  | succ k ih =>
    rw [poch, ih, c_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem A_eq (k : ℕ) : A k = (42 * k + 5) * c k ^ 3 := by
  unfold A
  rw [poch_half]
  have h64 : (64 : ℚ) ^ k = ((4 : ℚ) ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [h64]
  field_simp

theorem gbinom_succ_succ (X : ℚ) (j : ℕ) :
    gbinom (X + 1) (j + 1) = gbinom X j * (X + 1) / (j + 1) := by
  induction j with
  | zero => simp [gbinom]
  | succ j ih =>
    rw [gbinom_succ (X + 1) (j + 1), ih, gbinom_succ X j]
    push_cast
    have h1 : (j : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℚ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem gbinom_pred (X : ℚ) (j : ℕ) : gbinom (X - 1) j * X = gbinom X j * (X - j) := by
  induction j with
  | zero => simp [gbinom]
  | succ j ih =>
    have e : gbinom (X - 1) j * (X - 1 - j) / (j + 1) * X
        = (gbinom (X - 1) j * X) * (X - 1 - j) / (j + 1) := by ring
    rw [gbinom_succ, gbinom_succ, e, ih]
    push_cast
    ring

/-- `C(m+1/2, 2m) (2m-1) = (-1)^(m+1) (2m+1) c_m`. -/
theorem gbinom_half (m : ℕ) :
    gbinom ((m : ℚ) + 1 / 2) (2 * m) * (2 * (m : ℚ) - 1) = (-1) ^ (m + 1) * (2 * (m : ℚ) + 1) * c m := by
  induction m with
  | zero => simp [gbinom, c]
  | succ m ih =>
    have h1 : ((m + 1 : ℕ) : ℚ) + 1 / 2 = ((m : ℚ) + 1 / 2) + 1 := by push_cast; ring
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    have hne : 2 * (m : ℚ) - 1 ≠ 0 := by
      intro h
      have h' : (2 * m : ℚ) = 1 := by linarith
      norm_cast at h'
      omega
    have hG : gbinom ((m : ℚ) + 1 / 2) (2 * m) = (-1) ^ (m + 1) * (2 * (m : ℚ) + 1) * c m / (2 * m - 1) := by
      rw [eq_div_iff hne]; exact ih
    rw [h1, h2, gbinom_succ_succ, gbinom_succ, hG, c_succ]
    push_cast
    have h3 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h4 : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
    have h5 : 2 * (m : ℚ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- One step of the telescoping: with `u_j = C(X,j)^2`, `f(j) = (3X-2j)/X^3`, `X = m + 1/2`,
`u_j - (4m/X) C(X-1,j)^2 = j^2 u_j f(j) - (j+1)^2 u_{j+1} f(j+1)`. -/
theorem tele_step (m j : ℕ) :
    gbinom ((m : ℚ) + 1 / 2) j ^ 2 - 4 * m / ((m : ℚ) + 1 / 2) * gbinom ((m : ℚ) + 1 / 2 - 1) j ^ 2
      = (j : ℚ) ^ 2 * gbinom ((m : ℚ) + 1 / 2) j ^ 2 * ((3 * ((m : ℚ) + 1 / 2) - 2 * j) / ((m : ℚ) + 1 / 2) ^ 3)
        - ((j : ℚ) + 1) ^ 2 * gbinom ((m : ℚ) + 1 / 2) (j + 1) ^ 2
          * ((3 * ((m : ℚ) + 1 / 2) - 2 * ((j : ℚ) + 1)) / ((m : ℚ) + 1 / 2) ^ 3) := by
  have hX : (m : ℚ) + 1 / 2 ≠ 0 := by positivity
  have hj : (j : ℚ) + 1 ≠ 0 := by positivity
  have hp : gbinom ((m : ℚ) + 1 / 2 - 1) j
      = gbinom ((m : ℚ) + 1 / 2) j * ((m : ℚ) + 1 / 2 - j) / ((m : ℚ) + 1 / 2) := by
    rw [eq_div_iff hX]; exact gbinom_pred _ j
  rw [hp, gbinom_succ]
  field_simp
  ring

/-- Summed telescoping: `B_L(X) - (4m/X) B_L(X-1) = -L^2 u_L f(L)`. -/
theorem tele (m L : ℕ) :
    Bsum L ((m : ℚ) + 1 / 2) - 4 * m / ((m : ℚ) + 1 / 2) * Bsum L ((m : ℚ) + 1 / 2 - 1)
      = -((L : ℚ) ^ 2 * gbinom ((m : ℚ) + 1 / 2) L ^ 2
          * ((3 * ((m : ℚ) + 1 / 2) - 2 * L) / ((m : ℚ) + 1 / 2) ^ 3)) := by
  induction L with
  | zero => simp [Bsum]
  | succ L ih =>
    have hs := tele_step m L
    unfold Bsum at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    push_cast
    linear_combination ih + hs

theorem R_succ (m : ℕ) :
    32 * ((m + 1 : ℕ) : ℚ) * c (m + 1) * Bsum (2 * (m + 1)) (((m + 1 : ℕ) : ℚ) - 1 / 2)
      = 32 * (m : ℚ) * c m * Bsum (2 * m) ((m : ℚ) - 1 / 2) + A m := by
  have hX1 : ((m + 1 : ℕ) : ℚ) - 1 / 2 = (m : ℚ) + 1 / 2 := by push_cast; ring
  have hX2 : (m : ℚ) - 1 / 2 = (m : ℚ) + 1 / 2 - 1 := by ring
  have hB2 : Bsum (2 * m + 1 + 1) ((m : ℚ) + 1 / 2) = Bsum (2 * m) ((m : ℚ) + 1 / 2)
      + gbinom ((m : ℚ) + 1 / 2) (2 * m) ^ 2 + gbinom ((m : ℚ) + 1 / 2) (2 * m + 1) ^ 2 := by
    simp only [Bsum, sum_range_succ]
  have ht := tele m (2 * m)
  have hg := gbinom_half m
  have hne : 2 * (m : ℚ) - 1 ≠ 0 := by
    intro h
    have h' : (2 * m : ℚ) = 1 := by linarith
    norm_cast at h'
    omega
  have hX : (m : ℚ) + 1 / 2 ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
  have hG2 : gbinom ((m : ℚ) + 1 / 2) (2 * m) ^ 2
      = (2 * (m : ℚ) + 1) ^ 2 * c m ^ 2 / (2 * (m : ℚ) - 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hne), ← mul_pow, hg, mul_pow, mul_pow, ← pow_mul]
    simp
  rw [hX1, hX2, A_eq, c_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, hB2, gbinom_succ]
  generalize Bsum (2 * m) ((m : ℚ) + 1 / 2 - 1) = B' at ht ⊢
  have hB : Bsum (2 * m) ((m : ℚ) + 1 / 2) = 4 * m / ((m : ℚ) + 1 / 2) * B'
      - ((2 * m : ℕ) : ℚ) ^ 2 * gbinom ((m : ℚ) + 1 / 2) (2 * m) ^ 2
        * ((3 * ((m : ℚ) + 1 / 2) - 2 * ((2 * m : ℕ) : ℚ)) / ((m : ℚ) + 1 / 2) ^ 3) := by
    linear_combination ht
  rw [hB]
  have e : (gbinom ((m : ℚ) + 1 / 2) (2 * m) * ((m : ℚ) + 1 / 2 - ((2 * m : ℕ) : ℚ))
      / (((2 * m : ℕ) : ℚ) + 1)) ^ 2 = gbinom ((m : ℚ) + 1 / 2) (2 * m) ^ 2
        * ((m : ℚ) + 1 / 2 - ((2 * m : ℕ) : ℚ)) ^ 2 / (((2 * m : ℕ) : ℚ) + 1) ^ 2 := by
    rw [div_pow, mul_pow]
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = c m / (2 * (m : ℚ) - 1) := ⟨_, rfl⟩
  have hcw : c m = w * (2 * (m : ℚ) - 1) := by rw [hw]; field_simp
  have hG2' : gbinom ((m : ℚ) + 1 / 2) (2 * m) ^ 2 = (2 * (m : ℚ) + 1) ^ 2 * w ^ 2 := by
    rw [hG2, hcw]; field_simp
  rw [e, hG2', hcw]
  push_cast
  field_simp
  ring

/-- Identity (3.1) of the Van Hamme note: `S(n) = 32 n c_n B_{2n}(n - 1/2)` for every `n`. -/
theorem vanHamme_transform (n : ℕ) :
    Ksum n = 32 * n * c n * Bsum (2 * n) ((n : ℚ) - 1 / 2) := by
  induction n with
  | zero => simp [Ksum, Bsum]
  | succ n ih =>
    rw [Ksum, sum_range_succ, ← Ksum, ih, term_eq_A, R_succ]

end Supercongruences
