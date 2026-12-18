import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import SwisherK3.Compute

/-!
# Swisher (K.3): the exact half-sum identity

For odd `n = 2t+1`, with `C_n = binom(2t,t)/16^t`, `f(x) = (1-x)(1+x/2)/(1-x/2)^2`,
`b_j(n) = ∏_{1 ≤ k < j} f(n/k)` and `T_n = ∑_{j=1}^n b_j(n) n^2/(j-n/2)^2`,

  `F(n) = ∑_{k=0}^{t} A(k) = n C_n^3 (2 T_n - 3)`.

The proof is the `q = 1` case of Li–Wang's WZ pair (2.1): `ph z = (1/2)_z` extended to all
integers `z` by `(1/2)_{z+1} = (z+1/2)(1/2)_z`, and `ifa z = 1/z!` (zero for `z < 0`).
-/

namespace SwisherK3

open Finset

theorem poch_half_pos (k : ℕ) : 0 < poch (1 / 2) k := by
  induction k with
  | zero => simp [poch]
  | succ k ih => simp only [poch]; positivity

theorem poch_half_eq (k : ℕ) :
    poch (1 / 2) k = ((2 * k).factorial : ℚ) / (4 ^ k * (k.factorial : ℚ)) := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `(a)_j` for every integer `j`, with `(a)_{-j} = 1/((a-1)(a-2)⋯(a-j))` for `j > 0`. -/
def pochZ (a : ℚ) : ℤ → ℚ
  | Int.ofNat n => poch a n
  | Int.negSucc n => 1 / ∏ i ∈ range (n + 1), (a - (i + 1))

/-- `1/N!`, and `0` for negative `N`. -/
def invFactZ (N : ℤ) : ℚ := if N < 0 then 0 else 1 / (N.toNat.factorial : ℚ)

/-- `(1/2)_z` for every integer `z` (working form; equals `pochZ (1/2)`). -/
def ph : ℤ → ℚ
  | Int.ofNat a => poch (1 / 2) a
  | Int.negSucc a => (-1) ^ (a + 1) / poch (1 / 2) (a + 1)

/-- `1/z!`, and `0` for `z < 0`. -/
def ifa : ℤ → ℚ
  | Int.ofNat a => 1 / (a.factorial : ℚ)
  | Int.negSucc _ => 0

theorem ph_succ (z : ℤ) : ph (z + 1) = ((z : ℚ) + 1 / 2) * ph z := by
  rcases z with a | a
  · show ph (Int.ofNat (a + 1)) = _
    simp only [ph, poch, Int.ofNat_eq_natCast]; push_cast; ring
  · rcases a with _ | a
    · show ph (Int.ofNat 0) = _
      have := (poch_half_pos 1).ne'
      simp [ph, poch]; norm_num
    · show ph (Int.negSucc a) = _
      have h1 := (poch_half_pos (a + 1)).ne'
      have h2 : poch (1 / 2) (a + 1 + 1) = poch (1 / 2) (a + 1) * (1 / 2 + (a + 1 : ℕ)) := rfl
      simp only [ph, h2, Int.cast_negSucc]
      push_cast
      field_simp
      ring

theorem ifa_rec (z : ℤ) : ifa z = ((z : ℚ) + 1) * ifa (z + 1) := by
  rcases z with a | a
  · show 1 / (a.factorial : ℚ) = _ * ifa (Int.ofNat (a + 1))
    simp only [ifa, Nat.factorial_succ, Int.ofNat_eq_natCast]
    push_cast
    field_simp
  · rcases a with _ | a
    · simp [ifa]
    · show (0 : ℚ) = _ * ifa (Int.negSucc a)
      simp [ifa]

theorem prod_half_neg (n : ℕ) :
    ∏ i ∈ range n, ((1 / 2 : ℚ) - (i + 1)) = (-1) ^ n * poch (1 / 2) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [prod_range_succ, ih, poch, pow_succ]; ring

theorem pochZ_half (z : ℤ) : pochZ (1 / 2) z = ph z := by
  rcases z with a | a
  · rfl
  · simp only [pochZ, ph, prod_half_neg]
    have := (poch_half_pos (a + 1)).ne'
    have h2 : ((-1 : ℚ) ^ (a + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    linarith

theorem invFactZ_eq_ifa (N : ℤ) : invFactZ N = ifa N := by
  rcases N with a | a
  · simp [invFactZ, ifa]
  · simp [invFactZ, ifa, Int.negSucc_lt_zero]

/-- `β(m,k)` of the note. -/
def beta (m k : ℤ) : ℚ :=
  ((4 * m + 2) ^ 2 * (4 * m + 2 - 2 * k) * (6 * m + 1)
    - (2 * m + 2 * k + 1) * (2 * m + 1) ^ 2 * (6 * m - 2 * k + 3) : ℤ)

/-- `F_0(m,k)` of Lemma 2.1 (the `q → 1` limit of Li–Wang's `F(m,k)`). -/
def F0 (m k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k * pochZ (1 / 2) m ^ 3 * pochZ (1 / 2) (m + k) * pochZ (1 / 2) (m - k) ^ 2
    * invFactZ (2 * m + 1) ^ 2 * invFactZ (2 * m - k + 1) * beta m k

/-- `G_0(m,k)` of Lemma 2.1 (the `q → 1` limit of Li–Wang's `G(m,k)`). -/
def G0 (m k : ℤ) : ℚ :=
  64 * (m : ℚ) ^ 2 * (-1 : ℚ) ^ k * pochZ (1 / 2) m ^ 3 * pochZ (1 / 2) (m + k - 1)
    * pochZ (1 / 2) (m - k) ^ 2 * invFactZ (2 * m) ^ 2 * invFactZ (2 * m - k)

theorem wz_shift (m k : ℤ) : F0 m k - F0 m (k + 1) = G0 (m + 1) (k + 1) - G0 m (k + 1) := by
  have e1 : ph (m + k + 1) = ((m : ℚ) + k + 1 / 2) * ph (m + k) := by
    rw [ph_succ]; push_cast; ring
  have e2 : ph (m - k) = ((m : ℚ) - k - 1 / 2) * ph (m - k - 1) := by
    rw [show m - k = (m - k - 1) + 1 by ring, ph_succ]; push_cast; ring
  have e3 : ph (m + 1) = ((m : ℚ) + 1 / 2) * ph m := by rw [ph_succ]
  have f1 : ifa (2 * m - k) = (2 * (m : ℚ) - k + 1) * ifa (2 * m - k + 1) := by
    rw [ifa_rec]; push_cast; ring
  have f2 : ifa (2 * m - k - 1) = (2 * (m : ℚ) - k) * ifa (2 * m - k) := by
    rw [ifa_rec, show 2 * m - k - 1 + 1 = 2 * m - k by ring]; push_cast; ring
  have g1 : ifa (2 * m + 1) = (2 * (m : ℚ) + 2) * ifa (2 * m + 2) := by
    rw [ifa_rec, show 2 * m + 1 + 1 = 2 * m + 2 by ring]; push_cast; ring
  have g0 : ifa (2 * m) = (2 * (m : ℚ) + 1) * ((2 * m + 2) * ifa (2 * m + 2)) := by
    rw [ifa_rec, g1]; push_cast; ring
  have s1 : (-1 : ℚ) ^ (k + 1) = -(-1 : ℚ) ^ k := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  simp only [F0, G0, beta, pochZ_half, invFactZ_eq_ifa,
    show m + (k + 1) = m + k + 1 by ring, show m - (k + 1) = m - k - 1 by ring,
    show m + 1 + (k + 1) - 1 = m + k + 1 by ring, show m + 1 - (k + 1) = m - k by ring,
    show 2 * (m + 1) = 2 * m + 2 by ring,
    show 2 * m + 2 - (k + 1) = 2 * m - k + 1 by ring,
    show m + (k + 1) - 1 = m + k by ring, show 2 * m - (k + 1) = 2 * m - k - 1 by ring,
    show 2 * m - k - 1 + 1 = 2 * m - k by ring]
  rw [e1, e2, e3, f2, f1, g0, g1, s1]
  push_cast
  ring

/-- Lemma 2.1 (WZ relation): `F_0(m,k-1) - F_0(m,k) = G_0(m+1,k) - G_0(m,k)` for `m ≥ 0`, `k ∈ ℤ`. -/
theorem lemma_2_1_wz (m : ℕ) (k : ℤ) :
    F0 m (k - 1) - F0 m k = G0 ((m : ℤ) + 1) k - G0 m k := by
  have h := wz_shift m (k - 1)
  rwa [sub_add_cancel] at h

/-- Lemma 2.1: `F_0(m,0) = A(m)`. -/
theorem lemma_2_1_F0_zero (m : ℕ) : F0 m 0 = A m := by
  rw [A_eq_Ac]
  have hp := (poch_half_pos m).ne'
  have i3 : ifa (2 * (m : ℤ) + 1) = 1 / ((2 * m + 1).factorial : ℚ) := by
    rw [show 2 * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring]; rfl
  have i0 : ph (m : ℤ) = poch (1 / 2) m := rfl
  simp only [F0, Ac, beta, pochZ_half, invFactZ_eq_ifa, zpow_zero, one_mul, add_zero, sub_zero,
    mul_zero, i0, i3]
  rw [poch_half_eq, Nat.factorial_succ,
    show (64 : ℚ) ^ m = (4 ^ m) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  push_cast
  field_simp
  ring

/-- Lemma 2.1: `G_0(0,k) = 0`. -/
theorem lemma_2_1_G0_zero_left (k : ℤ) : G0 0 k = 0 := by simp [G0]

/-- Lemma 2.1: `F_0(m,k) = 0` for `k ≥ 2m+2`. -/
theorem lemma_2_1_F0_vanish (m : ℕ) (k : ℤ) (hk : 2 * (m : ℤ) + 2 ≤ k) : F0 m k = 0 := by
  have : invFactZ (2 * (m : ℤ) - k + 1) = 0 := by
    simp [invFactZ, show 2 * (m : ℤ) - k + 1 < 0 by omega]
  simp [F0, this]

/-- Summing Lemma 2.1: `F(n) = ∑_{k=1}^{n+1} G_0((n+1)/2, k)` for `n = 2t+1`. -/
theorem sum_A_eq_sum_G0 (t : ℕ) :
    ∑ m ∈ range (t + 1), A m = ∑ k ∈ range (2 * t + 2), G0 ((t : ℤ) + 1) ((k : ℤ) + 1) := by
  have hF : ∀ m ∈ range (t + 1), F0 m ((2 * t + 2 : ℕ) : ℤ) = 0 := fun m hm => by
    simp only [mem_range] at hm
    exact lemma_2_1_F0_vanish m _ (by push_cast; omega)
  calc ∑ m ∈ range (t + 1), A m
      = ∑ m ∈ range (t + 1), (F0 m ((0 : ℕ) : ℤ) - F0 m ((2 * t + 2 : ℕ) : ℤ)) := by
        refine sum_congr rfl fun m hm => ?_
        rw [hF m hm, sub_zero, Nat.cast_zero, lemma_2_1_F0_zero]
    _ = ∑ m ∈ range (t + 1), ∑ k ∈ range (2 * t + 2),
          (F0 m ((k : ℕ) : ℤ) - F0 m ((k + 1 : ℕ) : ℤ)) :=
        sum_congr rfl fun m _ => (sum_range_sub' (fun k : ℕ => F0 m (k : ℤ)) _).symm
    _ = ∑ m ∈ range (t + 1), ∑ k ∈ range (2 * t + 2),
          (G0 ((m + 1 : ℕ) : ℤ) ((k : ℤ) + 1) - G0 ((m : ℕ) : ℤ) ((k : ℤ) + 1)) :=
        sum_congr rfl fun m _ => sum_congr rfl fun k _ => by
          push_cast; exact wz_shift m k
    _ = ∑ k ∈ range (2 * t + 2), ∑ m ∈ range (t + 1),
          (G0 ((m + 1 : ℕ) : ℤ) ((k : ℤ) + 1) - G0 ((m : ℕ) : ℤ) ((k : ℤ) + 1)) := sum_comm
    _ = ∑ k ∈ range (2 * t + 2), (G0 ((t + 1 : ℕ) : ℤ) ((k : ℤ) + 1) - G0 ((0 : ℕ) : ℤ) ((k : ℤ) + 1)) :=
        sum_congr rfl fun k _ => sum_range_sub (fun m : ℕ => G0 (m : ℤ) ((k : ℤ) + 1)) _
    _ = _ := sum_congr rfl fun k _ => by
        rw [Nat.cast_zero, lemma_2_1_G0_zero_left, sub_zero]; push_cast; rfl

/-- `G_0(m,k+1) (m-k-1/2)^2 = -(m+k-1/2)(2m-k) G_0(m,k)`. -/
theorem G0_ratio (m k : ℤ) :
    G0 m (k + 1) * ((m : ℚ) - k - 1 / 2) ^ 2 = -((m : ℚ) + k - 1 / 2) * (2 * m - k) * G0 m k := by
  have e1 : ph (m + k) = ((m : ℚ) + k - 1 / 2) * ph (m + k - 1) := by
    rw [show m + k = (m + k - 1) + 1 by ring, ph_succ]; push_cast; ring_nf
  have e2 : ph (m - k) = ((m : ℚ) - k - 1 / 2) * ph (m - k - 1) := by
    rw [show m - k = (m - k - 1) + 1 by ring, ph_succ]; push_cast; ring_nf
  have f2 : ifa (2 * m - k - 1) = (2 * (m : ℚ) - k) * ifa (2 * m - k) := by
    rw [ifa_rec, show 2 * m - k - 1 + 1 = 2 * m - k by ring]; push_cast; ring
  have s1 : (-1 : ℚ) ^ (k + 1) = -(-1 : ℚ) ^ k := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  simp only [G0, pochZ_half, invFactZ_eq_ifa, show m + (k + 1) - 1 = m + k by ring,
    show m - (k + 1) = m - k - 1 by ring, show 2 * m - (k + 1) = 2 * m - k - 1 by ring]
  rw [e1, e2, f2, s1]
  ring

/-- `f(x) = (1-x)(1+x/2)/(1-x/2)^2`. -/
def fx (x : ℚ) : ℚ := (1 - x) * (1 + x / 2) / (1 - x / 2) ^ 2

/-- `b_j(n) = ∏_{1 ≤ k < j} f(n/k)`. -/
def b (n j : ℕ) : ℚ := ∏ k ∈ Ico 1 j, fx ((n : ℚ) / k)

/-- `T_n = ∑_{j=1}^n b_j(n) n^2/(j-n/2)^2`. -/
def T (n : ℕ) : ℚ := ∑ j ∈ range n, b n (j + 1) * (n : ℚ) ^ 2 / (((j + 1 : ℕ) : ℚ) - n / 2) ^ 2

/-- `C_n = binom(2t,t)/16^t` with `t = (n-1)/2`. -/
def C (n : ℕ) : ℚ := ((2 * ((n - 1) / 2)).choose ((n - 1) / 2) : ℚ) / 16 ^ ((n - 1) / 2)

theorem b_succ (n j : ℕ) : b n (j + 2) = b n (j + 1) * fx ((n : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
  rw [b, b, prod_Ico_succ_top (by omega)]

theorem b_one (n : ℕ) : b n 1 = 1 := by simp [b]

theorem b_last (t : ℕ) : b (2 * t + 1) (2 * t + 2) = 0 := by
  apply prod_eq_zero (i := 2 * t + 1) (by simp)
  rw [div_self (by positivity)]; simp [fx]

private theorem odd_ne (t : ℕ) (j : ℤ) : (2 * (t : ℚ) + 1 - 2 * j) ≠ 0 := by
  intro h
  have : (2 * (t : ℤ) + 1 - 2 * j : ℤ) = 0 := by exact_mod_cast h
  omega

/-- The weights `g_j = -b_j(n) (n/j)(1+n/(2j))/(1-n/(2j))^2`, for `n = 2t+1`. -/
def g (t j : ℕ) : ℚ :=
  -b (2 * t + 1) j * (2 * (2 * t + 1) * (2 * j + (2 * t + 1))) / (2 * j - (2 * t + 1) : ℚ) ^ 2

theorem G0_eq_g (t j : ℕ) :
    G0 ((t : ℤ) + 1) ((j : ℤ) + 2) = G0 ((t : ℤ) + 1) 1 * g t (j + 1) := by
  induction j with
  | zero =>
    have h := G0_ratio ((t : ℤ) + 1) 1
    have hc : (((t : ℤ) + 1 : ℤ) : ℚ) - ((1 : ℤ) : ℚ) - 1 / 2 ≠ 0 := by
      push_cast; intro h0; apply odd_ne t 1; push_cast; linear_combination 2 * h0
    rw [show ((0 : ℕ) : ℤ) + 2 = 1 + 1 by norm_num, eq_div_of_mul_eq (pow_ne_zero 2 hc) h]
    have d1 : (2 * ((0 : ℕ) + 1 : ℚ) - (2 * (t : ℚ) + 1)) ≠ 0 := by
      push_cast; intro h0; apply odd_ne t 1; push_cast; linear_combination -h0
    simp only [g, zero_add, b_one]
    push_cast at d1 ⊢
    field_simp
    ring
  | succ j ih =>
    have h := G0_ratio ((t : ℤ) + 1) ((j : ℤ) + 2)
    rw [ih] at h
    have hc : (((t : ℤ) + 1 : ℤ) : ℚ) - (((j : ℤ) + 2 : ℤ) : ℚ) - 1 / 2 ≠ 0 := by
      push_cast; intro h0; apply odd_ne t ((j : ℤ) + 2); push_cast; linear_combination 2 * h0
    rw [show (((j + 1 : ℕ) : ℤ)) + 2 = (j : ℤ) + 2 + 1 by push_cast; ring,
      eq_div_of_mul_eq (pow_ne_zero 2 hc) h]
    have d1 : (2 * ((j : ℚ) + 1) - (2 * (t : ℚ) + 1)) ≠ 0 := by
      intro h0; apply odd_ne t ((j : ℤ) + 1); push_cast; linear_combination -h0
    have d2 : (2 * ((j : ℚ) + 1 + 1) - (2 * (t : ℚ) + 1)) ≠ 0 := by
      intro h0; apply odd_ne t ((j : ℤ) + 2); push_cast; linear_combination -h0
    have d3 : ((j : ℚ) + 1) * 2 - (2 * (t : ℚ) + 1) ≠ 0 := by
      intro h0; apply odd_ne t ((j : ℤ) + 1); push_cast; linear_combination -h0
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    simp only [g, b_succ, fx]
    push_cast at hc ⊢
    field_simp
    ring

theorem G0_one (t : ℕ) :
    G0 ((t : ℤ) + 1) 1 = -(2 * (t : ℚ) + 1) * C (2 * t + 1) ^ 3 := by
  have hp1 : ph ((t : ℤ) + 1) = ((t : ℚ) + 1 / 2) * poch (1 / 2) t := by rw [ph_succ]; rfl
  have hp0 : ph (t : ℤ) = poch (1 / 2) t := rfl
  have i2 : ifa (2 * ((t : ℤ) + 1)) = 1 / ((2 * t + 2).factorial : ℚ) := by
    rw [show 2 * ((t : ℤ) + 1) = ((2 * t + 2 : ℕ) : ℤ) by push_cast; ring]; rfl
  have i1 : ifa (2 * ((t : ℤ) + 1) - 1) = 1 / ((2 * t + 1).factorial : ℚ) := by
    rw [show 2 * ((t : ℤ) + 1) - 1 = ((2 * t + 1 : ℕ) : ℤ) by push_cast; ring]; rfl
  have hch : ((2 * t).choose t : ℚ) * t.factorial * t.factorial = (2 * t).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
    rw [show 2 * t - t = t by omega] at this
    exact_mod_cast this
  have ht : (2 * t + 1 - 1) / 2 = t := by omega
  have hf : (t.factorial : ℚ) ≠ 0 := by positivity
  simp only [G0, C, ht, pochZ_half, invFactZ_eq_ifa, zpow_one,
    show (t : ℤ) + 1 + 1 - 1 = (t : ℤ) + 1 by ring, show (t : ℤ) + 1 - 1 = t by ring, hp1, hp0,
    i1, i2]
  have hC : ((2 * t).choose t : ℚ) = (2 * t).factorial / (t.factorial * t.factorial) := by
    rw [← hch]; field_simp
  rw [poch_half_eq, show (2 * t + 2) = (2 * t + 1) + 1 by ring, Nat.factorial_succ,
    Nat.factorial_succ, hC, show (16 : ℚ) ^ t = (4 ^ t) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  push_cast
  field_simp
  ring

theorem g_telescope (t j : ℕ) :
    g t (j + 1) = -2 * (b (2 * t + 1) (j + 2) - b (2 * t + 1) (j + 1))
      - 2 * (b (2 * t + 1) (j + 1) * ((2 * t + 1 : ℕ) : ℚ) ^ 2
        / (((j + 1 : ℕ) : ℚ) - ((2 * t + 1 : ℕ) : ℚ) / 2) ^ 2) := by
  have d1 : (2 * ((j : ℚ) + 1) - (2 * (t : ℚ) + 1)) ≠ 0 := by
    intro h0; apply odd_ne t ((j : ℤ) + 1); push_cast; linear_combination -h0
  have d3 : ((j : ℚ) + 1) * 2 - (2 * (t : ℚ) + 1) ≠ 0 := by
    intro h0; apply odd_ne t ((j : ℤ) + 1); push_cast; linear_combination -h0
  have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
  simp only [g, b_succ, fx]
  push_cast
  field_simp
  ring

/-- Lemma 2.2 with `n = 2t+1`: `F(n) = n C_n^3 (2 T_n - 3)`. -/
theorem lemma_2_2_identity (t : ℕ) :
    F (2 * t + 1) = (2 * t + 1 : ℚ) * C (2 * t + 1) ^ 3 * (2 * T (2 * t + 1) - 3) := by
  rw [F, show (2 * t + 1 - 1) / 2 + 1 = t + 1 by omega, sum_A_eq_sum_G0, show 2 * t + 2 = (2 * t + 1) + 1 by ring, sum_range_succ']
  have hs : ∀ j ∈ range (2 * t + 1), G0 ((t : ℤ) + 1) (((j + 1 : ℕ) : ℤ) + 1)
      = G0 ((t : ℤ) + 1) 1 * g t (j + 1) := fun j _ => by
    rw [show ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 by push_cast; ring, G0_eq_g]
  rw [sum_congr rfl hs, ← mul_sum, sum_congr rfl fun j _ => g_telescope t j, sum_sub_distrib,
    ← mul_sum, ← mul_sum, sum_range_sub (fun j => b (2 * t + 1) (j + 1)), b_last, b_one]
  simp only [Nat.cast_zero, zero_add, T]
  rw [G0_one]
  push_cast
  ring

/-- Lemma 2.2: for every odd `n ≥ 1`, `F(n) = n C_n^3 (2 T_n - 3)`. -/
theorem lemma_2_2_identity_odd (n : ℕ) (hn : n % 2 = 1) :
    F n = (n : ℚ) * C n ^ 3 * (2 * T n - 3) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
  rw [lemma_2_2_identity]
  push_cast; ring

end SwisherK3
