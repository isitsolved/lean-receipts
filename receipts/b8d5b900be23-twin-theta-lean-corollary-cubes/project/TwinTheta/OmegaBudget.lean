/-
Upper bounds on Ω (prime factors counted with multiplicity) that the Lean kernel can check, with a proof that they
are sound. `omegaUpTo fuel n d k` divides `n` by `d, d + 1, …` (trial division) with a budget of `k` prime factors
and stops early: once the remaining cofactor c (no prime factor below d) satisfies c < d^(k+1), it has at most k prime
factors, because d^Ω(c) ≤ c (`pow_cardFactors_le`). Nothing here is trusted beyond the kernel: no compiled code is run
and no axiom is added.
-/
import Mathlib

namespace TwinTheta
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- If every prime factor of n > 0 is at least d, then d^Ω(n) ≤ n. -/
theorem pow_cardFactors_le : ∀ (n d : ℕ), 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) → d ^ Ω n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn hp
    by_cases h1 : n = 1
    · subst h1
      simp
    · set p := Nat.minFac n with hpdef
      have hpp : p.Prime := Nat.minFac_prime h1
      obtain ⟨q, hq⟩ : p ∣ n := Nat.minFac_dvd n
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0, mul_zero] at hq
          omega
        · exact h0
      have hp2 := hpp.two_le
      have hqn : q < n := by
        rw [hq]
        nlinarith
      have hpq : ∀ p' : ℕ, p'.Prime → p' ∣ q → d ≤ p' := fun p' pp pq =>
        hp p' pp (by rw [hq]; exact Dvd.dvd.mul_left pq p)
      have ihq := ih q hqn d hq0 hpq
      have hd : d ≤ p := hp p hpp (Nat.minFac_dvd n)
      have hΩ : Ω n = Ω q + 1 := by
        rw [hq, cardFactors_mul (by omega) (by omega), cardFactors_apply_prime hpp]
        ring
      rw [hΩ, pow_succ]
      calc d ^ Ω q * d ≤ q * p := Nat.mul_le_mul ihq hd
        _ = n := by rw [hq]; ring

/-- Trial division with a budget. `omegaUpTo fuel n d k = true` means: the prime factors of `n` (all of which are at
least `d`) number at most `k`. `fuel` bounds the number of steps; running out returns `false`. -/
def omegaUpTo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, n, d, k =>
    if n = 1 then true
    else if k = 0 then false
    else if n < d ^ (k + 1) then true
    else if n % d = 0 then omegaUpTo fuel (n / d) d (k - 1)
    else omegaUpTo fuel n (d + 1) k

/-- Soundness of the checker: if every prime factor of `n > 0` is at least `d ≥ 2` and `omegaUpTo fuel n d k = true`,
then `Ω n ≤ k`. -/
theorem omegaUpTo_sound : ∀ (fuel n d k : ℕ), 0 < n → 2 ≤ d →
    (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) → omegaUpTo fuel n d k = true → Ω n ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d k _ _ _ h
    simp [omegaUpTo] at h
  | succ fuel ih =>
    intro n d k hn hd hp h
    rw [omegaUpTo] at h
    by_cases h1 : n = 1
    · subst h1
      simp
    rw [if_neg h1] at h
    by_cases hk : k = 0
    · rw [if_pos hk] at h
      exact absurd h (by simp)
    rw [if_neg hk] at h
    by_cases hlt : n < d ^ (k + 1)
    · -- d^Ω(n) ≤ n < d^(k+1), so Ω(n) < k + 1
      have hle := pow_cardFactors_le n d hn hp
      by_contra hc
      have hk1 : k + 1 ≤ Ω n := by omega
      have h2 := Nat.pow_le_pow_right (by omega : d > 0) hk1
      omega
    rw [if_neg hlt] at h
    by_cases hdiv : n % d = 0
    · rw [if_pos hdiv] at h
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      -- d divides n and n has no prime factor below d, so d is prime
      have hdprime : d.Prime := by
        have hmf : (Nat.minFac d).Prime := Nat.minFac_prime (by omega)
        have hle : Nat.minFac d ≤ d := Nat.minFac_le (by omega)
        have hge : d ≤ Nat.minFac d := hp _ hmf ((Nat.minFac_dvd d).trans hdvd)
        have heq : Nat.minFac d = d := le_antisymm hle hge
        rw [← heq]
        exact hmf
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0
          omega
        · exact h0
      have hnd : n / d = q := by
        rw [hq]
        exact Nat.mul_div_cancel_left q (by omega)
      rw [hnd] at h
      have hrec := ih q d (k - 1) hq0 hd
        (fun p pp pq => hp p pp (by rw [hq]; exact Dvd.dvd.mul_left pq d)) h
      rw [hq, cardFactors_mul (by omega) (by omega), cardFactors_apply_prime hdprime]
      omega
    · rw [if_neg hdiv] at h
      refine ih n (d + 1) k hn (by omega) ?_ h
      intro p pp pn
      have hge := hp p pp pn
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        exact absurd (Nat.mod_eq_zero_of_dvd pn) hdiv
      · omega

/-- `Ω n + Ω (n + 2) ≤ r`, certified by trying the splits k + (r − k) for k in the list `ks` (fuel `F` for each
trial division). -/
def goodR (F r : ℕ) (ks : List ℕ) (n : ℕ) : Bool :=
  ks.any (fun k => decide (k ≤ r) && omegaUpTo F n 2 k && omegaUpTo F (n + 2) 2 (r - k))

theorem goodR_sound {F r : ℕ} {ks : List ℕ} {n : ℕ} (hn : 0 < n) (h : goodR F r ks n = true) :
    Ω n + Ω (n + 2) ≤ r := by
  unfold goodR at h
  rw [List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hkr, h1⟩, h2⟩ := hk
  have a1 := omegaUpTo_sound F n 2 k hn le_rfl (fun p pp _ => pp.two_le) h1
  have a2 := omegaUpTo_sound F (n + 2) 2 (r - k) (by omega) le_rfl (fun p pp _ => pp.two_le) h2
  omega

end TwinTheta
