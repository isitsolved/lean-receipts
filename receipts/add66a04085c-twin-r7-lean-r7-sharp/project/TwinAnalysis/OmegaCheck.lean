/-
A checker for upper bounds on Ω (prime factors counted with multiplicity) that the Lean kernel can run, with a proof
that it is sound. `omegaRem fuel n d k` divides `n` by `d, d + 1, …` (trial division); if it returns `some r`, then
Ω(n) + r ≤ k. Nothing here is trusted beyond the kernel: no compiled code is run and no axiom is added.
-/
import Mathlib

namespace TwinAnalysis
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Trial division. `omegaRem fuel n d k = some r` means: dividing out prime factors of `n` (all of which are at
least `d`) used up `k - r` units of the budget `k`. `fuel` bounds the number of steps; running out returns `none`. -/
def omegaRem : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel + 1, n, d, k =>
    if n = 1 then some k
    else if k = 0 then none
    else if n < d * d then some (k - 1)
    else if n % d = 0 then omegaRem fuel (n / d) d (k - 1)
    else omegaRem fuel n (d + 1) k

/-- Soundness of the checker: if every prime factor of `n > 0` is at least `d ≥ 2` and `omegaRem fuel n d k = some r`,
then `Ω n + r ≤ k`. -/
theorem omegaRem_sound : ∀ (fuel n d k r : ℕ), 0 < n → 2 ≤ d →
    (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) → omegaRem fuel n d k = some r → Ω n + r ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d k r _ _ _ h
    simp [omegaRem] at h
  | succ fuel ih =>
    intro n d k r hn hd hp h
    simp only [omegaRem] at h
    by_cases h1 : n = 1
    · rw [if_pos h1] at h
      subst h1
      simp only [Option.some.injEq] at h
      subst h
      simp
    rw [if_neg h1] at h
    by_cases hk : k = 0
    · rw [if_pos hk] at h
      exact absurd h (by simp)
    rw [if_neg hk] at h
    by_cases hlt : n < d * d
    · rw [if_pos hlt] at h
      simp only [Option.some.injEq] at h
      -- n has no prime factor below d and n < d², so n is prime
      have hprime : n.Prime := by
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self hn hnp
        have hge := hp (Nat.minFac n) (Nat.minFac_prime h1) (Nat.minFac_dvd n)
        have hdd : d * d ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul hge hge
        rw [pow_two] at hsq
        omega
      rw [cardFactors_apply_prime hprime]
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
      have hrec := ih q d (k - 1) r hq0 hd
        (fun p pp pq => hp p pp (by rw [hq]; exact Dvd.dvd.mul_left pq d)) h
      rw [hq, cardFactors_mul (by omega) (by omega), cardFactors_apply_prime hdprime]
      omega
    · rw [if_neg hdiv] at h
      refine ih n (d + 1) k r hn (by omega) ?_ h
      intro p pp pn
      have hge := hp p pp pn
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        exact absurd (Nat.mod_eq_zero_of_dvd pn) hdiv
      · omega

/-- `Ω n ≤ k`, certified by trial division. -/
def omegaLe (n k : ℕ) : Bool := (omegaRem (n + 2) n 2 k).isSome

theorem omegaLe_sound {n k : ℕ} (hn : 0 < n) (h : omegaLe n k = true) : Ω n ≤ k := by
  unfold omegaLe at h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  have := omegaRem_sound (n + 2) n 2 k r hn le_rfl (fun p pp _ => pp.two_le) hr
  omega

/-- `Ω n + Ω (n + 2) ≤ 7`, certified by trial division (the budget left by `n` is passed on to `n + 2`). -/
def goodB (n : ℕ) : Bool :=
  match omegaRem (n + 2) n 2 7 with
  | some r => omegaLe (n + 2) r
  | none => false

theorem goodB_sound {n : ℕ} (hn : 0 < n) (h : goodB n = true) : Ω n + Ω (n + 2) ≤ 7 := by
  unfold goodB at h
  split at h
  · rename_i r hr
    have h1 := omegaRem_sound (n + 2) n 2 7 r hn le_rfl (fun p pp _ => pp.two_le) hr
    have h2 := omegaLe_sound (by omega) h
    omega
  · exact absurd h (by simp)

end TwinAnalysis
