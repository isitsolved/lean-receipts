import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Prime-multiple step of the trace determinant in Trinomial-Carries-R2.
The analytic bounds and production of the linear relation are hypotheses.
The primes need only form a finite set with sufficiently large product.
-/
namespace Trinomial.PrimeMultiples

def modulus (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

theorem primes_force_zero (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (z : ℤ) (hd : ∀ p ∈ P, (p : ℤ) ∣ z)
    (hs : z.natAbs < modulus P) : z = 0 := by
  have hprod : (∏ p ∈ P, (p : ℤ)) ∣ z := by
    apply Finset.prod_dvd_of_coprime _ hd
    intro a ha b hb hab
    exact ((Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab).isCoprime
  have hcast : (modulus P : ℤ) ∣ z := by
    simpa [modulus] using hprod
  exact Int.natAbs_eq_zero.mp
    (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hcast) hs)

/-- A Gauss congruence at p*n and the exact trace relation at p*n
force cancellation at n. -/
theorem cancel_at (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D Z : ℕ → ℤ) (d A C F : ℤ) (n : ℕ)
    (hg : ∀ p ∈ P, (p : ℤ) ∣ D (p*n) - D n)
    (hr : ∀ p ∈ P, d * ((p*n : ℕ) : ℤ) * Z (p*n) =
       A + C * D (p*n) + F * ((p*n : ℕ) : ℤ))
    (hs : (A+C*D n).natAbs < modulus P) : A+C*D n = 0 := by
  apply primes_force_zero P hp _ _ hs
  intro p h
  obtain ⟨t, ht⟩ := hg p h
  have eq := hr p h
  rw [Nat.cast_mul] at eq
  refine ⟨d*n*Z (p*n) - F*n - C*t, ?_⟩
  linear_combination -eq - C * ht

/-- Affineness on the sampled primes suffices to rule out nonzero slope. -/
theorem slope_zero (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : ℕ → ℤ)
    (hg : ∀ p ∈ P, (p : ℤ) ∣ D p - D 1)
    (ha : ∀ p ∈ P, D p - D 1 = ((p : ℤ)-1) * (D 2 - D 1))
    (hs : (D 2-D 1).natAbs < modulus P) : D 2 = D 1 := by
  apply sub_eq_zero.mp
  apply primes_force_zero P hp _ _ hs
  intro p h
  obtain ⟨t, ht⟩ := hg p h
  refine ⟨D 2-D 1-t, ?_⟩
  linear_combination ha p h - ht

/-- The small error criterion uses a quarter of the modulus since the
absolute coefficients of a second difference sum to four. -/
theorem affine_by_congruence (D : ℕ → ℤ) (N : ℕ) (B : ℤ) (hB : 0 < B)
    (a b : ℝ) (hdiv : ∀ n, 1 ≤ n → n ≤ N → B ∣ D n - D 1)
    (hfit : ∀ n, 1 ≤ n → n ≤ N →
       |(D n : ℝ) - (a * (n : ℝ) + b)| < (B : ℝ) / 4)
    (p : ℕ) (hp : 1 ≤ p) (hle : p ≤ N) :
    D p - D 1 = ((p : ℤ) - 1) * (D 2 - D 1) := by
  have hdelta (m : ℕ) (hm : 1 ≤ m) (he : m + 2 ≤ N) :
      D (m+2) - D (m+1) = D (m+1) - D m := by
    let z := D (m+2) - D (m+1) - (D (m+1) - D m)
    have hd : B ∣ z := by
      have h := dvd_sub (dvd_sub (hdiv (m+2) (by omega) he)
        (hdiv (m+1) (by omega) (by omega))) (dvd_sub (hdiv (m+1) (by omega)
          (by omega)) (hdiv m hm (by omega)))
      have hz : z = ((D (m+2)-D 1)-(D (m+1)-D 1)) -
          ((D (m+1)-D 1)-(D m-D 1)) := by unfold z; ring
      rw [hz]
      exact h
    have x := abs_lt.mp (hfit m hm (by omega))
    have y := abs_lt.mp (hfit (m+1) (by omega) (by omega))
    have w := abs_lt.mp (hfit (m+2) (by omega) he)
    have heq : -(B : ℝ) < (z : ℝ) ∧ (z : ℝ) < B := by
      dsimp [z]
      push_cast at y w ⊢
      constructor <;> linarith
    have hlo : -B < z := by exact_mod_cast heq.1
    have hhi : z < B := by exact_mod_cast heq.2
    have hz : z.natAbs < B.natAbs := by omega
    have hzero := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
      (Int.natAbs_dvd_natAbs.mpr hd) hz)
    exact sub_eq_zero.mp hzero
  have slopes (m : ℕ) (hm : 1 ≤ m) (he : m+1 ≤ N) :
      D (m+1) - D m = D 2 - D 1 := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m = 0
      · subst m
        rfl
      rw [hdelta m (by omega) he]
      exact ih (by omega) (by omega)
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : p = 0
    · subst p
      norm_num
    have H := ih (by omega) (by omega)
    have S := slopes p (by omega) hle
    push_cast
    linear_combination H + S

/-- Both slope cases give equality of the two ordinary and difference traces.
Here Z(n) in cancel_at is 2*S(n)-D(n). -/
theorem first_two_equal (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D S : ℕ → ℤ) (d A C F : ℤ) (hd : d ≠ 0)
    (hg : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ p ∈ P, (p : ℤ) ∣ D (p*n) - D n)
    (hr : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → d*n*(2*S n-D n) = A + C * D n + F*n)
    (hm : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ p ∈ P,
       d * ((p*n : ℕ) : ℤ) * (2*S (p*n)-D (p*n)) =
       A + C * D (p*n) + F * ((p*n : ℕ) : ℤ))
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → (A+C*D n).natAbs < modulus P)
    (ha : C = 0 → ∀ p ∈ P, D p - D 1 = ((p : ℤ)-1) * (D 2-D 1))
    (hb : (D 2-D 1).natAbs < modulus P) :
    D 1 = D 2 ∧ S 1 = S 2 := by
  have can (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 2) :=
    cancel_at P hp D (fun i => 2*S i-D i) d A C F n
      (hg n h₁ h₂) (hm n h₁ h₂) (hs n h₁ h₂)
  have c1 := can 1 (by decide) (by decide)
  have c2 := can 2 (by decide) (by decide)
  have hD : D 1 = D 2 := by
    by_cases hC : C = 0
    · have hgp : ∀ p ∈ P, (p : ℤ) ∣ D p - D 1 := by
        simpa using hg 1 (by decide) (by decide)
      exact (slope_zero P hp D hgp (ha hC) hb).symm
    · apply mul_left_cancel₀ hC
      linear_combination c1 - c2
  refine ⟨hD, ?_⟩
  have h1 := hr 1 (by decide) (by decide)
  have h2 := hr 2 (by decide) (by decide)
  norm_num at h1 h2
  have hz : 4*d*(S 1-S 2) = 0 := by
    linear_combination 2*h1 - h2 + 2*c1 - c2 + 2*d*hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hd))

/-- Joint version using a single rank relation on the interval. -/
theorem trace_transfer (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (N : ℕ) (hN : 2 ≤ N) (hP : ∀ p ∈ P, 2 * p ≤ N)
    (D S : ℕ → ℤ) (B d A C F : ℤ) (hd : d ≠ 0) (hB : 0 < B)
    (hg : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ p ∈ P, (p : ℤ) ∣ D (p*n) - D n)
    (hr : ∀ n : ℕ, 1 ≤ n → n ≤ N → d*n*(2*S n-D n) = A + C * D n + F*n)
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → (A+C*D n).natAbs < modulus P)
    (hb : (D 2-D 1).natAbs < modulus P)
    (hdiv : ∀ n, 1 ≤ n → n ≤ N → B ∣ D n - D 1)
    (hfit : C = 0 → ∃ a b : ℝ, ∀ n, 1 ≤ n → n ≤ N →
       |(D n : ℝ) - (a * (n : ℝ) + b)| < (B : ℝ) / 4) :
    D 1 = D 2 ∧ S 1 = S 2 := by
  apply first_two_equal P hp D S d A C F hd hg _ _ hs _ hb
  · exact fun n hn hn' => hr n hn (hn'.trans hN)
  · intro n hn hn' p h
    have hpos := (hp p h).pos
    apply hr (p*n) (Nat.mul_pos hpos hn)
    rw [mul_comm p n]
    exact le_trans (Nat.mul_le_mul_right p hn') (hP p h)
  · intro hc p h
    obtain ⟨a,b,hab⟩ := hfit hc
    have hpn := hP p h
    exact affine_by_congruence D N B hB a b hdiv hab p (hp p h).pos (by omega)

#print axioms trace_transfer
#print axioms primes_force_zero
#print axioms cancel_at
#print axioms slope_zero
#print axioms affine_by_congruence
#print axioms first_two_equal

end Trinomial.PrimeMultiples
