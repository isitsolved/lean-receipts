/-
Corollaries of the r = 7 window rule (Theorem 1 of iis:2611.00430, the proposition `R7Rule`):
  * `corollary_squares`: for every k ≥ 2 there is an odd n with k² < n < n + 2 < (k+1)² and Ω(n) + Ω(n+2) ≤ 7;
  * `corollary_p3`: for every m ≥ 1 there is t with m < t ≤ m + 2 + √m/4 and Ω(t) ≤ 3;
  * `corollary_p3_squares`: for every k ≥ 1 there is t with k² < t < (k+1)² and Ω(t) ≤ 3.
The large cases follow from `R7Rule`; the small cases (2 ≤ k ≤ 15 and 1 ≤ m ≤ 241) are checked by the kernel.
-/
import Mathlib
import TwinAnalysis.R7Window

namespace TwinAnalysis
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The first n' ∈ {n, n + 1, …, n + t − 1} with `P n'`. -/
def searchUp (P : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | t + 1, n => if P n then some n else searchUp P t (n + 1)

theorem searchUp_sound (P : ℕ → Bool) : ∀ (t n x : ℕ), searchUp P t n = some x → P x = true := by
  intro t
  induction t with
  | zero =>
    intro n x h
    simp [searchUp] at h
  | succ t ih =>
    intro n x h
    simp only [searchUp] at h
    split at h
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst h
      exact hp
    · exact ih (n + 1) x h

theorem exists_of_searchUp {P : ℕ → Bool} {t n : ℕ} (h : (searchUp P t n).isSome = true) :
    ∃ x, P x = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact ⟨x, searchUp_sound P t n x hx⟩

/-- 16 d² ≤ k² implies 4 d ≤ k. -/
lemma four_mul_le_of_sixteen_sq {d k : ℕ} (h : 16 * d ^ 2 ≤ k ^ 2) : 4 * d ≤ k := by
  by_contra hc
  have hc' : k < 4 * d := Nat.lt_of_not_le hc
  have hlt : k ^ 2 < (4 * d) ^ 2 := Nat.pow_lt_pow_left hc' (by norm_num)
  have e1 : (4 * d) ^ 2 = 16 * d ^ 2 := by ring
  omega

/-- k ≥ 16 implies k² ≥ 242. -/
lemma sq_ge_242 {k : ℕ} (hk : 16 ≤ k) : 242 ≤ k ^ 2 := by
  have h := Nat.pow_le_pow_left hk 2
  have h256 : (16 : ℕ) ^ 2 = 256 := by norm_num
  omega

/-- n is odd, k² < n, n + 2 < (k+1)², and Ω(n) + Ω(n+2) ≤ 7 (certified by trial division). -/
def sqOK (k n : ℕ) : Bool :=
  decide (k ^ 2 < n) && decide (n + 2 < (k + 1) ^ 2) && n % 2 == 1 && goodB n

/-- The kernel finds such an n for every k = 2, …, 15. -/
theorem squares_small_check :
    (List.range 14).all
      (fun i => (searchUp (sqOK (i + 2)) (2 * (i + 2) + 1) ((i + 2) ^ 2 + 1)).isSome) = true := by
  decide +kernel

theorem squares_small (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ 15) :
    ∃ n : ℕ, k ^ 2 < n ∧ n + 2 < (k + 1) ^ 2 ∧ Odd n ∧ Ω n + Ω (n + 2) ≤ 7 := by
  have h := List.all_eq_true.mp squares_small_check (k - 2) (List.mem_range.mpr (by omega))
  rw [show k - 2 + 2 = k by omega] at h
  obtain ⟨n, hn⟩ := exists_of_searchUp h
  simp only [sqOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
  exact ⟨n, h1, h2, Nat.odd_iff.mpr h3, goodB_sound (by omega) h4⟩

/-- Corollary 2: for every k ≥ 2 there is an odd n with k² < n < n + 2 < (k+1)² and Ω(n) + Ω(n+2) ≤ 7. -/
theorem corollary_squares (h : R7Rule) (k : ℕ) (hk : 2 ≤ k) :
    ∃ n : ℕ, k ^ 2 < n ∧ n + 2 < (k + 1) ^ 2 ∧ Odd n ∧ Ω n + Ω (n + 2) ≤ 7 := by
  by_cases hk16 : 16 ≤ k
  · obtain ⟨n, ⟨h1, h2⟩, hodd, hΩ⟩ := h (k ^ 2) (sq_ge_242 hk16)
    have h3 : 4 * (n - k ^ 2) ≤ k := four_mul_le_of_sixteen_sq h2
    refine ⟨n, h1, ?_, hodd, hΩ⟩
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [hsq]
    omega
  · exact squares_small k hk (by omega)

/-- m < t, 16 (t − (m+2))² ≤ m (that is t ≤ m + 2 + √m/4), and Ω(t) ≤ 3 (certified by trial division). -/
def p3OK (m t : ℕ) : Bool :=
  decide (m < t) && decide (16 * (t - (m + 2)) ^ 2 ≤ m) && omegaLe t 3

/-- The kernel finds such a t for every m = 1, …, 241. -/
theorem p3_small_check :
    (List.range 241).all (fun i => (searchUp (p3OK (i + 1)) 8 (i + 2)).isSome) = true := by
  decide +kernel

theorem p3_small (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 241) :
    ∃ t : ℕ, m < t ∧ 16 * (t - (m + 2)) ^ 2 ≤ m ∧ Ω t ≤ 3 := by
  have h := List.all_eq_true.mp p3_small_check (m - 1) (List.mem_range.mpr (by omega))
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at h
  obtain ⟨t, ht⟩ := exists_of_searchUp h
  simp only [p3OK, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  exact ⟨t, h1, h2, omegaLe_sound (by omega) h3⟩

/-- Corollary 3: for every m ≥ 1 the interval (m, m + 2 + √m/4] contains t with Ω(t) ≤ 3. -/
theorem corollary_p3 (h : R7Rule) (m : ℕ) (hm : 1 ≤ m) :
    ∃ t : ℕ, m < t ∧ 16 * (t - (m + 2)) ^ 2 ≤ m ∧ Ω t ≤ 3 := by
  by_cases h242 : 242 ≤ m
  · obtain ⟨n, ⟨h1, h2⟩, -, hΩ⟩ := h m h242
    by_cases hn : Ω n ≤ 3
    · refine ⟨n, h1, ?_, hn⟩
      have h4 : n - (m + 2) ≤ n - m := by omega
      have h5 : 16 * (n - (m + 2)) ^ 2 ≤ 16 * (n - m) ^ 2 :=
        Nat.mul_le_mul (le_refl 16) (Nat.pow_le_pow_left h4 2)
      omega
    · refine ⟨n + 2, by omega, ?_, by omega⟩
      have h4 : n + 2 - (m + 2) = n - m := by omega
      rw [h4]
      exact h2
  · exact p3_small m hm (by omega)

/-- Corollary 3 at squares: for every k ≥ 1 there is t with k² < t < (k+1)² and Ω(t) ≤ 3. -/
theorem corollary_p3_squares (h : R7Rule) (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ, k ^ 2 < t ∧ t < (k + 1) ^ 2 ∧ Ω t ≤ 3 := by
  obtain ⟨t, h1, h2, hΩ⟩ := corollary_p3 h (k ^ 2) (Nat.one_le_pow _ _ (by omega))
  have h3 : 4 * (t - (k ^ 2 + 2)) ≤ k := four_mul_le_of_sixteen_sq h2
  refine ⟨t, h1, ?_, hΩ⟩
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  rw [hsq]
  omega

end TwinAnalysis
