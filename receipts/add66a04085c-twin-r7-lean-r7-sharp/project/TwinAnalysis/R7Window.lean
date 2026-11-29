/-
The r = 7 window rule: windows, sharpness at 241, the chain argument, and the range of m checked by the Lean kernel.

W(m) = (m, m + √m/4] is written without square roots: n ∈ W(m) iff m < n and 16 (n − m)² ≤ m.
Theorem 1 of iis:2611.00430 (for every m ≥ 242 the window W(m) contains an odd n with Ω(n) + Ω(n+2) ≤ 7) is the
proposition `R7Rule`. Here Lean proves:
  * `r7_sharp`: W(241) contains no such n (the only odd n in it is 243, and Ω(243) + Ω(245) = 5 + 3 = 8);
  * `cover_of_chain`: the chain argument of the certificate (every m between two consecutive chain elements has the
    later one in its window);
  * `r7_upto`: Theorem 1 for 242 ≤ m ≤ 10⁵, by chains that the kernel builds and checks (`decide +kernel`, trial
    division proved sound in `OmegaCheck.lean`; the kernel reduces everything itself);
  * `r7Rule_of_large`: Theorem 1 for m > 10⁵ implies Theorem 1, so that range is all that is left outside Lean.
-/
import Mathlib
import TwinAnalysis.OmegaCheck

namespace TwinAnalysis
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `n ∈ W(m) = (m, m + √m/4]`: m < n and 16 (n − m)² ≤ m. -/
def InWindow (m n : ℕ) : Prop := m < n ∧ 16 * (n - m) ^ 2 ≤ m

/-- The window W(m) contains an odd n with Ω(n) + Ω(n+2) ≤ 7. -/
def GoodWindow (m : ℕ) : Prop := ∃ n : ℕ, InWindow m n ∧ Odd n ∧ Ω n + Ω (n + 2) ≤ 7

/-- Theorem 1 of iis:2611.00430 (the r = 7 window rule), as a proposition. -/
def R7Rule : Prop := ∀ m : ℕ, 242 ≤ m → GoodWindow m

/-- If n ∈ W(a) and a ≤ m < n, then n ∈ W(m). -/
theorem inWindow_of_le {a m n : ℕ} (h : InWindow a n) (ham : a ≤ m) (hmn : m < n) : InWindow m n := by
  refine ⟨hmn, ?_⟩
  have h1 : n - m ≤ n - a := by omega
  have h2 : 16 * (n - m) ^ 2 ≤ 16 * (n - a) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h1 2)
  have h3 := h.2
  omega

/-- The chain argument: if c(j+1) ∈ W(c(j)) and c(j+1) has property `good` for all j < J, then every m with
c(0) ≤ m < c(J) has an n ∈ W(m) with property `good`. -/
theorem cover_of_chain (c : ℕ → ℕ) (good : ℕ → Prop) :
    ∀ J : ℕ, (∀ j < J, InWindow (c j) (c (j + 1)) ∧ good (c (j + 1))) →
      ∀ m, c 0 ≤ m → m < c J → ∃ n, InWindow m n ∧ good n := by
  intro J
  induction J with
  | zero =>
    intro _ m h0 h1
    omega
  | succ J ih =>
    intro h m h0 h1
    by_cases hm : m < c J
    · exact ih (fun j hj => h j (by omega)) m h0 hm
    · obtain ⟨hw, hg⟩ := h J (by omega)
      exact ⟨c (J + 1), inWindow_of_le hw (by omega) h1, hg⟩

lemma omega_243 : Ω 243 = 5 := by
  have h : (243 : ℕ) = 3 ^ 5 := by norm_num
  rw [h, cardFactors_apply_prime_pow Nat.prime_three]

lemma omega_245 : Ω 245 = 3 := by
  have h5 : Ω 5 = 1 := cardFactors_apply_prime (by norm_num)
  have h49 : Ω (7 ^ 2) = 2 := cardFactors_apply_prime_pow (by norm_num)
  have hm : Ω (5 * 7 ^ 2) = Ω 5 + Ω (7 ^ 2) := cardFactors_mul (by norm_num) (by norm_num)
  have h : (245 : ℕ) = 5 * 7 ^ 2 := by norm_num
  rw [h]
  omega

/-- The bound 242 is sharp: W(241) contains no odd n with Ω(n) + Ω(n+2) ≤ 7. -/
theorem r7_sharp : ¬ GoodWindow 241 := by
  rintro ⟨n, ⟨h1, h2⟩, hodd, hΩ⟩
  have h3 : n - 241 ≤ 3 := by
    by_contra hc
    have h4 : 4 ≤ n - 241 := by omega
    have h5 := Nat.pow_le_pow_left h4 2
    have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
    omega
  have hn : n = 242 ∨ n = 243 ∨ n = 244 := by omega
  rcases hn with rfl | rfl | rfl
  · rcases hodd with ⟨j, hj⟩
    omega
  · rw [show (243 : ℕ) + 2 = 245 by norm_num, omega_243, omega_245] at hΩ
    omega
  · rcases hodd with ⟨j, hj⟩
    omega

/-! ### The range checked by the kernel -/

/-- n is odd, lies in W(m), and Ω(n) + Ω(n+2) ≤ 7 (certified by trial division). -/
def stepOK (m n : ℕ) : Bool :=
  decide (m < n) && decide (16 * (n - m) ^ 2 ≤ m) && n % 2 == 1 && goodB n

theorem stepOK_sound {m n : ℕ} (h : stepOK m n = true) : InWindow m n ∧ Odd n ∧ Ω n + Ω (n + 2) ≤ 7 := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨h1, h2⟩, Nat.odd_iff.mpr h3, goodB_sound (by omega) h4⟩

/-- Search n, n − 1, …, n − t + 1 for the first n' with `stepOK m n'`. -/
def searchDown : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | t + 1, m, n => if stepOK m n then some n else searchDown t m (n - 1)

theorem searchDown_sound : ∀ (t m n x : ℕ), searchDown t m n = some x → stepOK m x = true := by
  intro t
  induction t with
  | zero =>
    intro m n x h
    simp [searchDown] at h
  | succ t ih =>
    intro m n x h
    simp only [searchDown] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq] at h
      subst h
      exact hs
    · exact ih m (n - 1) x h

/-- Raise s while 16 (s + 1)² ≤ m (at most `fuel` times). -/
def grow : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | fuel + 1, m, s => if 16 * (s + 1) ^ 2 ≤ m then grow fuel m (s + 1) else s

/-- The chain from m: take the largest n ≤ m + s' with `stepOK m n` (s' = the largest s with 16 s² ≤ m, found by
`grow`), continue from n, and stop with `true` once m > M. -/
def chainFrom : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, M, m, s =>
    if M < m then true
    else
      match searchDown (grow 8 m s + 1) m (m + grow 8 m s) with
      | some n => chainFrom fuel M n (grow 8 m s)
      | none => false

/-- Soundness of the chain: `chainFrom fuel M m s = true` gives a good window W(x) for every m ≤ x ≤ M. -/
theorem chainFrom_sound : ∀ (fuel M m s : ℕ), chainFrom fuel M m s = true →
    ∀ x, m ≤ x → x ≤ M → GoodWindow x := by
  intro fuel
  induction fuel with
  | zero =>
    intro M m s h
    simp [chainFrom] at h
  | succ fuel ih =>
    intro M m s h x hmx hxM
    simp only [chainFrom] at h
    by_cases hM : M < m
    · omega
    rw [if_neg hM] at h
    split at h
    · rename_i n hn
      obtain ⟨hw, hodd, hΩ⟩ := stepOK_sound (searchDown_sound _ _ _ _ hn)
      by_cases hxn : x < n
      · exact ⟨n, inWindow_of_le hw hmx hxn, hodd, hΩ⟩
      · exact ih M n _ h x (by omega) hxM
    · exact absurd h (by simp)

-- One segment at a time: elaborating the segments in parallel threads would add up their memory.
set_option Elab.async false

/-! The kernel checks the chain in 25 segments [242, 4241], [4242, 8241], …, [96242, 100000]. Each segment is a
separate theorem, so the kernel's memory is released between them (one check of the whole range at once needs
about 8 GB). Each segment starts afresh at its left end a, with s = the largest s such that 16 s² ≤ a. -/

theorem chain_seg_00 : chainFrom 4001 4241 242 3 = true := by
  decide +kernel

theorem chain_seg_01 : chainFrom 4001 8241 4242 16 = true := by
  decide +kernel

theorem chain_seg_02 : chainFrom 4001 12241 8242 22 = true := by
  decide +kernel

theorem chain_seg_03 : chainFrom 4001 16241 12242 27 = true := by
  decide +kernel

theorem chain_seg_04 : chainFrom 4001 20241 16242 31 = true := by
  decide +kernel

theorem chain_seg_05 : chainFrom 4001 24241 20242 35 = true := by
  decide +kernel

theorem chain_seg_06 : chainFrom 4001 28241 24242 38 = true := by
  decide +kernel

theorem chain_seg_07 : chainFrom 4001 32241 28242 42 = true := by
  decide +kernel

theorem chain_seg_08 : chainFrom 4001 36241 32242 44 = true := by
  decide +kernel

theorem chain_seg_09 : chainFrom 4001 40241 36242 47 = true := by
  decide +kernel

theorem chain_seg_10 : chainFrom 4001 44241 40242 50 = true := by
  decide +kernel

theorem chain_seg_11 : chainFrom 4001 48241 44242 52 = true := by
  decide +kernel

theorem chain_seg_12 : chainFrom 4001 52241 48242 54 = true := by
  decide +kernel

theorem chain_seg_13 : chainFrom 4001 56241 52242 57 = true := by
  decide +kernel

theorem chain_seg_14 : chainFrom 4001 60241 56242 59 = true := by
  decide +kernel

theorem chain_seg_15 : chainFrom 4001 64241 60242 61 = true := by
  decide +kernel

theorem chain_seg_16 : chainFrom 4001 68241 64242 63 = true := by
  decide +kernel

theorem chain_seg_17 : chainFrom 4001 72241 68242 65 = true := by
  decide +kernel

theorem chain_seg_18 : chainFrom 4001 76241 72242 67 = true := by
  decide +kernel

theorem chain_seg_19 : chainFrom 4001 80241 76242 69 = true := by
  decide +kernel

theorem chain_seg_20 : chainFrom 4001 84241 80242 70 = true := by
  decide +kernel

theorem chain_seg_21 : chainFrom 4001 88241 84242 72 = true := by
  decide +kernel

theorem chain_seg_22 : chainFrom 4001 92241 88242 74 = true := by
  decide +kernel

theorem chain_seg_23 : chainFrom 4001 96241 92242 75 = true := by
  decide +kernel

theorem chain_seg_24 : chainFrom 3760 100000 96242 77 = true := by
  decide +kernel

/-- Theorem 1 for 242 ≤ m ≤ 10⁵, checked by the Lean kernel. -/
theorem r7_upto (m : ℕ) (h1 : 242 ≤ m) (h2 : m ≤ 100000) : GoodWindow m := by
  by_cases c00 : m ≤ 4241
  · exact chainFrom_sound _ _ _ _ chain_seg_00 m h1 c00
  by_cases c01 : m ≤ 8241
  · exact chainFrom_sound _ _ _ _ chain_seg_01 m (by omega) c01
  by_cases c02 : m ≤ 12241
  · exact chainFrom_sound _ _ _ _ chain_seg_02 m (by omega) c02
  by_cases c03 : m ≤ 16241
  · exact chainFrom_sound _ _ _ _ chain_seg_03 m (by omega) c03
  by_cases c04 : m ≤ 20241
  · exact chainFrom_sound _ _ _ _ chain_seg_04 m (by omega) c04
  by_cases c05 : m ≤ 24241
  · exact chainFrom_sound _ _ _ _ chain_seg_05 m (by omega) c05
  by_cases c06 : m ≤ 28241
  · exact chainFrom_sound _ _ _ _ chain_seg_06 m (by omega) c06
  by_cases c07 : m ≤ 32241
  · exact chainFrom_sound _ _ _ _ chain_seg_07 m (by omega) c07
  by_cases c08 : m ≤ 36241
  · exact chainFrom_sound _ _ _ _ chain_seg_08 m (by omega) c08
  by_cases c09 : m ≤ 40241
  · exact chainFrom_sound _ _ _ _ chain_seg_09 m (by omega) c09
  by_cases c10 : m ≤ 44241
  · exact chainFrom_sound _ _ _ _ chain_seg_10 m (by omega) c10
  by_cases c11 : m ≤ 48241
  · exact chainFrom_sound _ _ _ _ chain_seg_11 m (by omega) c11
  by_cases c12 : m ≤ 52241
  · exact chainFrom_sound _ _ _ _ chain_seg_12 m (by omega) c12
  by_cases c13 : m ≤ 56241
  · exact chainFrom_sound _ _ _ _ chain_seg_13 m (by omega) c13
  by_cases c14 : m ≤ 60241
  · exact chainFrom_sound _ _ _ _ chain_seg_14 m (by omega) c14
  by_cases c15 : m ≤ 64241
  · exact chainFrom_sound _ _ _ _ chain_seg_15 m (by omega) c15
  by_cases c16 : m ≤ 68241
  · exact chainFrom_sound _ _ _ _ chain_seg_16 m (by omega) c16
  by_cases c17 : m ≤ 72241
  · exact chainFrom_sound _ _ _ _ chain_seg_17 m (by omega) c17
  by_cases c18 : m ≤ 76241
  · exact chainFrom_sound _ _ _ _ chain_seg_18 m (by omega) c18
  by_cases c19 : m ≤ 80241
  · exact chainFrom_sound _ _ _ _ chain_seg_19 m (by omega) c19
  by_cases c20 : m ≤ 84241
  · exact chainFrom_sound _ _ _ _ chain_seg_20 m (by omega) c20
  by_cases c21 : m ≤ 88241
  · exact chainFrom_sound _ _ _ _ chain_seg_21 m (by omega) c21
  by_cases c22 : m ≤ 92241
  · exact chainFrom_sound _ _ _ _ chain_seg_22 m (by omega) c22
  by_cases c23 : m ≤ 96241
  · exact chainFrom_sound _ _ _ _ chain_seg_23 m (by omega) c23
  exact chainFrom_sound _ _ _ _ chain_seg_24 m (by omega) h2

/-- What is left outside Lean: Theorem 1 for m > 10⁵ implies Theorem 1. -/
theorem r7Rule_of_large (h : ∀ m : ℕ, 100000 < m → GoodWindow m) : R7Rule := by
  intro m hm
  by_cases h2 : m ≤ 100000
  · exact r7_upto m hm h2
  · exact h m (by omega)

end TwinAnalysis
