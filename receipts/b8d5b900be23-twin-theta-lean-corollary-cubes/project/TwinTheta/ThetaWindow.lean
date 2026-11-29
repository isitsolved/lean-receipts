/-
Windows (m, m + m^θ] with θ = P/Q, written without real powers: n ∈ W_θ(m) iff m < n and (n − m)^Q ≤ m^P.
The two rules of the note, as propositions:
  * `Rule6` (Theorem 1): for every m ≥ 4, W_{3/5}(m) contains an odd n with Ω(n) + Ω(n+2) ≤ 6;
  * `Rule5` (Theorem 2): for every m ≥ 2, W_{4/5}(m) contains an odd n with Ω(n) + Ω(n+2) ≤ 5.
Here Lean proves:
  * `rule6_sharp`, `rule5_sharp`: the thresholds are sharp, since W_{3/5}(3) = (3, 4.93…] and W_{4/5}(1) = (1, 2] contain
    no odd number (and W_{3/5}(1) neither, while W_{3/5}(2) is good: `good6_two`);
  * `cover_of_chainT`: the chain argument (every m between two consecutive chain elements has the later one in its
    window);
  * `rule6_upto`, `rule5_upto`: Theorem 1 for 4 ≤ m ≤ 10⁶ and Theorem 2 for 2 ≤ m ≤ 10⁷, by chains that the kernel
    builds and checks (`decide +kernel`; the Ω bounds come from `goodR`, proved sound in `OmegaBudget.lean`);
  * `rule6_of_large`, `rule5_of_large`: the ranges m > 10⁶ and m > 10⁷ are all that is left outside Lean.
-/
import Mathlib
import TwinTheta.OmegaBudget

namespace TwinTheta
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `n ∈ W_θ(m) = (m, m + m^θ]` for θ = P/Q: m < n and (n − m)^Q ≤ m^P. -/
def InWindowT (P Q m n : ℕ) : Prop := m < n ∧ (n - m) ^ Q ≤ m ^ P

/-- The window W_{P/Q}(m) contains an odd n with Ω(n) + Ω(n+2) ≤ r. -/
def GoodT (r P Q m : ℕ) : Prop := ∃ n : ℕ, InWindowT P Q m n ∧ Odd n ∧ Ω n + Ω (n + 2) ≤ r

/-- Theorem 1 of the note: r = 6 in the windows (m, m + m^{3/5}]. -/
def Rule6 : Prop := ∀ m : ℕ, 4 ≤ m → GoodT 6 3 5 m

/-- Theorem 2 of the note: r = 5 in the windows (m, m + m^{4/5}]. -/
def Rule5 : Prop := ∀ m : ℕ, 2 ≤ m → GoodT 5 4 5 m

/-- If n ∈ W_θ(a) and a ≤ m < n, then n ∈ W_θ(m). -/
theorem inWindowT_of_le {P Q a m n : ℕ} (h : InWindowT P Q a n) (ham : a ≤ m) (hmn : m < n) :
    InWindowT P Q m n := by
  refine ⟨hmn, ?_⟩
  have h1 : n - m ≤ n - a := by omega
  calc (n - m) ^ Q ≤ (n - a) ^ Q := Nat.pow_le_pow_left h1 Q
    _ ≤ a ^ P := h.2
    _ ≤ m ^ P := Nat.pow_le_pow_left ham P

/-- The chain argument: if c(j+1) ∈ W_θ(c(j)) and c(j+1) has property `good` for all j < J, then every m with
c(0) ≤ m < c(J) has an n ∈ W_θ(m) with property `good`. -/
theorem cover_of_chainT (P Q : ℕ) (c : ℕ → ℕ) (good : ℕ → Prop) :
    ∀ J : ℕ, (∀ j < J, InWindowT P Q (c j) (c (j + 1)) ∧ good (c (j + 1))) →
      ∀ m, c 0 ≤ m → m < c J → ∃ n, InWindowT P Q m n ∧ good n := by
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
      exact ⟨c (J + 1), inWindowT_of_le hw (by omega) h1, hg⟩

/-! ### Sharpness: windows with no odd number -/

/-- If (n − m)^Q ≤ m^P and t^Q > m^P, then n − m < t. -/
lemma sub_lt_of_pow {P Q m n t : ℕ} (h : (n - m) ^ Q ≤ m ^ P) (ht : m ^ P < t ^ Q) : n - m < t := by
  by_contra hc
  have := Nat.pow_le_pow_left (not_lt.mp hc) Q
  omega

/-- W_{3/5}(3) = (3, 3 + 3^{3/5}] = (3, 4.93…] contains no odd number, so Theorem 1 fails at m = 3. -/
theorem rule6_sharp : ¬ GoodT 6 3 5 3 := by
  rintro ⟨n, ⟨h1, h2⟩, hodd, _⟩
  have h3 : n - 3 < 2 := sub_lt_of_pow h2 (by norm_num)
  have hn : n = 4 := by omega
  subst hn
  rcases hodd with ⟨j, hj⟩
  omega

/-- W_{3/5}(1) = (1, 2] contains no odd number either. -/
theorem rule6_one : ¬ GoodT 6 3 5 1 := by
  rintro ⟨n, ⟨h1, h2⟩, hodd, _⟩
  have h3 : n - 1 < 2 := sub_lt_of_pow h2 (by norm_num)
  have hn : n = 2 := by omega
  subst hn
  rcases hodd with ⟨j, hj⟩
  omega

/-- W_{4/5}(1) = (1, 2] contains no odd number, so Theorem 2 fails at m = 1. -/
theorem rule5_sharp : ¬ GoodT 5 4 5 1 := by
  rintro ⟨n, ⟨h1, h2⟩, hodd, _⟩
  have h3 : n - 1 < 2 := sub_lt_of_pow h2 (by norm_num)
  have hn : n = 2 := by omega
  subst hn
  rcases hodd with ⟨j, hj⟩
  omega

/-! ### The range checked by the kernel -/

/-- n is odd, lies in W_{P/Q}(m), and Ω(n) + Ω(n+2) ≤ r (certified by `goodR`). -/
def stepOK (F r P Q : ℕ) (ks : List ℕ) (m n : ℕ) : Bool :=
  decide (m < n) && decide ((n - m) ^ Q ≤ m ^ P) && n % 2 == 1 && goodR F r ks n

theorem stepOK_sound {F r P Q : ℕ} {ks : List ℕ} {m n : ℕ} (h : stepOK F r P Q ks m n = true) :
    InWindowT P Q m n ∧ Odd n ∧ Ω n + Ω (n + 2) ≤ r := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨h1, h2⟩, Nat.odd_iff.mpr h3, goodR_sound (by omega) h4⟩

/-- Search n, n − 1, …, n − t + 1 for the first n' with `stepOK m n'`. -/
def searchDown (F r P Q : ℕ) (ks : List ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | t + 1, m, n => if stepOK F r P Q ks m n then some n else searchDown F r P Q ks t m (n - 1)

theorem searchDown_sound (F r P Q : ℕ) (ks : List ℕ) : ∀ (t m n x : ℕ),
    searchDown F r P Q ks t m n = some x → stepOK F r P Q ks m x = true := by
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

/-- The largest s in [lo, hi] with s^Q ≤ m^P, by bisection (used only to choose where the search starts; nothing
depends on it being right, since `stepOK` checks the window itself). -/
def rootFloor (P Q m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else if ((lo + hi + 1) / 2) ^ Q ≤ m ^ P then rootFloor P Q m fuel ((lo + hi + 1) / 2) hi
    else rootFloor P Q m fuel lo ((lo + hi + 1) / 2 - 1)

/-- The chain from m: take the largest n ≤ m + s with `stepOK m n` (s = the largest s with s^Q ≤ m^P), continue
from n, and stop with `true` once m > M. -/
def chainFrom (F r P Q : ℕ) (ks : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, M, m =>
    if M < m then true
    else
      match searchDown F r P Q ks (rootFloor P Q m 64 0 m + 1) m (m + rootFloor P Q m 64 0 m) with
      | some n => chainFrom F r P Q ks fuel M n
      | none => false

/-- Soundness of the chain: `chainFrom … fuel M m = true` gives a good window W_{P/Q}(x) for every m ≤ x ≤ M. -/
theorem chainFrom_sound (F r P Q : ℕ) (ks : List ℕ) : ∀ (fuel M m : ℕ),
    chainFrom F r P Q ks fuel M m = true → ∀ x, m ≤ x → x ≤ M → GoodT r P Q x := by
  intro fuel
  induction fuel with
  | zero =>
    intro M m h
    simp [chainFrom] at h
  | succ fuel ih =>
    intro M m h x hmx hxM
    simp only [chainFrom] at h
    by_cases hM : M < m
    · omega
    rw [if_neg hM] at h
    split at h
    · rename_i n hn
      obtain ⟨hw, hodd, hΩ⟩ := stepOK_sound (searchDown_sound _ _ _ _ _ _ _ _ _ hn)
      by_cases hxn : x < n
      · exact ⟨n, inWindowT_of_le hw hmx hxn, hodd, hΩ⟩
      · exact ih M n h x (by omega) hxM
    · exact absurd h (by simp)

-- One segment at a time: elaborating the segments in parallel threads would add up their memory.
set_option Elab.async false

/-- W_{3/5}(2) = (2, 3.51…] contains n = 3 with Ω(3) + Ω(5) = 2. -/
theorem good6_two : GoodT 6 3 5 2 :=
  chainFrom_sound 2000 6 3 5 [3, 2, 4, 1, 5] 2 2 2 (by decide +kernel) 2 le_rfl le_rfl

/-! Kernel chains for r = 6, θ = 3/5: 4 segments [4, 224396], [224397, 524400], …. Each segment starts afresh at its left end a and is a
separate theorem, so the kernel's memory is released between them. -/

theorem chain6_00 : chainFrom 2000 6 3 5 [3, 2, 4, 1, 5] 359 224396 4 = true := by
  decide +kernel

theorem chain6_01 : chainFrom 2000 6 3 5 [3, 2, 4, 1, 5] 150 524400 224397 = true := by
  decide +kernel

theorem chain6_02 : chainFrom 2000 6 3 5 [3, 2, 4, 1, 5] 96 788058 524401 = true := by
  decide +kernel

theorem chain6_03 : chainFrom 2000 6 3 5 [3, 2, 4, 1, 5] 68 1000000 788059 = true := by
  decide +kernel

/-- Theorem 1 (r = 6, θ = 3/5) for 4 ≤ m ≤ 1000000, checked by the Lean kernel. -/
theorem rule6_upto (m : ℕ) (h1 : 4 ≤ m) (h2 : m ≤ 1000000) : GoodT 6 3 5 m := by
  by_cases c00 : m ≤ 224396
  · exact chainFrom_sound _ _ _ _ _ _ _ _ chain6_00 m h1 c00
  by_cases c01 : m ≤ 524400
  · exact chainFrom_sound _ _ _ _ _ _ _ _ chain6_01 m (by omega) c01
  by_cases c02 : m ≤ 788058
  · exact chainFrom_sound _ _ _ _ _ _ _ _ chain6_02 m (by omega) c02
  exact chainFrom_sound _ _ _ _ _ _ _ _ chain6_03 m (by omega) h2

/-! Kernel chains for r = 5, θ = 4/5: 4 segments [2, 1573600], [1573601, 5221460], …. Each segment starts afresh at its left end a and is a
separate theorem, so the kernel's memory is released between them. -/

theorem chain5_00 : chainFrom 2000 5 4 5 [2, 3, 1, 4] 98 1573600 2 = true := by
  decide +kernel

theorem chain5_01 : chainFrom 2000 5 4 5 [2, 3, 1, 4] 34 5221460 1573601 = true := by
  decide +kernel

theorem chain5_02 : chainFrom 2000 5 4 5 [2, 3, 1, 4] 23 9034456 5221461 = true := by
  decide +kernel

theorem chain5_03 : chainFrom 2000 5 4 5 [2, 3, 1, 4] 13 10000000 9034457 = true := by
  decide +kernel

/-- Theorem 2 (r = 5, θ = 4/5) for 2 ≤ m ≤ 10000000, checked by the Lean kernel. -/
theorem rule5_upto (m : ℕ) (h1 : 2 ≤ m) (h2 : m ≤ 10000000) : GoodT 5 4 5 m := by
  by_cases c00 : m ≤ 1573600
  · exact chainFrom_sound _ _ _ _ _ _ _ _ chain5_00 m h1 c00
  by_cases c01 : m ≤ 5221460
  · exact chainFrom_sound _ _ _ _ _ _ _ _ chain5_01 m (by omega) c01
  by_cases c02 : m ≤ 9034456
  · exact chainFrom_sound _ _ _ _ _ _ _ _ chain5_02 m (by omega) c02
  exact chainFrom_sound _ _ _ _ _ _ _ _ chain5_03 m (by omega) h2

/-- What is left outside Lean for Theorem 1: the range m > 10⁶. -/
theorem rule6_of_large (h : ∀ m : ℕ, 1000000 < m → GoodT 6 3 5 m) : Rule6 := by
  intro m hm
  by_cases h2 : m ≤ 1000000
  · exact rule6_upto m hm h2
  · exact h m (by omega)

/-- What is left outside Lean for Theorem 2: the range m > 10⁷. -/
theorem rule5_of_large (h : ∀ m : ℕ, 10000000 < m → GoodT 5 4 5 m) : Rule5 := by
  intro m hm
  by_cases h2 : m ≤ 10000000
  · exact rule5_upto m hm h2
  · exact h m (by omega)

end TwinTheta
