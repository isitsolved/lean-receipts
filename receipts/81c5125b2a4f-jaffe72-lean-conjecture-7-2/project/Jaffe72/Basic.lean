import Mathlib

/-!
# Jaffe's Conjecture 7.2: definitions and the general lemmas

G. N. Jaffe, *Denominators in the Farey Sequence, the Stern Sequence, and the Frobenius Problem
with Relatively Prime Multipliers*, arXiv:2610.17267, Section 3: for coprime `a, b`, `g(a,b)` is the
largest integer that cannot be written as `a x + b y` with `x, y ≥ 0` and `gcd(x, y) = 1`
(and `g(a,b) = ∞` if there is no largest one).  Conjecture 7.2: `g(a,b) ≥ 4 f(a,b)` for all
coprime `a, b ≥ 2`, where `f(a,b) = ab - a - b`.
-/

namespace Jaffe

/-- `N = a x + b y` with `x, y ≥ 0` and `gcd(x, y) = 1` (Jaffe, Section 3; `gcd(x, 0) = x`). -/
def Expressible (a b N : ℕ) : Prop := ∃ x y : ℕ, a * x + b * y = N ∧ Nat.gcd x y = 1

/-- Jaffe's `g(a,b)`: the supremum of the non-expressible integers, `⊤` if they are unbounded.
(Negative integers are never expressible and `0` never is either, so taking `N : ℕ` changes
nothing.) -/
noncomputable def g (a b : ℕ) : ℕ∞ := ⨆ (N : ℕ) (_ : ¬ Expressible a b N), (N : ℕ∞)

/-- Sylvester's Frobenius number `f(a,b) = ab - a - b`, as an integer. -/
def f (a b : ℕ) : ℤ := (a : ℤ) * b - a - b

theorem f_comm (a b : ℕ) : f a b = f b a := by unfold f; ring

theorem expressible_comm {a b N : ℕ} : Expressible a b N ↔ Expressible b a N := by
  constructor <;> rintro ⟨x, y, h, hg⟩ <;> exact ⟨y, x, by linarith, by rwa [Nat.gcd_comm]⟩

theorem le_g {a b N : ℕ} (h : ¬ Expressible a b N) : (N : ℕ∞) ≤ g a b :=
  le_iSup₂ (f := fun (N : ℕ) (_ : ¬ Expressible a b N) => (N : ℕ∞)) N h

/-- All non-negative solutions of `a x + b y = a x₀ + b y₀` with `x₀ < b` are
`(x₀ + b t, y₀ - a t)`. -/
theorem sol_param {a b x0 y0 x y : ℕ} (hcop : Nat.Coprime a b) (hx0 : x0 < b)
    (h : a * x + b * y = a * x0 + b * y0) : ∃ t, x = x0 + b * t ∧ a * t + y = y0 := by
  have hb : 0 < b := by omega
  rcases le_or_gt x0 x with hle | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : a * k + b * y = b * y0 := by rw [mul_add] at h; omega
    have hdvd : b ∣ k * a := ⟨y0 - y, by
      have : b * y ≤ b * y0 := by omega
      have hyy : y ≤ y0 := Nat.le_of_mul_le_mul_left this hb
      rw [Nat.mul_sub, mul_comm k a]; omega⟩
    obtain ⟨t, rfl⟩ := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
    refine ⟨t, rfl, ?_⟩
    have : b * (a * t + y) = b * y0 := by rw [← h1]; ring
    exact Nat.eq_of_mul_eq_mul_left hb this
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    -- x0 = x + k + 1
    have h1 : a * (k + 1) + b * y0 = b * y := by subst hk; linarith
    have hdvd : b ∣ (k + 1) * a := ⟨y - y0, by
      have : b * y0 ≤ b * y := by omega
      have hyy : y0 ≤ y := Nat.le_of_mul_le_mul_left this hb
      rw [Nat.mul_sub, mul_comm (k + 1) a]; omega⟩
    have := Nat.le_of_dvd (by omega) ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd)
    omega

/-- A certificate of non-expressibility: every solution has a common factor. -/
theorem not_expressible_of_cert {a b x0 y0 : ℕ} (hcop : Nat.Coprime a b) (hx0 : x0 < b)
    (hgood : ∀ t, a * t ≤ y0 → Nat.gcd (x0 + b * t) (y0 - a * t) ≠ 1) :
    ¬ Expressible a b (a * x0 + b * y0) := by
  rintro ⟨x, y, hxy, hg⟩
  obtain ⟨t, rfl, ht⟩ := sol_param hcop hx0 hxy
  apply hgood t (by omega)
  rwa [show y0 - a * t = y by omega]

/-- The congruence certificate behind Lemma 1 of the report: with `x₀ = b m mod M`, every
solution `(x₀ + b t, y₀ - a t)` is `≡ (b(m+t), -a(m+t)) (mod M)`. -/
theorem good_of_mod {a b M m y0 : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (hy0 : 0 < y0)
    (hy : (y0 + a * m) % M = 0)
    (hrun : ∀ t ≤ y0 / a, 1 < Nat.gcd (m + t) M ∨ a * t = y0) :
    ∀ t, a * t ≤ y0 → Nat.gcd (b * m % M + b * t) (y0 - a * t) ≠ 1 := by
  intro t ht
  have htle : t ≤ y0 / a := (Nat.le_div_iff_mul_le ha).2 (by linarith)
  rcases hrun t htle with hd | heq
  · set d := Nat.gcd (m + t) M with hd_def
    have hdM : d ∣ M := Nat.gcd_dvd_right _ _
    have hdm : d ∣ m + t := Nat.gcd_dvd_left _ _
    have h1 : d ∣ b * m % M + b * t := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod_of_dvd _ hdM, ← Nat.add_mod,
        ← mul_add]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdm b)
    have h2 : d ∣ y0 - a * t := by
      have e1 : d ∣ y0 + a * m := hdM.trans (Nat.dvd_of_mod_eq_zero hy)
      have e2 : d ∣ a * m + a * t := by rw [← mul_add]; exact Dvd.dvd.mul_left hdm a
      have : y0 - a * t = (y0 + a * m) - (a * m + a * t) := by omega
      rw [this]; exact Nat.dvd_sub e1 e2
    intro h1'
    have h3 : d ∣ 1 := h1' ▸ Nat.dvd_gcd h1 h2
    have := Nat.le_of_dvd one_pos h3
    omega
  · rw [show y0 - a * t = 0 by omega, Nat.gcd_zero_right]
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; omega
      · exact h0
    have : b ≤ b * t := Nat.le_mul_of_pos_right b ht1
    omega

/-- Lemma 1 of the report. -/
theorem lemmaA {a b M m y0 : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hM : 0 < M) (hMb : M ≤ b) (hy0 : 4 * a - 4 ≤ y0) (hy : (y0 + a * m) % M = 0)
    (hrun : ∀ t ≤ y0 / a, 1 < Nat.gcd (m + t) M ∨ a * t = y0) :
    ¬ Expressible a b (a * (b * m % M) + b * y0) ∧
      4 * f a b ≤ ((a * (b * m % M) + b * y0 : ℕ) : ℤ) := by
  refine ⟨not_expressible_of_cert hcop (lt_of_lt_of_le (Nat.mod_lt _ hM) hMb)
    (good_of_mod (by omega) hb (by omega) hy hrun), ?_⟩
  have hy' : (4 : ℤ) * a - 4 ≤ y0 := by omega
  have hb0 : (0 : ℤ) ≤ b := by positivity
  unfold f; push_cast
  nlinarith [mul_le_mul_of_nonneg_left hy' hb0, Nat.zero_le (a * (b * m % M))]

/-- Lemma 2 of the report: `a ≥ 25`, `M = 30`, `m = 2`. -/
theorem lemma_ge25 {a b : ℕ} (ha : 25 ≤ a) (hb : 30 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ N : ℕ, ¬ Expressible a b N ∧ 4 * f a b ≤ N := by
  set y0 := 4 * a - 4 + (30 - (6 * a - 4) % 30) % 30 with hy0_def
  have hy : (y0 + a * 2) % 30 = 0 := by omega
  have hy5 : y0 ≤ 5 * a := by omega
  refine ⟨_, lemmaA (m := 2) (y0 := y0) (by omega) (by omega) hcop (by norm_num) hb
    (by omega) hy ?_⟩
  intro t ht
  have ht' : t * a ≤ y0 := (Nat.le_div_iff_mul_le (by omega)).1 ht
  have ht5 : t ≤ 5 := by
    by_contra hc
    have : 6 * a ≤ t * a := Nat.mul_le_mul_right a (by omega)
    omega
  interval_cases t
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · right; omega

/-- `a = 2`: `4b - 2` is not expressible (Jaffe, Proposition 5.2, first half). -/
theorem case_two {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime 2 b) :
    ∃ N : ℕ, ¬ Expressible 2 b N ∧ 4 * f 2 b ≤ N := by
  have hodd : b % 2 = 1 := by
    rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have : (2 : ℕ) ∣ Nat.gcd 2 b := Nat.dvd_gcd dvd_rfl ⟨k, by omega⟩
      rw [hcop] at this; omega
    · omega
  refine ⟨4 * b - 2, ?_, ?_⟩
  · rintro ⟨x, y, h, hg⟩
    have hy : y < 4 := by
      by_contra hc
      have : 4 * b ≤ b * y := by nlinarith
      omega
    interval_cases y
    · rw [Nat.gcd_zero_right] at hg; omega
    · omega
    · have h2 : (2 : ℕ) ∣ Nat.gcd x 2 := Nat.dvd_gcd ⟨x / 2, by omega⟩ dvd_rfl
      rw [hg] at h2; omega
    · omega
  · unfold f; push_cast; omega

/-- A Boolean non-expressibility check: run through every `y ≤ N / b`. -/
def checkN (a b N : ℕ) : Bool :=
  (List.range (N / b + 1)).all fun y => (N - b * y) % a != 0 || Nat.gcd ((N - b * y) / a) y != 1

theorem not_expressible_of_checkN {a b N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : checkN a b N = true) : ¬ Expressible a b N := by
  rintro ⟨x, y, hxy, hg⟩
  simp only [checkN, List.all_eq_true, List.mem_range] at h
  have hy : y < N / b + 1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).2 (by nlinarith))
  have := h y hy
  have e : N - b * y = a * x := by omega
  rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left x ha, hg] at this
  simp at this

end Jaffe
