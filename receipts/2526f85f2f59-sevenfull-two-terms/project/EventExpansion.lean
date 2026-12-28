import Expansion
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Transfer from the simple-permutation count and the event estimate to
the two-term expansion with a fourth-order error. -/
noncomputable section
open Filter Real
namespace Blockwise
set_option maxHeartbeats 3000000

theorem normalize_error {x y c s K : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ 2*y) (hs : |s-c*(1-4/y)| ≤ K/y^2) :
    ∃ u : ℝ, |u| ≤ 4*|K|/c ∧ s = c*(1-4/y+u/x^2) := by
  refine ⟨(s-c*(1-4/y))*x^2/c, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by positivity : 0 < x^2)]
    apply div_le_div_of_nonneg_right _ hc.le
    have hk : |s-c*(1-4/y)| *y^2 ≤ |K| :=
      ((le_div_iff₀ (by positivity)).mp hs).trans (le_abs_self _)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 2)
      (abs_nonneg (s-c*(1-4/y)))
    linarith
  · field_simp
    ring

theorem factorial_ratios {n : ℕ} (hn : 10 ≤ n) :
    ((n.factorial:ℝ) = (n:ℝ)*(n-1)*(n-2)*(n-3).factorial) ∧
    ((n.factorial:ℝ) = (n:ℝ)*(n-1)*(n-2)*(n-3)*(n-4).factorial) := by
  have hs (k : ℕ) (hk : 1 ≤ k) : (k.factorial:ℝ) = k * ((k-1).factorial:ℝ) := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.factorial_succ, Nat.cast_mul, Nat.succ_sub_one]
  rw [hs n (by omega), hs (n-1) (by omega), show n-1-1=n-2 by omega,
      hs (n-2) (by omega), show n-2-1=n-3 by omega]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  constructor
  · ring
  · rw [hs (n-3) (by omega), show n-3-1=n-4 by omega, Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast
    ring

theorem identify_combine (s : ℕ → ℝ) {n : ℕ} (hn : 10 ≤ n) {c u v p : ℝ}
    (h₃ : s (n-3)/((n-3).factorial:ℝ) = c*(1-4/((n:ℝ)-3)+u/(n:ℝ)^2))
    (h₄ : s (n-4)/((n-4).factorial:ℝ) = c*(1-4/((n:ℝ)-4)+v/(n:ℝ)^2)) :
    p = combine n c u v ((p-(2*((n:ℝ)+1)*s (n-3)+6*((n:ℝ)-4)*s (n-4))/n.factorial)*(n:ℝ)^4) := by
  have h : (10:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  have h₅ : 0 < (n:ℝ)-3 := by linarith
  have hs₃ : 0 < ((n-3).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs₄ : 0 < ((n-4).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₆ : 2*((n:ℝ)+1)*s (n-3)/(n.factorial:ℝ) =
      2*((n:ℝ)+1)/((n:ℝ)*(n-1)*(n-2)) * (s (n-3)/(n-3).factorial) := by
    rw [(factorial_ratios hn).1]
    field_simp
  have h₇ : 6*((n:ℝ)-4)*s (n-4)/(n.factorial:ℝ) =
      6*((n:ℝ)-4)/((n:ℝ)*(n-1)*(n-2)*(n-3)) * (s (n-4)/(n-4).factorial) := by
    rw [(factorial_ratios hn).2]
    field_simp
  unfold combine
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 4 h₀.ne'), add_div
    (2*((n:ℝ)+1)*s (n-3)) (6*((n:ℝ)-4)*s (n-4)), h₆, h₇, h₃, h₄]
  ring

theorem event_expansion (s P : ℕ → ℝ)
    (hs : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      |s n / (n.factorial:ℝ) - Real.exp (-2)*(1 - 4/(n:ℝ))| ≤ K/(n:ℝ)^2)
    (hp : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |P n - (2*((n:ℝ)+1)*s (n-3) + 6*((n:ℝ)-4)*s (n-4))/(n.factorial:ℝ)| ≤ C/(n:ℝ)^4) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      |P n - Real.exp (-2) * (2/(n:ℝ)^2+6/(n:ℝ)^3)| ≤ M/(n:ℝ)^4 := by
  obtain ⟨K,hK⟩ := hs
  obtain ⟨C,hC⟩ := hp
  apply expansion P (Real.exp (-2)) (max (4*|K|/Real.exp (-2)) C)
  filter_upwards [hC,(tendsto_sub_atTop_nat 3).eventually hK,
    (tendsto_sub_atTop_nat 4).eventually hK,eventually_ge_atTop 10] with n hp h₃ h₄ hn
  change |s (n-3)/((n-3).factorial:ℝ)-Real.exp (-2)*(1-4/((n-3:ℕ):ℝ))| ≤
    K/((n-3:ℕ):ℝ)^2 at h₃
  change |s (n-4)/((n-4).factorial:ℝ)-Real.exp (-2)*(1-4/((n-4:ℕ):ℝ))| ≤
    K/((n-4:ℕ):ℝ)^2 at h₄
  rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at h₃
  rw [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat] at h₄
  have h : (10:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  obtain ⟨u,hu,he⟩ := normalize_error (Real.exp_pos _) h₀ (by linarith) (by linarith) h₃
  obtain ⟨v,hv,hf⟩ := normalize_error (Real.exp_pos _) h₀ (by linarith) (by linarith) h₄
  refine ⟨u,v,_,le_max_of_le_left hu,le_max_of_le_left hv,?_,identify_combine s hn he hf⟩
  rw [abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)^4)]
  exact le_max_of_le_right ((le_div_iff₀ (by positivity)).mp hp)

end Blockwise
#print axioms Blockwise.event_expansion

