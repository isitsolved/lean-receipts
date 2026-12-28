import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative form of the cancellation in Section 3. The reduction to
three block lengths and the asymptotic input on simple permutations are
hypotheses of this module, not consequences of the interval bound alone. -/
noncomputable section
namespace Blockwise
open Filter
set_option maxHeartbeats 1500000

def combine (x c u v w : ℝ) :=
  (2*(x+1)/(x*(x-1)*(x-2))) * c * (1-4/(x-3)+u/x^2)
  + (6*(x-4)/(x*(x-1)*(x-2)*(x-3))) * c * (1-4/(x-4)+v/x^2) + w/x^4

def err (x u v : ℝ) :=
  2*(x+1)*x*(x-3)*u + 6*(x-4)*x*v - 48*x^3 - 54*x^2 + 36*x

lemma cancel_identity {x : ℝ} (hx : 10 ≤ x) (c u v w : ℝ) :
    (combine x c u v w - c * (2/x^2+6/x^3))*x^4 =
    c*(err x u v / ((x-1)*(x-2)*(x-3))) + w := by
  have a : 0 < x := by linarith
  have b : 0 < x-1 := by linarith
  have d : 0 < x-2 := by linarith
  have e : 0 < x-3 := by linarith
  have f : 0 < x-4 := by linarith
  unfold combine err
  field_simp
  ring

theorem bounded_error {x u v w M : ℝ} (c : ℝ) (hx : 10 ≤ x)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M) :
    |combine x c u v w - c * (2/x^2+6/x^3)| ≤ (|c| *(80*M+1104)+M) / x^4 := by
  have hp : 0 < x := by linarith
  have hp1 : 0 < x-1 := by linarith
  have hp2 : 0 < x-2 := by linarith
  have hp3 : 0 < x-3 := by linarith
  have hp4 : 0 < x-4 := by linarith
  have hm := le_trans (abs_nonneg u) hu
  have x1 : x ≤ x^2 := by nlinarith
  have x2 : x^2 ≤ x^3 := by nlinarith [mul_nonneg (sq_nonneg x) hp1.le]
  have t1 : |2*(x+1)*x*(x-3)*u| ≤ 4*x^3*M := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(x+1)*x*(x-3))]
    apply mul_le_mul _ hu (abs_nonneg _) (by positivity)
    nlinarith [show 0 < x^3 by positivity]
  have t2 : |6*(x-4)*x*v| ≤ 6*x^3*M := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 6*(x-4)*x)]
    apply mul_le_mul _ hv (abs_nonneg _) (by positivity)
    nlinarith
  have t3 : |err x u v| ≤ (10*M+138)*x^3 := by
    unfold err
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp t1).1,(abs_le.mp t1).2,(abs_le.mp t2).1,(abs_le.mp t2).2]
  have hd : x^3 ≤ 8*((x-1)*(x-2)*(x-3)) := by
    have t : (x/2)*(x/2)*(x/2) ≤ (x-1)*(x-2)*(x-3) :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) hp1.le)
        (by linarith) (by positivity) (by positivity)
    linarith
  have hb : |err x u v / ((x-1)*(x-2)*(x-3))| ≤ 80*M+1104 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (x-1)*(x-2)*(x-3)), div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 10*M+138)]
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < x^4 by positivity)]
  rw [← abs_mul, cancel_identity hx]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg c)) hw)

/-- Pointwise form of the two-term expansion, under bounded remainders. -/
theorem expansion (P : ℕ → ℝ) (c M : ℝ)
    (input : ∀ᶠ n : ℕ in atTop, ∃ u v w : ℝ, |u| ≤ M ∧ |v| ≤ M ∧ |w| ≤ M ∧
      P n = combine n c u v w) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      |P n - c * (2/(n:ℝ)^2+6/(n:ℝ)^3)| ≤ K/(n:ℝ)^4 := by
  refine ⟨|c| *(80*M+1104)+M, ?_⟩
  filter_upwards [input,eventually_ge_atTop 10] with n h hn
  obtain ⟨u,v,w,hu,hv,hw,hp⟩ := h
  rw [hp]
  exact bounded_error c (by exact_mod_cast hn) hu hv hw
#print axioms expansion
end Blockwise
end
