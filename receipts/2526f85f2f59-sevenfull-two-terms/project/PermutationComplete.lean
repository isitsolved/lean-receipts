import PermCount
import SimpleProb
import EventExpansion

/-!
The two-term expansion for the probability of a blockwise simple permutation
that is not simple. The proof also derives the required asymptotic for the
number of simple permutations without an external asymptotic hypothesis.
-/
namespace Blockwise
open Filter
theorem two_terms : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
    |probability n - Real.exp (-2) * (2/(n:ℝ)^2 + 6/(n:ℝ)^3)| ≤ M/(n:ℝ)^4 :=
  event_expansion (fun n => ((simples n).card:ℝ)) probability simple_prob
    (main_reduction count_reduction)

theorem two_terms_bigO :
    (fun n : ℕ => probability n - Real.exp (-2) * (2/(n:ℝ)^2 + 6/(n:ℝ)^3)) =O[atTop]
       (fun n : ℕ => (1:ℝ)/(n:ℝ)^4) := by
  obtain ⟨M,h⟩ := two_terms
  rw [Asymptotics.isBigO_iff]
  refine ⟨M,?_⟩
  filter_upwards [h] with n hn
  simpa only [Real.norm_eq_abs,abs_div,abs_one,abs_pow,Nat.abs_cast,←mul_div_assoc,mul_one] using hn
end Blockwise
#print axioms Blockwise.simple_prob
#print axioms Blockwise.conjecture_7_1
#print axioms Blockwise.two_terms
#print axioms Blockwise.two_terms_bigO
