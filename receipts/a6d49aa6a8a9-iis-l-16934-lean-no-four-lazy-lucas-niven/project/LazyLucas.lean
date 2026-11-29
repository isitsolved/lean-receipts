import LazyLucasRuns
import LazyLucasEncoding

namespace LazyLucas

/-- An integer is lazy-Lucas-Niven if its maximal Lucas digit count divides it. -/
def IsNiven (n : ℕ) : Prop := digits n ∣ n

theorem no_four_lazy_lucas_niven (n : ℕ) (hn : 1 ≤ n) :
    ¬(IsNiven n ∧ IsNiven (n+1) ∧ IsNiven (n+2) ∧ IsNiven (n+3)) :=
  no_four_for_digit_count digits digits_eq_bounded n hn

#print axioms no_four_lazy_lucas_niven
end LazyLucas
