import Frankl78.SixtyTwoV50
namespace Frankl78
variable {α : Type*} [DecidableEq α]
noncomputable def actualChargeV50 (F : Family α) (T A : Finset α) : ℕ :=
  if A ∪ T ∈ actualCrownV23 F then (if Disjoint A T then 4 else 1) else 0
end Frankl78
