import Std

/-!
Arithmetic consequences of the stated color-incidence hypotheses.  This file
proves no graph-theoretic, geometric, matching, or forcing assertion.
-/
namespace HeZhang

/-- Sorted degree-four quotas with common residue and total six. -/
theorem quota_classification (a b c : Nat)
    (hab : b ≤ a) (hbc : c ≤ b) (hsum : a + b + c = 6)
    (habmod : a % 3 = b % 3) (hbcmod : b % 3 = c % 3) :
    (a = 2 ∧ b = 2 ∧ c = 2) ∨
    (a = 3 ∧ b = 3 ∧ c = 0) ∨
    (a = 4 ∧ b = 1 ∧ c = 1) ∨
    (a = 6 ∧ b = 0 ∧ c = 0) := by
  omega

/-- Common incidence count forces the three quotas to have equal residues. -/
theorem incidence_residues (n x y qx qy : Nat)
    (hx : 6 * x = n + 2 * qx) (hy : 6 * y = n + 2 * qy) :
    qx % 3 = qy % 3 := by
  omega

/-- The color-class spread is one third of the sorted quota spread. -/
theorem incidence_spread (n a c qa qc : Nat)
    (ha : 6 * a = n + 2 * qa) (hc : 6 * c = n + 2 * qc)
    (h : c ≤ a) : 3 * (a - c) = qa - qc := by
  omega

/-- Sum of the three pairwise edge-cover sizes, assuming each pair's
minimum is the size of its larger color class. -/
theorem budget_sum (a b c : Nat) (h : c ≤ a) :
    a + a + b = (a + b + c) + (a - c) := by
  omega

/-- The alternating-face incidence inequality gives the Fries upper
bound, provided the graph-theoretic incidence hypotheses have been proved. -/
theorem alternating_face_bound (n a b qa qb qc t q : Nat)
    (hab : qb ≤ qa) (hbc : qc ≤ qb) (hsum : qa + qb + qc = 6)
    (habmod : qa % 3 = qb % 3) (hbcmod : qb % 3 = qc % 3)
    (ha : 6 * a = n + 2 * qa) (hb : 6 * b = n + 2 * qb)
    (hq : q ≤ 6) (hfaces : 3 * t ≤ n + q) : t ≤ a + b := by
  rcases quota_classification qa qb qc hab hbc hsum habmod hbcmod with h | h | h | h <;>
    rcases h with ⟨h₁, h₂, h₃⟩ <;> omega

end HeZhang

#print axioms HeZhang.quota_classification
#print axioms HeZhang.incidence_residues
#print axioms HeZhang.incidence_spread
#print axioms HeZhang.budget_sum
#print axioms HeZhang.alternating_face_bound
