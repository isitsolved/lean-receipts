import LocalBlock8Multiplicity
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! §7. In the symmetric case the root divisor determines the polynomial
up to one nonzero scalar. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {K : Type*} [Field K] [DecidableEq K] {p L E : ℕ} {s : ℤ} {P : K[X]}

lemma binomial_root_multiplicity [CharP K p] (hs : s=1 ∨ s= -1) (hl : 0<L)
    (hpl : ¬p∣L) (t : K) :
    rootMultiplicity t (X^L + C (s:K)) = if t^L= -(s:K) then 1 else 0 := by
  have hn : X^L + C (s:K) ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact X_pow_sub_C_ne_zero hl _
  have heq : X^L+C (s:K) = C (s:K) * (1 + C (s:K) * X^L) := by
    rcases hs with rfl | rfl <;> simp
    ring
  have hn' : C (s:K) * (1 + C (s:K) * X^L) ≠ 0 := heq ▸ hn
  rw [heq, rootMultiplicity_mul hn', rootMultiplicity_C, zero_add]
  by_cases ht : t^L= -(s:K)
  · rw [if_pos ht,root_simple hs hl hpl ht]
  rw [if_neg ht, rootMultiplicity_eq_zero (mt (root_condition hs t L).mp ht)]

theorem symmetric_root_product [IsAlgClosed K] [CharP K p]
    (hs : s=1 ∨ s= -1) (hl : 0<L) (_he : 0<E) (hpl : ¬p∣L)
    (hP : ∀ t : K, rootMultiplicity t P =
      if t=0 then 1 else if t^L = -(s:K) then E else 0) :
    ∃ a : K, a ≠ 0 ∧ P=C a * (X*(X^L+C (s:K))^E) := by
  let T : K[X] := X*(X^L+C (s:K))^E
  have hp : P ≠ 0 := by
    intro hz
    have := hP 0
    simp [hz] at this
  have hs' : (s:K) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hn : X^L + C (s:K) ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact X_pow_sub_C_ne_zero hl _
  have ht : T ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero E hn)
  have hroots : P.roots = T.roots := by
    apply Multiset.ext.mpr
    intro t
    have hx : rootMultiplicity t (X:K[X]) = if t=0 then 1 else 0 := by
      simpa using (rootMultiplicity_X_sub_C (x:=t) (y:=(0:K)))
    rw [count_roots,count_roots,hP,rootMultiplicity_mul ht,hx,
      multiplicity_pow _ hn,binomial_root_multiplicity hs hl hpl]
    by_cases hz : t = 0
    · simp [hz,zero_pow hl.ne',hs']
    simp [hz]
  have heq : C T.leadingCoeff * P = C P.leadingCoeff * T := by
    calc
      _ = C T.leadingCoeff * (C P.leadingCoeff *
          (P.roots.map (fun z => X-C z)).prod) :=
        congrArg (C T.leadingCoeff * ·) (IsAlgClosed.splits P).eq_prod_roots
      _ = _ := by
        rw [hroots,mul_left_comm]
        exact congrArg (C P.leadingCoeff * ·) (IsAlgClosed.splits T).eq_prod_roots.symm
  have htl := leadingCoeff_ne_zero.mpr ht
  refine ⟨P.leadingCoeff / T.leadingCoeff,div_ne_zero (leadingCoeff_ne_zero.mpr hp) htl,?_⟩
  change P = C (P.leadingCoeff / T.leadingCoeff)*T
  apply mul_left_cancel₀ (C_ne_zero.mpr htl)
  rw [heq,← mul_assoc (C T.leadingCoeff),← map_mul,mul_div_cancel₀ _ htl]

#print axioms symmetric_root_product
end Trinomial.LocalBlock8
