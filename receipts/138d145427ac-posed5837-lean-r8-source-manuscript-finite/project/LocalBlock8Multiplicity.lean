import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring

/-! §7. Multiplicities of the product obtained by reversing one side.
The field need not be algebraically closed. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {K : Type*} [Field K] {A B : K[X]} {t : K}
  {p L E : ℕ} {s : ℤ}

lemma multiplicity_pow (A : K[X]) (ha : A ≠ 0) (t : K) (n : ℕ) :
    rootMultiplicity t (A^n) = n * rootMultiplicity t A := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n ha) ha), ih,
      Nat.succ_mul]

lemma reverse_factor (ht : t ≠ 0) :
    (X - C t⁻¹).reverse = C (-t⁻¹) * (X - C t) := by
  have hx : reflect 1 (X : K[X]) = 1 := by
    rw [← pow_one (X : K[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  rw [reverse, natDegree_X_sub_C, reflect_sub, hx, reflect_C, pow_one, map_neg,
    mul_sub, neg_mul, neg_mul, ← map_mul, inv_mul_cancel₀ ht, map_one]
  ring

lemma reverse_at_nonzero (ht : t ≠ 0) (A : K[X]) :
    A.reverse.IsRoot t ↔ A.IsRoot t⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reverse_eq_zero_iff (RingHom.id K) t⁻¹ A
  rwa [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id] at h

lemma multiplicity_reverse (ht : t ≠ 0) (ha : A ≠ 0) :
    rootMultiplicity t A.reverse = rootMultiplicity t⁻¹ A := by
  generalize hn : rootMultiplicity t⁻¹ A = n
  induction n generalizing A with
  | zero =>
    apply rootMultiplicity_eq_zero
    intro hx
    have := (rootMultiplicity_pos ha).mpr ((reverse_at_nonzero ht A).mp hx)
    omega
  | succ n ih =>
    have hx := (rootMultiplicity_pos ha (x := t⁻¹)).mp (by omega)
    obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr hx
    rw [hB] at ha hn ⊢
    have hb := (mul_ne_zero_iff.mp ha).2
    rw [rootMultiplicity_mul ha, rootMultiplicity_X_sub_C_self] at hn
    have hb' := ih hb (by omega)
    have hu : C (-t⁻¹) * (X-C t) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero ht))) (X_sub_C_ne_zero t)
    rw [reverse_mul_of_domain, reverse_factor ht,
      rootMultiplicity_mul (mul_ne_zero hu (mt reverse_eq_zero.mp hb)),
      rootMultiplicity_mul hu, rootMultiplicity_C, rootMultiplicity_X_sub_C_self, hb']
    omega

lemma root_condition (hs : s=1 ∨ s= -1) (t : K) (L : ℕ) :
    (1+C (s:K)*X^L).IsRoot t ↔ t^L = -(s:K) := by
  rw [IsRoot.def,eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X]
  rcases hs with rfl | rfl
  · simp only [Int.cast_one,one_mul]
    exact add_eq_zero_iff_eq_neg'
  · rw [Int.cast_neg,Int.cast_one,neg_mul,one_mul,← sub_eq_add_neg,sub_eq_zero,neg_neg,eq_comm]

lemma root_condition_inv (hs : s=1 ∨ s= -1) (t : K) (L : ℕ) :
    (t⁻¹)^L = -(s:K) ↔ t^L = -(s:K) := by
  rw [inv_pow, inv_eq_iff_eq_inv]
  rcases hs with rfl | rfl <;> simp

lemma root_simple [CharP K p] (hs : s=1 ∨ s= -1) (hl : 0 < L) (hpl : ¬p ∣ L)
    (ht : t^L = -(s:K)) :
    rootMultiplicity t (1+C (s:K)*X^L) = 1 := by
  have hn : 1+C (s:K)*X^L ≠ 0 := by
    intro hz
    have h := congrArg (eval (0:K)) hz
    simp [zero_pow hl.ne'] at h
  have hsz : (s:K) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz, zero_pow hl.ne'] at ht
    exact neg_ne_zero.mpr hsz ht.symm
  have hL : (L:K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p L).mp hpl
  have hpos := (rootMultiplicity_pos hn).mpr ((root_condition hs t L).mpr ht)
  have hle : ¬ 1 < rootMultiplicity t (1+C (s:K)*X^L) := by
    intro hgt
    have hdr := ((one_lt_rootMultiplicity_iff_isRoot hn).mp hgt).2
    rw [IsRoot.def,derivative_add,derivative_one,zero_add,derivative_mul,derivative_C,
      zero_mul,zero_add,derivative_X_pow,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X] at hdr
    exact (mul_ne_zero hsz (mul_ne_zero hL (pow_ne_zero _ ht0))) hdr
  omega

lemma root_allocation [CharP K p] (hs : s=1 ∨ s= -1) (hl : 0<L) (hpl : ¬p∣L)
    (hprod : A*B=X*(1+C (s:K)*X^L)^E)
    (hdis : ∀ t : K, t^L= -(s:K) → A.eval t ≠ 0 ∨ B.eval t ≠ 0)
    (ht : t^L= -(s:K)) :
    (A.eval t = 0 → rootMultiplicity t A = E ∧ rootMultiplicity t B = 0) ∧
    (A.eval t ≠ 0 → rootMultiplicity t A = 0 ∧ rootMultiplicity t B = E) := by
  have hn : 1+C (s:K)*X^L ≠ 0 := by
    intro hz
    have h := congrArg (eval (0:K)) hz
    simp [zero_pow hl.ne'] at h
  have hsz : (s:K) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz, zero_pow hl.ne'] at ht
    exact neg_ne_zero.mpr hsz ht.symm
  have hab : A*B ≠ 0 := by rw [hprod];exact mul_ne_zero X_ne_zero (pow_ne_zero _ hn)
  have ht' : ¬ IsRoot (X:K[X]) t := by simpa [IsRoot] using ht0
  have htotal : rootMultiplicity t A + rootMultiplicity t B = E := by
    rw [← rootMultiplicity_mul hab,hprod,
      rootMultiplicity_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ hn)),
      rootMultiplicity_eq_zero ht', multiplicity_pow _ hn, root_simple hs hl hpl ht, zero_add,mul_one]
  constructor
  · intro ha
    have hb : ¬ IsRoot B t := (hdis t ht).resolve_left (not_ne_iff.mpr ha)
    have := rootMultiplicity_eq_zero hb
    omega
  · intro ha
    have := rootMultiplicity_eq_zero (show ¬ IsRoot A t from ha)
    omega

theorem reciprocal_root_multiplicity [DecidableEq K] [CharP K p]
    (hs : s=1 ∨ s= -1) (hl : 0<L) (_he : 0<E) (hpl : ¬p∣L)
    (hprod : A*B=X*(1+C (s:K)*X^L)^E) (ha : A.eval 0 ≠ 0)
    (hdis : ∀ t : K, t^L= -(s:K) → A.eval t ≠ 0 ∨ B.eval t ≠ 0) (t : K) :
    rootMultiplicity t (A.reverse*B) =
      if t=0 then 1 else if t^L= -(s:K) then
        E*(1 + (if A.eval t⁻¹ = 0 then 1 else 0) - (if A.eval t = 0 then 1 else 0)) else 0 := by
  have hn : 1+C (s:K)*X^L ≠ 0 := by
    intro hz
    have h := congrArg (eval (0:K)) hz
    simp [zero_pow hl.ne'] at h
  have hab : A*B ≠ 0 := by rw [hprod];exact mul_ne_zero X_ne_zero (pow_ne_zero _ hn)
  obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp hab
  rw [rootMultiplicity_mul (mul_ne_zero (mt reverse_eq_zero.mp ha') hb')]
  by_cases ht : t=0
  · subst t
    have hnA := rootMultiplicity_eq_zero (show ¬ IsRoot A 0 from ha)
    have hnR := rootMultiplicity_eq_zero (show ¬ IsRoot A.reverse 0 by
      rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
      exact mt leadingCoeff_eq_zero.mp ha')
    have hm : rootMultiplicity 0 (X:K[X]) = 1 := by
      simpa using (rootMultiplicity_X_sub_C_self (x:=(0:K)))
    have hn' : ¬IsRoot ((1+C (s:K)*X^L)^E) 0 := by simp [IsRoot,zero_pow hl.ne']
    rw [hnR,← hnA,← rootMultiplicity_mul hab,hprod,
      rootMultiplicity_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ hn)),
      rootMultiplicity_eq_zero hn',hm,add_zero,if_pos rfl]
  rw [if_neg ht, multiplicity_reverse ht ha']
  by_cases hr : t^L= -(s:K)
  · rw [if_pos hr]
    have hx := root_allocation hs hl hpl hprod hdis hr
    have hy := root_allocation hs hl hpl hprod hdis ((root_condition_inv hs t L).mpr hr)
    by_cases hz : A.eval t = 0 <;> by_cases hw : A.eval t⁻¹ = 0
    · rw [(hx.1 hz).2,(hy.1 hw).1,if_pos hw,if_pos hz];simp
    · rw [(hx.1 hz).2,(hy.2 hw).1,if_neg hw,if_pos hz];simp
    · rw [(hx.2 hz).2,(hy.1 hw).1,if_pos hw,if_neg hz];simp [mul_two]
    · rw [(hx.2 hz).2,(hy.2 hw).1,if_neg hw,if_neg hz];simp
  rw [if_neg hr]
  have hnr (x : K) (hx : x ≠ 0) (hnx : x^L ≠ -(s:K)) : ¬(A*B).IsRoot x := by
    have hnt : ¬(1+C (s:K)*X^L).IsRoot x := mt (root_condition hs x L).mp hnx
    rw [hprod,IsRoot.def,eval_mul,eval_X,eval_pow]
    exact mul_ne_zero hx (pow_ne_zero _ (show eval x (1+C (s:K)*X^L) ≠ 0 from hnt))
  have hna : ¬A.IsRoot t⁻¹ := fun h => hnr _ (inv_ne_zero ht)
    (mt (root_condition_inv hs t L).mp hr) (h.dvd (dvd_mul_right _ _))
  have hnb : ¬B.IsRoot t := fun h => hnr _ ht hr (h.dvd (dvd_mul_left _ _))
  rw [rootMultiplicity_eq_zero hna,rootMultiplicity_eq_zero hnb,add_zero]

#print axioms reciprocal_root_multiplicity
end Trinomial.LocalBlock8
