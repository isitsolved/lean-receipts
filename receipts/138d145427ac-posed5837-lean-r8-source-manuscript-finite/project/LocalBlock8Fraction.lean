import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! A local value for a rational function. The numerator and denominator
may be replaced by any presentation with nonvanishing denominator at x. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {K : Type*} [Field K]

def FractionAt (P F : K[X]) (x c : K) : Prop :=
  ∃ N D : K[X], P*D=F*N ∧ D.eval x ≠ 0 ∧ c = N.eval x / D.eval x

theorem FractionAt.unique {P F : K[X]} {x a b : K} (hf : F ≠ 0)
    (ha : FractionAt P F x a) (hb : FractionAt P F x b) : a=b := by
  obtain ⟨N,D,hN,hD,rfl⟩ := ha
  obtain ⟨M,G,hM,hG,rfl⟩ := hb
  apply (div_eq_div_iff hD hG).mpr
  rw [← eval_mul,← eval_mul]
  apply congrArg (eval x)
  apply mul_left_cancel₀ hf
  rw [← mul_assoc,← hN,← mul_assoc,← hM]
  ring

theorem FractionAt.rotate {P F : K[X]} {w x a : K} (hw : w ≠ 0)
    (hp : P.comp (C w * X)=C w * P) (hf : F.comp (C w*X)=C w*F)
    (ha : FractionAt P F (w*x) a) : FractionAt P F x a := by
  obtain ⟨N,D,hN,hD,hval⟩ := ha
  refine ⟨N.comp (C w*X), D.comp (C w*X), ?_, ?_, ?_⟩
  · have heq := congrArg (fun Q : K[X] => Q.comp (C w*X)) hN
    change (P*D).comp _ = (F*N).comp _ at heq
    rw [mul_comp,mul_comp,hp,hf,mul_assoc,mul_assoc] at heq
    exact mul_left_cancel₀ (C_ne_zero.mpr hw) heq
  · rwa [eval_comp,eval_mul,eval_C,eval_X]
  · rwa [eval_comp,eval_comp,eval_mul,eval_C,eval_X]

#print axioms FractionAt.unique
#print axioms FractionAt.rotate
end Trinomial.LocalBlock8
