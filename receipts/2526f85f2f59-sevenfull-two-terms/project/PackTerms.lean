import Pack
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Pack
open Finset
noncomputable section

def val (x y : ℝ) : E → ℝ
  | .c n => n
  | .x => x
  | .y => y
  | .plus a b => val x y a + val x y b
  | .mul a b => val x y a * val x y b
  | .neg a => -val x y a

/-- Keep a finite signed term expansion only in the proof. The checker never
constructs it and only evaluates the circuit at the specified integer pair. -/
theorem terms (e : E) (x y : ℝ) (B s : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (c : ι → ℤ),
      (∀ i, a i ≤ wd e) ∧
      (∑ i, |c i|) = (mass e:ℤ) ∧
      (∑ i, c i * (B:ℤ)^(a i+s*b i)) = enc B (B^s) e ∧
      (∑ i, (c i:ℝ)*x^(a i)*y^(b i)) = val x y e := by
  induction e with
  | c n =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => n, by simp [wd,mass,enc,val]⟩
  | x =>
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 1, by simp [wd,mass,enc,val]⟩
  | y =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => 1, by simp [wd,mass,enc,val]⟩
  | neg e ih =>
    obtain ⟨ι,hι,a,b,c,hw,hm,he,hv⟩ := ih
    refine ⟨ι,hι,a,b,fun i => -c i,hw,?_,?_,?_⟩
    · simpa [abs_neg,mass] using hm
    · simp only [neg_mul,sum_neg_distrib,he,enc]
    · simp only [Int.cast_neg,neg_mul,sum_neg_distrib,hv,val]
  | plus e f ih jh =>
    obtain ⟨ι,hι,a,b,c,hw,hm,he,hv⟩ := ih
    obtain ⟨κ,hκ,d,g,r,jw,jm,je,jv⟩ := jh
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim a d,Sum.elim b g,Sum.elim c r,?_,?_,?_,?_⟩
    · rintro (i|j)
      · exact (hw i).trans (le_max_left _ _)
      · exact (jw j).trans (le_max_right _ _)
    all_goals simp [Fintype.sum_sum_type,hm,he,hv,jm,je,jv,mass,enc,val]
  | mul e f ih jh =>
    obtain ⟨ι,hι,a,b,c,hw,hm,he,hv⟩ := ih
    obtain ⟨κ,hκ,d,g,r,jw,jm,je,jv⟩ := jh
    refine ⟨ι × κ,inferInstance,fun p => a p.1 + d p.2, fun p => b p.1 + g p.2,
      fun p => c p.1 * r p.2,fun i => Nat.add_le_add (hw _) (jw _),?_,?_,?_⟩
    · simp only [Fintype.sum_prod_type,abs_mul,←mul_sum,←sum_mul,hm,jm,mass,Nat.cast_mul]
    · rw [Fintype.sum_prod_type,enc,←he,←je,sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show a i + d j + s * (b i + g j) = a i+s*b i+(d j+s*g j) by ring, pow_add]
      ring
    · rw [Fintype.sum_prod_type,val,←hv,←jv,sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul,pow_add,pow_add]
      ring
end
end Pack
