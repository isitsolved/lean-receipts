import AxialLattice
import Mathlib.Algebra.Polynomial.Div

namespace Axial
open Polynomial
/-- Regular matrix entries are polynomials in the additive parameter. -/
structure AdditiveAction (n : ℕ) where
  matrix : ℚ → Mat n
  at_zero : matrix 0 = 1
  at_add : ∀ s t, matrix (s+t) = matrix s * matrix t
  regular : ∀ i j, ∃ P : Polynomial ℚ, ∀ t, matrix t i j = P.eval t

private theorem uniformDen (P : Polynomial ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ h : ℤ, Integral ((D:ℚ)*P.eval (h:ℚ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,hd⟩ := hp
    obtain ⟨E,hE,he⟩ := hq
    refine ⟨D*E,mul_ne_zero hD hE,fun h => ?_⟩
    convert ((Integral.natCast E).mul (hd h)).add ((Integral.natCast D).mul (he h)) using 1
    simp; ring
  | monomial i a =>
    refine ⟨a.den,a.den_nz,fun h => ?_⟩
    convert (Integral.intCast a.num).mul ((Integral.intCast h).pow i) using 1
    rw [eval_monomial,←Rat.mul_den_eq_num a]; ring

private theorem uniformFamily {ι : Type*} [Fintype ι] (P : ι → Polynomial ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ i (h : ℤ), Integral ((D:ℚ)*(P i).eval (h:ℚ)) := by
  classical
  choose d hd hdi using fun i => uniformDen (P i)
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),fun i h => ?_⟩
  obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hq,Nat.cast_mul]
  convert (Integral.natCast q).mul (hdi i h) using 1 <;> ring

theorem AdditiveAction.clear_steps {n : ℕ} (g : AdditiveAction n) (δ : ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ h : ℤ, ∀ l : ℕ, (D:ℤ) ∣ l*h →
      IntegralMat ((l:ℚ) • g.matrix ((h:ℚ)*δ)) := by
  classical
  choose P hP using g.regular
  let R (e : Fin n × Fin n) := (P e.1 e.2).comp (X*C δ)
  have hR (e : Fin n × Fin n) : ∃ Q : Polynomial ℚ, R e - C ((R e).eval 0) = X*Q := by
    simpa using (@Polynomial.X_sub_C_dvd_sub_C_eval ℚ 0 _ (R e))
  choose Q hQ using hR
  obtain ⟨D,hD,hDQ⟩ := uniformFamily Q
  refine ⟨D,hD,?_⟩
  rintro h l ⟨q,hq⟩ i j
  have hE := congrArg (fun p : Polynomial ℚ => p.eval (h:ℚ)) (hQ (i,j))
  simp [R,eval_comp] at hE
  rw [mul_comm δ (h:ℚ)] at hE
  have h0 : Integral ((P i j).eval 0) := by
    rw [←hP,g.at_zero]; by_cases hij : i=j <;> simp [Matrix.one_apply,hij,Integral.one,Integral.zero]
  change Integral ((l:ℚ)*g.matrix ((h:ℚ)*δ) i j)
  rw [hP]
  have hq' : (l:ℚ)*(h:ℚ) = (D:ℚ)*(q:ℚ) := by exact_mod_cast hq
  convert ((Integral.natCast l).mul h0).add ((Integral.intCast q).mul (hDQ (i,j) h)) using 1
  linear_combination (l:ℚ)*hE+((Q (i,j)).eval (h:ℚ))*hq'

end Axial
