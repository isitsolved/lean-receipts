import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-!
# Specializing a symmetric square pencil to one variable

A nonzero rational polynomial can be kept nonzero while all but one of its
variables are specialized to distinct rational numbers.  The four fixed
variables and the remaining free one then produce the five square identities.
-/

namespace SquarePencil

open MvPolynomial

private theorem exists_distinct_specialization {n : ℕ}
    {p : MvPolynomial (Fin n) ℚ} (hp : p ≠ 0) :
    ∃ c : Fin n → ℚ, Function.Injective c ∧ eval c p ≠ 0 := by
  classical
  let box (i : Fin n) := Set.Ioo (i.val : ℚ) (i.val+1 : ℚ)
  have hbox (i : Fin n) : (box i).Infinite := Set.Ioo_infinite (by linarith)
  by_contra! no_point
  apply hp
  apply MvPolynomial.funext_set box hbox
  intro c hc
  have hc' (i : Fin n) : (i.val : ℚ) < c i ∧ c i < (i.val : ℚ)+1 := hc i (Set.mem_univ i)
  have hstrict : StrictMono c := by
    intro i j hij
    have hs : (i.val : ℚ)+1 ≤ (j.val : ℚ) := by exact_mod_cast hij
    exact ((hc' i).2.trans_le hs).trans (hc' j).1
  simpa using no_point c hstrict.injective

private theorem square_at_every_index {n : ℕ} (i₀ : Fin n)
    (S₁ S₂ P : MvPolynomial (Fin n) ℚ)
    (h₁ : S₁.IsSymmetric) (h₂ : S₂.IsSymmetric)
    (hP : P^2 = S₁ + X i₀ * S₂) (i : Fin n) :
    ∃ Q : MvPolynomial (Fin n) ℚ, Q^2 = S₁ + X i * S₂ := by
  classical
  let e := Equiv.swap i₀ i
  refine ⟨rename e P, ?_⟩
  simpa only [map_pow, map_add, map_mul, rename_X, h₁ e, h₂ e,
    e, Equiv.swap_apply_left] using congrArg (rename (R := ℚ) e) hP

/-- Every nondegenerate symmetric example in n > 4 variables gives a
one-variable example with four distinct fixed rational parameters. -/
theorem exists_five {n : ℕ} (hn : 4 < n) (i₀ : Fin n)
    (S₁ S₂ P : MvPolynomial (Fin n) ℚ)
    (h₁ : S₁.IsSymmetric) (h₂ : S₂.IsSymmetric) (hnz : S₂ ≠ 0)
    (hP : P^2 = S₁ + X i₀ * S₂) :
    ∃ (A B : Polynomial ℚ) (c : Fin 4 → ℚ) (y : Fin 4 → Polynomial ℚ) (z : Polynomial ℚ),
      B ≠ 0 ∧ Function.Injective c ∧
      (∀ i, y i ^ 2 = A + Polynomial.C (c i) * B) ∧ z ^ 2 = A + Polynomial.X * B := by
  classical
  obtain ⟨v,hv,hvB⟩ := exists_distinct_specialization hnz
  choose Q hQ using square_at_every_index i₀ S₁ S₂ P h₁ h₂ hP
  let f : Fin n := ⟨4,hn⟩
  let ι (i : Fin 4) : Fin n := ⟨i.val,by omega⟩
  let g (i : Fin n) : Polynomial ℚ := if i = f then Polynomial.X else Polynomial.C (v i)
  let φ := eval₂Hom Polynomial.C g
  have hrecover (p : MvPolynomial (Fin n) ℚ) :
      Polynomial.eval (v f) (φ p) = eval v p := by
    change Polynomial.eval (v f) (eval₂ Polynomial.C g p) = _
    rw [polynomial_eval_eval₂]
    have hc : (Polynomial.evalRingHom (v f)).comp Polynomial.C = RingHom.id ℚ := by
      ext; simp
    rw [hc]
    have hg : (fun i => Polynomial.eval (v f) (g i)) = v := by
      funext i
      by_cases h : i=f <;> simp [g,h]
    rw [hg,eval₂_id]
  refine ⟨φ S₁,φ S₂,fun i => v (ι i),fun i => φ (Q (ι i)),φ (Q f),?_,?_,?_,?_⟩
  · intro he
    apply hvB
    rw [← hrecover,he,Polynomial.eval_zero]
  · apply hv.comp
    intro i j hij
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
  · intro i
    have h : ι i ≠ f := by
      intro he
      have := congrArg Fin.val he
      dsimp [ι,f] at this
      omega
    simpa only [map_pow,map_add,map_mul,φ,eval₂Hom_X',g,if_neg h] using congrArg φ (hQ (ι i))
  · simpa only [map_pow,map_add,map_mul,φ,eval₂Hom_X',g,if_pos rfl] using congrArg φ (hQ f)

#print axioms exists_five

end SquarePencil
