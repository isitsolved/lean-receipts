import SupportGroup8Rotation
import LocalBlock8Multiplicity

/-! §7. The multiplicities in the reduced reciprocal product are the
signed label counts that occur in the valuation of U. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F]

abbrev reduceY (K : Type*) [Field K] (P : ℤ[X]) := P.map (Int.castRingHom K)
def reciprocalY (K : Type*) [Field K] (A₁ B₁ : ℤ[X]) : K[X] :=
  (reduceY K A₁).reverse * reduceY K B₁

lemma TransformedFactors.map_reverse (K : Type*) [Field K]
    (g : TransformedFactors A s L E Q A₁ B₁) (hs : s=1 ∨ s= -1) (hl : 0 < L) :
    reduceY K A₁.reverse = (reduceY K A₁).reverse ∧
    reduceY K B₁.reverse = (reduceY K B₁).reverse := by
  have hb := (transformed_data (E:=E) (Q:=Q) hs hl).2
  rw [← g.product,leadingCoeff_mul,g.monic.leadingCoeff,one_mul] at hb
  have hn : (Int.castRingHom K) B₁.leadingCoeff ≠ 0 := by
    rw [hb,map_pow]
    apply pow_ne_zero
    rcases hs with rfl|rfl <;> simp
  have hd : (reduceY K B₁).natDegree = B₁.natDegree := by
    apply le_antisymm natDegree_map_le
    apply le_natDegree_of_ne_zero
    change (B₁.map (Int.castRingHom K)).coeff B₁.natDegree ≠ 0
    rw [coeff_map]
    exact hn
  constructor
  · rw [reverse,reverse,show (reduceY K A₁).natDegree = _ from g.monic.natDegree_map _,reflect_map]
  · rw [reverse,reverse,hd,reflect_map]

lemma TransformedFactors.reduced_product [CharP K p]
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (hh : 0 < H) :
    reduceY K A₁ * reduceY K B₁ = X * (1+C (s:K)*X^L)^E := by
  rw [reduceY,reduceY,← Polynomial.map_mul,g.product,transformed,Polynomial.map_sub,
    Polynomial.map_mul,map_X,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,
    Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,map_C]
  simp [zero_pow hh.ne']

lemma TransformedFactors.constant_ne (K : Type*) [Field K]
    (g : TransformedFactors A s L E Q A₁ B₁) : (A₁.coeff 0:K) ≠ 0 := by
  rcases g.constant with h|h <;> rw [h] <;> simp

lemma RowPair.reduced_multiplicity [DecidableEq K] [CharP K p]
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hl : ¬ p ∣ L) (x : K) :
    rootMultiplicity x (reciprocalY K A₁ B₁) =
      if x=0 then 1 else if x^L= -(s:K) then E *
        (1 + (if (reduceY K A₁).eval x⁻¹ = 0 then 1 else 0) -
          (if (reduceY K A₁).eval x = 0 then 1 else 0)) else 0 := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  apply Trinomial.LocalBlock8.reciprocal_root_multiplicity hr.2.1 hL
    (Nat.zero_lt_of_lt f.above) hl (g.reduced_product f.positive)
  · rw [← coeff_zero_eq_eval_zero,reduceY,coeff_map]
    exact g.constant_ne K
  · intro t ht
    rw [reduceY,reduceY,eval_map,eval_map]
    exact or_iff_not_imp_left.mpr fun h =>
      (f.factor_units hr g φ ht).2 (Classical.byContradiction fun h' => h ((f.factor_units hr g φ ht).1 h'))

variable [CharP K p] {ρ : F → K}

lemma RowPair.eval_zero_iff (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hρ : RootReduction v L s ρ) {t : F} (ht : t^L = -(s:F)) :
    (reduceY K A₁).eval (ρ t) = 0 ↔ t⁻¹ ∈ rowLabels L E u s A φ ρ := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hi : (t⁻¹)^L = -(s:F) := by
    rw [inv_pow,ht]
    rcases (show s=1 ∨ s= -1 from hr.2.1) with h|h <;> rw [h] <;> simp
  rw [mem_rowLabels φ ρ hL,and_iff_right hi,(hρ t ht).2.1,reduceY,eval_map]
  have h := f.factor_units hr g φ (hρ t ht).1
  constructor
  · exact fun hz => Classical.byContradiction fun hn => h.1 hn hz
  · intro hz
    have hm := congrArg (eval (ρ t)) (g.reduced_product (K:=K) f.positive)
    have he : 1 + (s:K)*(ρ t)^L = 0 := by
      rw [(hρ t ht).1]
      rcases (show s=1 ∨ s= -1 from hr.2.1) with h|h <;> rw [h] <;> norm_num
    rw [eval_mul,reduceY,reduceY,eval_map,eval_map,eval_mul,eval_X,eval_pow,eval_add,
      eval_one,eval_mul,eval_C,eval_pow,eval_X,he,zero_pow (Nat.zero_lt_of_lt f.above).ne',
      mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_right (h.2 hz)

#print axioms TransformedFactors.map_reverse
#print axioms RowPair.reduced_multiplicity
#print axioms RowPair.eval_zero_iff
end Trinomial.FiniteApplication
