import FourierInverse8Middle
import SupportGroup8Pattern
import LocalBlock8Fraction

/-! §7. At all middle points the same rational function has a nonzero
local value. The two identities remember the row label. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] {ρ : F → K}

open Trinomial.LocalBlock8

theorem RowPair.middle_fraction_detailed [CharZero F] [CharP K p] (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ) (hq : QuotientReduction L s ρ)
    {t : F} (ht : t^L = -(s:F))
    (hm : v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) = ↑(H:ℚ)) :
    let R := ρ ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t / ((p:F)^H*t))
    ∃ c : K, c ≠ 0 ∧ FractionAt (reciprocalY K A₁ B₁) (reduceY K A₁ * reduceY K B₁)
      (ρ t) c ∧
      ((t ∉ rowLabels L E u s A φ ρ ∧ R*ρ t = (A₁.coeff 0:K)*c) ∨
       (t ∈ rowLabels L E u s A φ ρ ∧ R = ((-1:K)^E*(A₁.coeff 0:K)*c)*ρ t)) := by
  have hl : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hs : s=1 ∨ s= -1 := hr.2.1
  have hs0 : (s:K) ≠ 0 := by rcases hs with h|h <;> rw [h] <;> simp
  have hz := (hρ t ht).1
  have hz0 : ρ t ≠ 0 := by
    intro hz';rw [hz',zero_pow hl.ne'] at hz
    exact (neg_ne_zero.mpr hs0) hz.symm
  have hvw := g.reduced_product (K:=K) f.positive
  obtain ⟨ha,hb⟩ := g.map_reverse K hs hl
  let V := reduceY K A₁
  let W := reduceY K B₁
  let z := ρ t
  have hi : (t⁻¹)^L = -(s:F) := by rw [inv_pow,ht];rcases hs with h|h <;> rw [h] <;> simp
  have hiff := f.eval_zero_iff v hr g φ hρ hi
  rw [inv_inv,(hρ t ht).2.1] at hiff
  have hvz : V.reverse.eval z = 0 ↔ t ∈ rowLabels L E u s A φ ρ := by
    unfold V z
    rw [←ha,reduceY,eval_map,eval₂_rev_at _ hz0,mul_eq_zero,
      or_iff_left (pow_ne_zero _ hz0)]
    simpa only [reduceY,eval_map] using hiff
  obtain h|h := f.middle_branches v hr g φ hv hρ hq ha hb ht hm
  · obtain ⟨h0,h1,h2⟩ := h
    refine ⟨V.reverse.eval z / V.eval z,div_ne_zero h1 h0,
      ⟨V.reverse,V,?_,h0,rfl⟩,Or.inl ⟨mt hvz.mpr h1,?_⟩⟩
    · change (V.reverse*W)*V = (V*W)*V.reverse
      ring
    · rw [←mul_div_assoc];exact h2
  · obtain ⟨h0,h1,h2⟩ := h
    have hwt : W.reverse.eval z ≠ 0 := h1
    have hrev := reverse_signed hs hl hvw
    have hmark : t ∈ rowLabels L E u s A φ ρ := by
      apply hvz.mp
      have hq' := congrArg (eval z) hrev
      rw [eval_mul,eval_mul,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X,hz] at hq'
      have hh : 1+(s:K)* -(s:K) = 0 := by rcases hs with h|h <;> rw [h] <;> norm_num
      rw [eval_C,hh,zero_pow (Nat.zero_lt_of_lt f.above).ne',mul_zero] at hq'
      exact (mul_eq_zero.mp hq').resolve_right hwt
    refine ⟨(s:K)^E*W.eval z/(z*W.reverse.eval z),
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hs0) h0) (mul_ne_zero hz0 h1),
      ⟨C ((s:K)^E)*W,X*W.reverse,?_,?_,?_⟩,Or.inr ⟨hmark,?_⟩⟩
    · change (V.reverse*W)*(X*W.reverse) = (V*W)*(C ((s:K)^E)*W)
      rw [show (V.reverse*W)*(X*W.reverse) = (V.reverse*W.reverse)*(X*W) by ring]
      change V.reverse * W.reverse = _ at hrev
      change V*W = _ at hvw
      rw [hrev,hvw]
      ring
    · rw [eval_mul,eval_X];exact mul_ne_zero hz0 hwt
    · rw [eval_mul,eval_mul,eval_C,eval_X]
    · rw [h2,neg_eq_neg_one_mul (s:K),mul_pow]
      unfold W z reduceY
      ring

theorem RowPair.middle_fraction [CharZero F] [CharP K p] (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ) (hq : QuotientReduction L s ρ)
    {t : F} (ht : t^L = -(s:F))
    (hm : v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) = ↑(H:ℚ)) :
    let R := ρ ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t / ((p:F)^H*t))
    ∃ c : K, c ≠ 0 ∧ FractionAt (reciprocalY K A₁ B₁) (reduceY K A₁ * reduceY K B₁)
      (ρ t) c ∧
      (R*ρ t = (A₁.coeff 0:K)*c ∨ R = ((-1:K)^E*(A₁.coeff 0:K)*c)*ρ t) := by
  obtain ⟨c,hc,hq',h⟩ := f.middle_fraction_detailed v hr g φ hv hρ hq ht hm
  exact ⟨c,hc,hq',h.imp And.right And.right⟩

#print axioms RowPair.middle_fraction
end Trinomial.FiniteApplication
