import FourierInverse8Fraction
/-! §7. A single monomial in the symmetric case determines the label
through one of two explicit residue values. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] {ρ : F → K}

open Trinomial.LocalBlock8

lemma reciprocal_scalar {P V W : K[X]} {c : K} (hs : s=1 ∨ s= -1) (hl : 0<L)
    (hr : V*W = X*(1+C (s:K)*X^L)^E)
    (hp : P = C c * (X*(X^L+C (s:K))^E)) (x : K) :
    V*W ≠ 0 ∧ FractionAt P (V*W) x (c*(s:K)^E) := by
  have hne : (1+C (s:K)*X^L) ≠ 0 := by
    intro h
    have h0 := congrArg (eval (0:K)) h
    simp [hl.ne'] at h0
  have hb : X^L+C (s:K) = C (s:K)*(1+C (s:K)*X^L) := by
    rcases hs with h|h <;> rw [h] <;> simp; ring
  rw [hr]
  refine ⟨mul_ne_zero X_ne_zero (pow_ne_zero _ hne),C (c*(s:K)^E),1,?_,?_,?_⟩
  · rw [hp,hb,mul_pow,map_mul,map_pow];ring
  · simp
  · simp

theorem RowPair.symmetric_middle [CharZero F] [CharP K p] (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ) (hq : QuotientReduction L s ρ)
    {a : ℤ} {j : ℕ} (hU : signedU L s A₁ B₁ = C (a*(p:ℤ)^H)*X^j)
    (hall : ∀ t : F, t^L = -(s:F) →
      v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) = ↑(H:ℚ))
    (hP : ∃ c : K, c ≠ 0 ∧ reciprocalY K A₁ B₁ = C c * (X*(X^L+C (s:K))^E)) :
    ∃ d : K, d ≠ 0 ∧ ∀ t : F, t^L = -(s:F) →
      (a:K)*(ρ t)^j = if t ∈ rowLabels L E u s A φ ρ then (-1:K)^E*d*(ρ t)^2 else d := by
  have hl : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hs : s=1 ∨ s= -1 := hr.2.1
  have hs0 : (s:K) ≠ 0 := by rcases hs with h|h <;> rw [h] <;> simp
  obtain ⟨c,hc,hP'⟩ := hP
  let d := c*(s:K)^E
  refine ⟨(A₁.coeff 0:K)*d,mul_ne_zero (g.constant_ne K)
    (mul_ne_zero hc (pow_ne_zero _ hs0)),?_⟩
  intro t ht
  obtain ⟨w,_,hw,he⟩ := f.middle_fraction_detailed v hr g φ hv hρ hq ht (hall _ ht)
  obtain ⟨hn,hv'⟩ := reciprocal_scalar hs hl (g.reduced_product f.positive) hP' (ρ t)
  have hwd : w=d := hw.unique hn hv'
  have hz0 : ρ t ≠ 0 := by
    have hz := (hρ t ht).1
    intro hz';rw [hz',zero_pow hl.ne'] at hz
    exact (neg_ne_zero.mpr hs0) hz.symm
  have hp : (p:F) ≠ 0 := by exact_mod_cast (show p.Prime from hr.1).ne_zero
  have heq : (signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t / ((p:F)^H*t) =
      (C a * X^j).eval₂ (Int.castRingHom F) t / X.eval₂ (Int.castRingHom F) t := by
    rw [hU]
    simp only [eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom,Int.cast_mul,
      Int.cast_pow,Int.cast_natCast]
    rw [div_mul_eq_div_div,show (a:F)*p^H*t^j/(p:F)^H = a*t^j by field_simp]
  rw [hwd,heq,hq _ ht _ _ (by rw [eval₂_X];exact hz0)] at he
  simp only [eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom] at he
  rcases he with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · rw [if_neg h0]
    rwa [div_mul_cancel₀ _ hz0] at h1
  · rw [if_pos h0]
    rw [div_eq_iff hz0] at h1
    rw [h1];ring

#print axioms RowPair.symmetric_middle
end Trinomial.FiniteApplication
