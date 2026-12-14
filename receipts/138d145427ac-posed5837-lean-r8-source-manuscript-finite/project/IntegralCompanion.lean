import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
namespace Trinomial
set_option maxHeartbeats 1000000
private lemma positive_bezout {e h : ℕ} (he : 3 ≤ e) (hcop : Nat.Coprime e h) :
    ∃ r s : ℕ, h*r = 1 + e*s := by
  have : NeZero e := ⟨by omega⟩
  let u := ZMod.unitOfCoprime h hcop.symm
  let r := (↑u⁻¹ : ZMod e).val
  have hr : ((h*r : ℕ) : ZMod e) = 1 := by
    rw [Nat.cast_mul]
    unfold r
    rw [ZMod.natCast_zmod_val]
    exact u.val_inv
  have hmod : (h*r) % e = 1 := by
    have hh := congrArg ZMod.val hr
    rw [ZMod.val_natCast, ← Nat.cast_one (R:=ZMod e), ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 1 < e)] at hh
    exact hh
  refine ⟨r, h*r/e, ?_⟩
  have ht := Nat.mod_add_div (h*r) e
  rw [hmod] at ht
  exact ht.symm

/-- An integral inverse obtained from the constant coefficient, valid even
if the ambient ring has zero divisors. -/
lemma integral_inverse_of_constant {K : Type*} [CommRing K] {x : K} {A : ℤ[X]}
    (hm : A.Monic) (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hx : aeval x A = 0) :
    IsIntegral ℤ x ∧ ∃ y : K, IsIntegral ℤ y ∧ y*x = 1 := by
  have hix : IsIntegral ℤ x := ⟨A,hm,hx⟩
  have hiy : IsIntegral ℤ (aeval x A.divX) :=
    IsIntegral.of_mem_of_fg _ hix.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton ℤ x)
  have hxy := congrArg (aeval x) (divX_mul_X_add A)
  rw [map_add,map_mul,aeval_X,aeval_C,hx] at hxy
  refine ⟨hix,?_⟩
  rcases hu with hu|hu
  · refine ⟨-aeval x A.divX,hiy.neg,?_⟩
    rw [hu,map_one] at hxy
    linear_combination -hxy
  · refine ⟨aeval x A.divX,hiy,?_⟩
    rw [hu,map_neg,map_one] at hxy
    linear_combination hxy

/-- Extract a ramification parameter using Bézout exponents. All inversions
of rational scalars take place in ℚ before applying the algebra map. -/
lemma companion_of_integral_unit {K : Type*} [CommRing K] [Algebra ℚ K]
    {d e p h : ℕ} (hp : Nat.Prime p) (he : 3 ≤ e) (hcop : Nat.Coprime e h)
    {x y : K} (hix : IsIntegral ℤ x) (hiy : IsIntegral ℤ y)
    (hy : y*x = 1) (hf : x*(x^d+1)^e = (p:K)^h) :
    ∃ T U W : K, IsIntegral ℤ T ∧ IsIntegral ℤ U ∧ IsIntegral ℤ W ∧
      T^e = (p:K)*U ∧ U*W = 1 := by
  obtain ⟨r,s,hrs⟩ := positive_bezout he hcop
  let c := algebraMap ℚ K ((p:ℚ)⁻¹)
  have hc : (p:K)*c = 1 := by
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simpa [c] using congrArg (algebraMap ℚ K) (mul_inv_cancel₀ hpq)
  have hh : (x^d+1)^e = (p:K)^h*y := by
    rw [← hf,mul_comm _ y,← mul_assoc,hy,one_mul]
  let T := (x^d+1)^r*c^s
  have ht : T^e = (p:K)*y^r := by
    unfold T
    rw [mul_pow,← pow_mul,mul_comm r e,pow_mul,hh,mul_pow,← pow_mul,hrs,
      pow_add,pow_one,← pow_mul,mul_comm s e]
    calc (p*(p:K)^(e*s)*y^r)*c^(e*s) = p*y^r*((p:K)*c)^(e*s) := by rw [mul_pow]; ring
         _ = (p:K)*y^r := by rw [hc,one_pow,mul_one]
  have hit : IsIntegral ℤ T := by
    apply IsIntegral.of_pow (by omega : 0 < e)
    rw [ht]
    exact (isIntegral_natCast p).mul (hiy.pow r)
  exact ⟨T,y^r,x^r,hit,hiy.pow r,hix.pow r,ht,by rw [← mul_pow,hy,one_pow]⟩

/-- Every monic divisor with constant term ±1 supplies a parameter T whose
e-th power is p times an integral unit in the rational quotient algebra. -/
theorem integral_companion (d e p h : ℕ) (hp : Nat.Prime p) (he : 3 ≤ e)
    (_hh : 0 < h) (hcop : Nat.Coprime e h) (A : ℤ[X]) (hm : A.Monic)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hdv : A ∣ X * (X^d+1)^e - C ((p:ℤ)^h)) :
    let f := A.map (Int.castRingHom ℚ)
    let K := AdjoinRoot f
    let x := AdjoinRoot.root f
    ∃ T U W : K, IsIntegral ℤ x ∧ IsIntegral ℤ T ∧ IsIntegral ℤ U ∧
      IsIntegral ℤ W ∧ T^e = (p:K)*U ∧ U*W = 1 := by
  intro f K x
  have hx : aeval x A = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  obtain ⟨hix,y,hiy,hy⟩ := integral_inverse_of_constant hm hu hx
  obtain ⟨B,hB⟩ := hdv
  have hf : x*(x^d+1)^e = (p:K)^h := by
    have hv := congrArg (aeval x) hB
    simp only [map_sub,map_mul,map_add,map_pow,aeval_X,map_one,hx,zero_mul,
      map_natCast,sub_eq_zero] at hv
    exact hv
  obtain ⟨T,U,W,hit,hiu,hiw,ht,hw⟩ := companion_of_integral_unit hp he hcop hix hiy hy hf
  exact ⟨T,U,W,hix,hit,hiu,hiw,ht,hw⟩

#print axioms integral_inverse_of_constant
#print axioms companion_of_integral_unit
#print axioms integral_companion
end Trinomial
