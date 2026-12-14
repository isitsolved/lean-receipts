import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial
namespace Trinomial
set_option maxHeartbeats 1600000

private lemma norm_form {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w^n = 1) :
    (1+w)*(1+w⁻¹) = (Complex.normSq (1+w) : ℂ) := by
  have he : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow,hw,norm_one,one_pow]
  rw [Complex.inv_eq_conj he,← Complex.mul_conj,map_add,map_one]

private lemma norm_form_unique {n e : ℕ} (hn : 0 < n) (he : 0 < e)
    {w u : ℂ} (hw : w^n = 1) (hu : u^n = 1)
    (h : ((1+w)*(1+w⁻¹))^e = ((1+u)*(1+u⁻¹))^e) :
    (1+w)*(1+w⁻¹) = (1+u)*(1+u⁻¹) := by
  rw [norm_form hn hw,norm_form hn hu,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Complex.ofReal_inj] at h
  rw [norm_form hn hw,norm_form hn hu,Complex.ofReal_inj]
  exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) he.ne').mp h

/-- For a root of unity, every conjugate of (1+w)(1+w⁻¹) is nonnegative.
If a positive power is rational, so is the value itself. -/
theorem norm_form_rational {n e : ℕ} (hn : 0 < n) (he : 0 < e)
    {w : ℂ} (hw : w^n = 1) (q : ℚ) (hq : ((1+w)*(1+w⁻¹))^e = q) :
    ∃ r : ℚ, (1+w)*(1+w⁻¹) = (r : ℂ) := by
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K := IsAlgClosure.isGalois ℚ K
  have hmem : w ∈ K := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow hn (by rw [hw]; exact isAlgebraic_one))
  let W : K := ⟨w,hmem⟩
  let T := (1+W)*(1+W⁻¹)
  have hw' : W^n = 1 := by
    apply K.val.injective
    rw [map_pow,map_one]
    exact hw
  have ht : T^e = (q : K) := by
    apply K.val.injective
    rw [map_ratCast]
    unfold T
    simp only [map_pow,map_mul,map_add,map_one,map_inv₀]
    exact hq
  have hf : T ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed T).mpr
    intro f
    have hwf : (K.val (f W))^n = 1 := by rw [← map_pow, ← map_pow,hw',map_one,map_one]
    have heq : (K.val (f T))^e = K.val T ^ e := by
      rw [← map_pow,← map_pow,← map_pow,ht,map_ratCast]
    apply K.val.injective
    unfold T at heq ⊢
    simp only [map_mul,map_add,map_one,map_inv₀] at heq ⊢
    exact norm_form_unique hn he hwf hw heq
  obtain ⟨r,hr⟩ := hf
  have hr' := congrArg K.val hr
  change K.val (r : K) = K.val T at hr'
  rw [map_ratCast] at hr'
  unfold T at hr'
  simp only [map_mul,map_add,map_one,map_inv₀] at hr'
  exact ⟨r,hr'.symm⟩

lemma inverse_exponent_dvd {d e p h : ℕ} (he : 0 < e) (hp : Nat.Prime p)
    {z c : ℂ} (hz : z ≠ 0) (hc : c^2 = (p : ℂ)^(2*h))
    (hf : z*(1+z^d)^e = c) (hi : z⁻¹*(1+(z⁻¹)^d)^e = c) :
    e ∣ 2*h := by
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcn : c ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 2 ≠ 0)] at hc
    exact pow_ne_zero _ hpn hc.symm
  have hw : z^(d*e+2) = 1 := by
    have hz' : (1+(z⁻¹)^d)^e * (z^d)^e = (1+z^d)^e := by
      rw [← mul_pow,inv_pow,add_mul,one_mul,inv_mul_cancel₀ (pow_ne_zero d hz),add_comm]
    apply mul_right_cancel₀ hcn
    calc z^(d*e+2)*c = z^(d*e+2)*(z⁻¹*(1+(z⁻¹)^d)^e) := by rw [hi]
         _ = z*((1+(z⁻¹)^d)^e*(z^d)^e) := by
           rw [pow_add,pow_mul]
           field_simp
         _ = 1*c := by rw [hz',hf,one_mul]
  have hwd : (z^d)^(d*e+2) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hw,one_pow]
  have ht : ((1+z^d)*(1+(z^d)⁻¹))^e = (p:ℂ)^(2*h) := by
    rw [← hc,mul_pow,← inv_pow]
    calc (1+z^d)^e * (1+(z⁻¹)^d)^e =
        (z*(1+z^d)^e)*(z⁻¹*(1+(z⁻¹)^d)^e) := by field_simp
      _ = c^2 := by rw [hf,hi,sq]
  obtain ⟨r,hr⟩ := norm_form_rational (by omega) he hwd ((p:ℚ)^(2*h)) (by simpa using ht)
  rw [hr] at ht
  have hrpow : r^e = (p:ℚ)^(2*h) := by exact_mod_cast ht
  have : Fact p.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat p) hrpow
  rw [padicValRat.pow,padicValRat.pow,padicValRat.self hp.one_lt,mul_one] at hv
  have hdv : (e:ℤ) ∣ ((2*h:ℕ):ℤ) := ⟨padicValRat p r,hv.symm⟩
  exact_mod_cast hdv

/-- The reciprocal-root obstruction for every reduced exponent at least three. -/
theorem no_inverse_general {d e p h : ℕ} (he : 3 ≤ e) (hp : Nat.Prime p)
    (hcop : Nat.Coprime e h) {z : ℂ} (hz : z ≠ 0)
    (hf : z*(1+z^d)^e = (p:ℂ)^h) (hi : z⁻¹*(1+(z⁻¹)^d)^e = (p:ℂ)^h) :
    False := by
  have hc : ((p:ℂ)^h)^2 = (p:ℂ)^(2*h) := by rw [← pow_mul,mul_comm]
  have hdv := hcop.dvd_of_dvd_mul_right (inverse_exponent_dvd (by omega) hp hz hc hf hi)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdv
  omega

#print axioms norm_form_rational
#print axioms inverse_exponent_dvd
#print axioms no_inverse_general
end Trinomial
