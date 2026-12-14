import RowSelection8
import RieszOrder8Gap

/-! The weight-zero digit form is exactly the expansion of the first
scaled row reduced modulo p. Consequently it is enough to check the
larger support period on one of the two row factors. -/
noncomputable section
open Polynomial Trinomial.LocalBlock8 Trinomial.RowDerivative
namespace Trinomial.FiniteApplication

variable {p E H L u v r N k : ℕ} {s : ℤ} {A B : ℤ[X]}
variable [Fact p.Prime]

lemma initial_row (φ : ZMod (p^H) →+* ZMod p) (he : 0 < E) (hh : 0 < H)
    (ha : regular (p^H) E u A) :
    form p E H (E*(H*u)) A = expand (ZMod p) E ((row (p^H) E u 0 A).map φ) := by
  ext i
  rw [coeff_form,coeff_expand he,scaled_eq ha i,Nat.cast_pow,← pow_mul]
  by_cases hu : u < i/E
  · rw [scaled_zero ha hu,mul_zero,part_zero]
    split
    · rw [coeff_map,row_gt he ha 0 hu,map_zero]
    · rfl
  have hweight : H*i + E*(H*(u-i/E)) = E*(H*u)+H*(i%E) := by
    have hu' : i/E ≤ u := by omega
    have he' : H*i = E*(H*(i/E)) + H*(i%E) := by
      calc
        _ = H*(E*(i/E)+i%E) := by rw [Nat.div_add_mod]
        _ = _ := by ring
    have := Nat.mul_le_mul_left E (Nat.mul_le_mul_left H hu')
    rw [he',Nat.mul_sub,Nat.mul_sub]
    omega
  rw [part_pow_mul he (by omega : E*(H*u) ≤ H*i+E*(H*(u-i/E))),hweight]
  by_cases hd : E ∣ i
  · rw [if_pos hd,Nat.mod_eq_zero_of_dvd hd,mul_zero,add_zero,if_pos rfl,
      coeff_map,row_coeff he ha,add_zero,Nat.mul_div_cancel' hd,map_intCast]
  · have hm : 0 < i%E := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
    have := Nat.mul_pos hh hm
    rw [if_neg hd,if_neg (by omega)]

lemma initial_coprime (φ : ZMod (p^H) →+* ZMod p) (he : 0 < E) (hh : 0 < H)
    (ha : regular (p^H) E u A) (hb : regular (p^H) E v B)
    (ht : ¬p ∣ L) (hs : s=1 ∨ s= -1)
    (hf : form p E H (E*(H*u)) A * form p E H (E*(H*v)) B = -X^(E*L) - C (s:ZMod p)) :
    IsCoprime (form p E H (E*(H*u)) A) (form p E H (E*(H*v)) B) := by
  rw [initial_row φ he hh ha,initial_row φ he hh hb] at hf ⊢
  let P := (row (p^H) E u 0 A).map φ
  let Q := (row (p^H) E v 0 B).map φ
  have hPQ : -P * Q = X^L - C (-(s:ZMod p)) := by
    apply expand_injective he
    rw [map_mul,map_neg,map_sub,map_pow,expand_X,expand_C,← pow_mul,neg_mul,
      show expand (ZMod p) E P * expand (ZMod p) E Q = _ from hf,map_neg]
    ring
  have hdz : (L : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff L p).mp ht
  have hsz : -(s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hsep : (-P*Q).Separable := by
    rw [hPQ]
    exact separable_X_pow_sub_C _ hdz hsz
  exact ((IsCoprime.neg_left_iff _ _).mp hsep.isCoprime).map (expand (ZMod p) E).toRingHom

lemma initial_partner {P Q : (ZMod p)[X]} (_he : 0 < E) (hh : 0 < H)
    (hl : r ∣ L) (hn : P ≠ 0) (hP : ∀ i, P.coeff i ≠ 0 → E*r ∣ i)
    (hf : P*Q = -X^(E*L) - C (s:ZMod p)) :
    ∀ i, Q.coeff i ≠ 0 → E*r ∣ i := by
  have hz : badLayer E H r 0 (P*Q) = 0 := by
    apply badLayer_start
    intro i hi
    by_cases h0 : i=0
    · rw [h0]; exact dvd_zero _
    by_cases hL : i=E*L
    · rw [hL]; exact Nat.mul_dvd_mul_left E hl
    apply (hi _).elim
    rw [hf,coeff_sub,coeff_neg,coeff_X_pow,coeff_C,if_neg hL,if_neg h0]
    simp
  rw [badLayer_mul hP] at hz
  have hb := (mul_eq_zero.mp hz).resolve_left hn
  intro i hi
  have hg : ResGood E H r 0 i := by
    by_contra h
    exact hi (badLayer_zero_iff.mp hb i h)
  obtain ⟨a,b,ha,hm⟩ := hg
  have ha0 : a=0 := by
    by_contra h
    have := Nat.mul_pos hh (Nat.pos_of_ne_zero h)
    omega
  rw [ha0] at hm
  exact Nat.modEq_zero_iff_dvd.mp hm

#print axioms initial_row
#print axioms initial_partner
end Trinomial.FiniteApplication
