import PadicField8Reduction
import Mathlib.Tactic.LinearCombination

/-! §7. A signed monomial in the symmetric case.
A four-term identity on the residue field orbit replaces the complex
averaging argument, and also works in residue characteristic two. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {K : Type*} [Field K] {x y a d c : K} {L j : ℕ}

/-- Filter out x², xy and y. The coefficient at x cannot be
cancelled unless x equals one of them. -/
lemma orbit_alternative (hx : x ≠ 0) (hy : y ≠ 1) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ n : ℕ, (a*x^n-d)*(a*x^n-c*y^n) = 0) : x=1 ∨ x=y := by
  by_contra! hn
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hz : -(a*d)*(x-x^2)*(x-x*y)*(x-y) = 0 := by
    linear_combination h3 - (x^2+x*y+y)*h2 +
      (x^2*(x*y)+x^2*y+x*y*y)*h1 - x^2*(x*y)*y*h0
  have hx1 : x-x^2 ≠ 0 := by rw [show x-x^2 = x*(1-x) by ring];exact mul_ne_zero hx (sub_ne_zero.mpr hn.1.symm)
  have hx2 : x-x*y ≠ 0 := by rw [show x-x*y=x*(1-y) by ring];exact mul_ne_zero hx (sub_ne_zero.mpr hy.symm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hd)) hx1)
    hx2) (sub_ne_zero.mpr hn.2) hz

lemma power_alternative [IsAlgClosed K] {w z : K} (hw : IsPrimitiveRoot w L)
    (hl : 2 < L) (hj : j < L) (hz : z ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ t : K, t^L = z → a*t^j = d ∨ a*t^j = c*t^2) : j=0 ∨ j=2 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq z (by omega : 0 < L)
  have ht0 : t ≠ 0 := by intro h0;rw [h0,zero_pow (by omega)] at ht;exact hz ht.symm
  have hw0 : w ≠ 0 := hw.ne_zero (by omega)
  have hw2 : w^2 ≠ 1 := by
    intro h0
    exact hl.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (hw.dvd_of_pow_eq_one 2 h0))
  have hc : ∀ n : ℕ, (a*t^j*(w^j)^n-d)*(a*t^j*(w^j)^n-c*t^2*(w^2)^n) = 0 := by
    intro n
    have hh := h (t*w^n) (by rw [mul_pow,← pow_mul,mul_comm n,pow_mul,hw.pow_eq_one,
      one_pow,mul_one,ht])
    rw [mul_pow,mul_pow,← pow_mul w n j,← pow_mul w n 2,mul_comm n j,mul_comm n 2,
      pow_mul,pow_mul,← mul_assoc,← mul_assoc] at hh
    exact mul_eq_zero.mpr (hh.imp sub_eq_zero.mpr sub_eq_zero.mpr)
  rcases orbit_alternative (pow_ne_zero j hw0) hw2 (mul_ne_zero ha (pow_ne_zero j ht0)) hd hc
    with h0|h2
  · exact Or.inl (hw.pow_inj hj (by omega : 0 < L) (by rw [h0,pow_zero]))
  · exact Or.inr (hw.pow_inj hj hl h2)

theorem fiber_confinement [IsAlgClosed K] {w z : K} (P : K → Prop)
    (hw : IsPrimitiveRoot w L) (hl : 2 < L) (hj : j < L) (hz : z ≠ 0)
    (ha : a ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (h : ∀ t : K, t^L=z → (P t → a*t^j=c*t^2) ∧ (¬P t → a*t^j=d)) :
    ∃ b : K, (∀ t : K, t^L=z → P t → t^2=b) ∨ (∀ t : K, t^L=z → ¬P t → t^2=b) := by
  have hh := power_alternative hw hl hj hz ha hd (c:=c) (fun t ht => by
    by_cases hP : P t
    · exact Or.inr ((h t ht).1 hP)
    · exact Or.inl ((h t ht).2 hP))
  rcases hh with rfl|rfl
  · refine ⟨a/c,Or.inl (fun t ht hP => ?_)⟩
    have he := (h t ht).1 hP
    rw [pow_zero,mul_one] at he
    exact (eq_div_iff hc).mpr ((mul_comm _ _).trans he.symm)
  · exact ⟨d/a,Or.inr (fun t ht hP =>
      (eq_div_iff ha).mpr ((mul_comm _ _).trans ((h t ht).2 hP)))⟩

theorem lift_signed_root {F : Type*} [Field F] [IsAlgClosed F] {s : ℤ} {ρ : F → K}
    {ω : F} {w : K} (hL : 0 < L) (hs : s=1 ∨ s= -1)
    (hw : IsPrimitiveRoot w L) (hω : IsPrimitiveRoot ω L)
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    (hρ : ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K)) (t : K) (ht : t^L = -(s:K)) :
    ∃ x, x^L = -(s:F) ∧ ρ x = t := by
  let _ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(s:F)) hL
  have he := hρ _ hx
  have hne : ρ x ≠ 0 := by
    intro h
    rw [h,zero_pow hL.ne'] at he
    rcases hs with rfl|rfl <;> norm_num at he
  have hpow : (t/ρ x)^L = 1 := by rw [div_pow,ht,← he,div_self (pow_ne_zero _ hne)]
  obtain ⟨i,_,hi⟩ := hw.eq_pow_of_pow_eq_one hpow
  have hf (j : ℕ) : (ω^j*x)^L = -(s:F) := by
    rw [mul_pow,← pow_mul,mul_comm j,pow_mul,hω.pow_eq_one,one_pow,one_mul,hx]
  have hr (j : ℕ) : ρ (ω^j*x) = w^j*ρ x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,hrot _ (hf j),ih,pow_succ',mul_assoc]
  exact ⟨ω^i*x,hf i,(hr i).trans (by rw [hi,div_mul_cancel₀ _ hne])⟩

#print axioms fiber_confinement
#print axioms lift_signed_root
end Trinomial.FiniteApplication
