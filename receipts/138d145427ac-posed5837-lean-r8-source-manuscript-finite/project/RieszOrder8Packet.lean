import LocalBlock8Coprime

/-! The weighted digit polynomials truncated modulo T^e.
This calculation uses e>h and no invertibility condition on h. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8

variable {p e h d x y : ℕ} [Fact p.Prime] {s : ℤ} {A B : ℤ[X]}

def packet (p e h x : ℕ) (A : ℤ[X]) : (ZMod p)[X][X] :=
  ∑ k ∈ range e, C (form p e h (x+k) A) * X^k

omit [Fact p.Prime] in
lemma coeff_packet {k : ℕ} (hk : k < e) :
    (packet p e h x A).coeff k = form p e h (x+k) A := by
  rw [packet,finsetSum_coeff]
  simp [hk]

lemma coeff_packet_mul (hx : Lower p e h x A) (hy : Lower p e h y B)
    {k : ℕ} (hk : k < e) :
    (packet p e h x A * packet p e h y B).coeff k = form p e h (x+y+k) (A*B) := by
  rw [coeff_mul,form_mul_low hk hx hy]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have ht : i+j=k := mem_antidiagonal.mp hij
  rw [coeff_packet (show i < e by omega),coeff_packet (show j < e by omega)]

lemma form_only_two {k : ℕ} (_hh : 0 < h) (hs : s=1 ∨ s= -1) (he : 0 < e)
    (hd : 0 < d) (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d)))
    (hk : k ≠ 0) (hkh : k ≠ h) :
    form p e h (e*(h*d)+k) (A*B) = 0 := by
  have hn := Nat.mul_pos he hd
  have hc (i : ℕ) : (A*B).coeff i =
      (if i = e*d+1 then 1 else 0) - (if i = e*d then 1 else 0) -
        (if i=0 then s*(p:ℤ)^(h*d) else 0) := by
    rw [hab,coeff_sub,coeff_sub,coeff_C,coeff_X_pow,coeff_X_pow]
  ext i
  rw [coeff_form,coeff_zero]
  by_contra hne
  obtain ⟨hi,hw⟩ := part_ne_iff.mp hne
  by_cases h0 : i=0
  · subst i
    have hc0 : (A*B).coeff 0 = -(s*(p:ℤ)^(h*d)) := by simp [hc,Ne.symm hn.ne']
    have hv : padicValInt p (-(s*(p:ℤ)^(h*d))) = h*d := by
      change padicValNat p (-(s*(p:ℤ)^(h*d))).natAbs = h*d
      rcases hs with rfl | rfl <;> simp
    simp only [wt,hc0,hv,mul_zero,zero_add] at hw
    omega
  by_cases h1 : i=e*d
  · subst i
    have hc1 : (A*B).coeff (e*d) = -1 := by simp [hc,hn.ne']
    have ha : padicValInt p (-1) = 0 := by change padicValNat p (-1:ℤ).natAbs = 0; simp
    rw [wt,hc1,ha] at hw
    exact hk (by nlinarith only [hw])
  by_cases h2 : i=e*d+1
  · subst i
    have hc2 : (A*B).coeff (e*d+1) = 1 := by simp [hc]
    rw [wt,hc2,padicValInt.one] at hw
    exact hkh (by nlinarith only [hw])
  exact hi (by simp [hc,h0,h1,h2])

lemma packet_product (he : h < e) (hh : 0 < h) (hd : 0 < d) (hs : s=1 ∨ s= -1)
    (hxy : x+y=e*(h*d)) (hx : Lower p e h x A) (hy : Lower p e h y B)
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    X^e ∣ packet p e h x A * packet p e h y B -
      (C (-X^(e*d) - C (s:ZMod p)) + C (X^(e*d+1)) * X^h) := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,coeff_packet_mul hx hy hk,hxy,coeff_add,coeff_C,coeff_C_mul_X_pow,sub_eq_zero]
  by_cases h0 : k=0
  · subst k
    rw [if_pos rfl,if_neg hh.ne,add_zero,add_zero]
    exact (trinomial hs (hh.trans he) hh hd hab).2.1
  rw [if_neg h0,zero_add]
  by_cases h1 : k=h
  · subst k
    rw [if_pos rfl]
    exact trinomial_upper he hh hd hab
  rw [if_neg h1]
  exact form_only_two hh hs (hh.trans he) hd hab h0 h1

#print axioms packet_product
end Trinomial.LocalBlock8
