import LocalBlock8Trunc
import LocalBlock8Second
import Mathlib.FieldTheory.Finite.Basic

/-! The binomial initial form is generally inseparable when p divides d.
Nevertheless the first two nonzero layers suffice to prove that the two
initial factors are coprime when p does not divide h. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8
variable {p e h d m a : ℕ} {s : ℤ} {A B F : ℤ[X]} [hp : Fact p.Prime]

lemma initial_multiplicity {q : (ZMod p)[X]} {c : ZMod p}
    (hq : Prime q) (hc : c ≠ 0) (hm : 0 < m) (hpm : ¬p ∣ m)
    (hd : q ∣ -(X^(p^a*m) - C c)) :
    multiplicity q (-(X^(p^a*m) - C c)) = p^a := by
  have hpow : -(X^(p^a*m) - C c) = (-(X^m - C c))^(p^a) := by
    rw [neg_sub, neg_sub, sub_pow_char_pow, ← C_pow, ZMod.pow_card_pow,
      ← pow_mul, mul_comm m (p^a)]
  rw [hpow] at hd ⊢
  have hdiv := hq.dvd_of_dvd_pow hd
  have hn : -(X^m - C c) ≠ 0 := neg_ne_zero.mpr (X_pow_sub_C_ne_zero hm c)
  have hsf := (separable_X_pow_sub_C c
    (show (m:ZMod p) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp hpm) hc).squarefree
  have heq : multiplicity q (-(X^m - C c)) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · simpa using hdiv
    intro hbad
    rw [dvd_neg, pow_two] at hbad
    exact hq.not_isUnit (hsf q hbad)
  rw [FiniteMultiplicity.multiplicity_pow hq (FiniteMultiplicity.of_prime_left hq hn),
    heq, mul_one]

lemma coprime_from_two_layers {U V : ℕ → (ZMod p)[X]} {c : ZMod p} {N : ℕ}
    (hc : c ≠ 0) (hN : 0 < N) (hh : 0 < h) (hph : ¬ p ∣ h)
    (h0 : U 0 * V 0 = -(X^N - C c))
    (hgap : ∀ k, 0 < k → k < h → ∑ a ∈ antidiagonal k, U a.1 * V a.2 = 0)
    (hend : ∑ a ∈ antidiagonal h, U a.1 * V a.2 = X^(N+1)) :
    IsCoprime (U 0) (V 0) := by
  have hn : U 0 * V 0 ≠ 0 := by rw [h0]; exact neg_ne_zero.mpr (X_pow_sub_C_ne_zero hN c)
  apply isCoprime_of_dvd _ _ (fun hz => (mul_ne_zero_iff.mp hn).1 hz.1)
  intro z hz hz0 hza hzb
  obtain ⟨q,hqi,hqz⟩ := WfDvdMonoid.exists_irreducible_factor hz hz0
  have hq := hqi.prime
  have ha := hqz.trans hza
  have hb := hqz.trans hzb
  have hdiv : q ∣ -(X^N - C c) := h0 ▸ dvd_mul_of_dvd_left ha (V 0)
  have hnd : ¬ q ∣ ∑ a ∈ antidiagonal h, U a.1 * V a.2 := by
    rw [hend]
    intro hd
    have hx : q ∣ X^N := dvd_pow (hq.dvd_of_dvd_pow hd) hN.ne'
    have hC : q ∣ C c := by
      simpa using dvd_sub hx (dvd_neg.mp hdiv)
    exact hq.not_isUnit (isUnit_of_dvd_unit hC ((isUnit_iff_ne_zero.mpr hc).map C))
  obtain ⟨a,m,hpm,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.out.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hzero => hpm (hzero ▸ dvd_zero _))
  have hmul : multiplicity q (U 0 * V 0) = p^a := by
    rw [h0, heq]
    rw [heq] at hdiv
    exact initial_multiplicity hq hc hm hpm hdiv
  exact no_common_prime hq hh (pow_pos hp.out.pos a)
    ((hp.out.coprime_iff_not_dvd.mpr hph).pow_left a) hn hmul hgap hnd ha hb

lemma trinomial_upper (he : h < e) (hh : 0 < h) (_hd : 0 < d)
    (hf : F = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    form p e h (e*(h*d)+h) F = X^(e*d+1) := by
  have coeff_F (i : ℕ) : F.coeff i =
      (if i = e*d+1 then 1 else 0) - (if i = e*d then 1 else 0) -
        (if i=0 then s*(p:ℤ)^(h*d) else 0) := by
    rw [hf, coeff_sub, coeff_sub, coeff_C, coeff_X_pow, coeff_X_pow]
  ext i
  rw [coeff_form, coeff_X_pow]
  by_cases h2 : i = e*d+1
  · rw [if_pos h2, h2, show F.coeff (e*d+1) = 1 by simp [coeff_F]]
    have hw : wt p e h (e*d+1) 1 = e*(h*d)+h := by
      rw [wt, padicValInt.one]
      ring
    simp [part, hw, digit]
  rw [if_neg h2]
  by_cases hs : i = 0 ∨ i = e*d
  · by_contra hne
    have ht := (part_ne_iff.mp hne).2
    unfold wt at ht
    have hx : e ∣ h*i := by
      rcases hs with rfl | rfl
      · simp
      · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hv := dvd_add hx (dvd_mul_right e (padicValInt p (F.coeff i)))
    rw [ht] at hv
    have hdv := (Nat.dvd_add_right (dvd_mul_right e (h*d))).mp hv
    exact (not_le.mpr he) (Nat.le_of_dvd hh hdv)
  push Not at hs
  simp [coeff_F, hs.1, hs.2, h2]

lemma coprime_initial {x y : ℕ} (hs : s=1 ∨ s= -1) (he : h < e) (hh : 0 < h)
    (hd : 0 < d) (hph : ¬p ∣ h) (hxy : x+y=e*(h*d))
    (hx : Lower p e h x A) (hy : Lower p e h y B)
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    IsCoprime (form p e h x A) (form p e h y B) := by
  let U := fun k => form p e h (x+k) A
  let V := fun k => form p e h (y+k) B
  obtain ⟨_,hf,hg⟩ := trinomial hs (hh.trans he) hh hd hab
  have hsz : -(s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  apply coprime_from_two_layers (U := U) (V := V) hsz (Nat.mul_pos (hh.trans he) hd) hh hph
  · rw [← hxy, form_mul (hh.trans he) hx hy] at hf
    change form p e h x A * form p e h y B = _
    rw [hf, map_neg]
    ring
  · intro k hk hkh
    have hbad : ¬Good e h k := by
      rintro ⟨i,j,rfl⟩
      by_cases hi : i = 0
      · rw [hi, mul_zero, zero_add] at hk hkh
        have := Nat.le_of_dvd hk (dvd_mul_right e j)
        omega
      have hi' := Nat.mul_le_mul_left h (Nat.pos_of_ne_zero hi)
      omega
    unfold U V
    rw [← form_mul_low (hkh.trans he) hx hy, hxy, hg _ hbad]
  · unfold U V
    rw [← form_mul_low he hx hy, hxy, trinomial_upper he hh hd hab]

#print axioms coprime_initial
end Trinomial.LocalBlock8
