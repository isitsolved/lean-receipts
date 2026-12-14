import RowTrinomial8
import TraceWindow

/-! A congruence for the actual first Newton sums from the first two
rows. No local field, series expansion or label sum occurs in the input. -/
noncomputable section
open Polynomial Finset Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {e Q u v p N k : ℕ} {s : ℤ} {A B : ℤ[X]}

lemma sint_one (ha : A.Monic) (hd : 0 < A.natDegree) :
    sint A 1 = -A.coeff (A.natDegree-1) := by
  have h := sint_eq ha 1
  simp [powerTrace] at h
  have ht := (IsAlgClosed.splits (cpoly A)).nextCoeff_eq_neg_sum_roots_of_monic
    (ha.map (Int.castRingHom ℂ))
  have hh : (cpoly A).natDegree = A.natDegree := ha.natDegree_map _
  rw [h,nextCoeff_of_natDegree_pos (by rw [hh];exact hd),hh,cpoly,coeff_map] at ht
  change (A.coeff (A.natDegree-1):ℂ) = -(sint A 1:ℂ) at ht
  have h' : A.coeff (A.natDegree-1) = -sint A 1 := by exact_mod_cast ht
  rw [h',neg_neg]

lemma sint_dvd_one (he : 0 < e) (hu : 0 < u) (ha : A.Monic)
    (hd : A.natDegree = e*u) (hA : regular Q e u A) :
    (Q:ℤ) ∣ sint A 1 := by
  have hpos : 0 < A.natDegree := hd.symm ▸ Nat.mul_pos he hu
  rw [sint_one ha hpos,dvd_neg]
  apply dvd_trans _ (hA.2 _)
  apply dvd_pow_self
  have hlt : (A.natDegree-1)/e < u := (Nat.div_lt_iff_lt_mul he).mpr (by
    rw [mul_comm,← hd];omega)
  omega

lemma sign_isUnit (Q : ℕ) (hs : s = 1 ∨ s = -1) : IsUnit (s:ZMod Q) := by
  rcases hs with rfl|rfl <;> simp

lemma constant_sign {a : ℤ} {q : ℕ} (h : a.natAbs = q) :
    a = (q:ℤ) ∨ a = -(q:ℤ) := by omega

theorem first_congruences (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hQ : 1 < Q) (he : 1 < e) (hu : 0 < u)
    (hA : regular Q e u A) (hB : regular Q e v B) (hd : A.natDegree = e*u)
    (h0 : (A.coeff 0).natAbs = Q^u)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v))) :
    (Q:ℤ) ∣ sint A 1 ∧ (Q:ℤ) ∣ ((u+v:ℕ):ℤ)*dint A 1-u := by
  let _ : Fact (1 < Q) := ⟨hQ⟩
  have he0 : 0 < e := by omega
  have hQ0 : 0 < Q := by omega
  have hs := sint_dvd_one he0 hu ha.monic hd hA
  refine ⟨hs,?_⟩
  obtain ⟨hm,hdm⟩ := row_top he0 hA ha.monic hd
  obtain ⟨hf0,hf1⟩ := product_pair hQ0 he (by omega) hA hB hf
  have hx := row_constant (by omega : 0 < u+v) (sign_isUnit Q hr.2.1) hm hdm
    (row_short he0 hA hd (by decide : 0 < 1)) hf0 hf1
  rw [row_coeff he0 hA,row_coeff he0 hA,mul_zero,zero_add,zero_add,
    scaledCoeff,scaledCoeff,Nat.div_eq_of_lt he,Nat.zero_div,tsub_zero] at hx
  have hne : A.coeff 0 ≠ 0 := by
    intro h;rw [h,Int.natAbs_zero] at h0; exact (pow_pos hQ0 u).ne' h0.symm
  have ht := tint_eq hr ha (n:=1) (by simpa using (box hr).1)
  rw [first_inverse_formula ha.monic hne,← neg_div] at ht
  have ht' := (div_eq_iff (by exact_mod_cast hne : (A.coeff 0:ℂ) ≠ 0)).mp ht
  have hb : -(A.coeff 1) = tint A 1 * A.coeff 0 := by exact_mod_cast ht'
  have hb' : A.coeff 1 = (-tint A 1) * A.coeff 0 := by rw [neg_mul,← hb,neg_neg]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp
  rw [dint,Int.cast_sub,Int.cast_mul,Int.cast_sub,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hs,Int.cast_natCast,Int.cast_natCast,zero_sub]
  rw [hb'] at hx
  have hnn : (Q:ℤ)^u ≠ 0 := by positivity
  rcases constant_sign h0 with hh|hh
  · rw [hh,Nat.cast_pow,Int.mul_ediv_cancel _ hnn,Int.ediv_self hnn,
      Int.cast_one,mul_one,Int.cast_neg] at hx
    exact sub_eq_zero.mpr hx
  · rw [hh,Nat.cast_pow,mul_neg,← neg_mul,neg_neg,Int.mul_ediv_cancel _ hnn,
      show -((Q:ℤ)^u) = -1*(Q:ℤ)^u by ring,Int.mul_ediv_cancel _ hnn,
      Int.cast_neg,Int.cast_one] at hx
    linear_combination -hx

#print axioms first_congruences
end Trinomial.FiniteApplication
