import RowRecurrence8
import LocalBlock8Newton
import RowTrace8

/-! Integer reciprocal sums on the entire interval 0 < n < e.
The rational denominator argument for k*n < N is not required. -/
noncomputable section
open Polynomial Finset Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {Q e u v n : ℕ} {A B : ℤ[X]} {s : ℤ}

lemma front_dvd (he : 0 < e) (hu : 0 < u) (hd : A.natDegree = e*u)
    (hA : regular Q e u A) (hn : 0 < n) :
    (Q:ℤ) ∣ A.coeff (A.natDegree-n) := by
  apply dvd_trans _ (hA.2 _)
  apply dvd_pow_self
  have hpos : 0 < A.natDegree := hd.symm ▸ Nat.mul_pos he hu
  have hlt : (A.natDegree-n)/e < u := (Nat.div_lt_iff_lt_mul he).mpr (by
    rw [mul_comm,← hd];omega)
  omega

theorem power_dvd (he : 0 < e) (hu : 0 < u) (ha : A.Monic) (hd : A.natDegree = e*u)
    (hA : regular Q e u A) (hn : 0 < n) (hl : n ≤ A.natDegree) : (Q:ℤ) ∣ sint A n := by
  have h := powerTrace_newton ha hn hl
  simp only [sint_eq ha] at h
  have hh : (n:ℤ) * A.coeff (A.natDegree-n) +
      ∑ i ∈ range n, A.coeff (A.natDegree-i)*sint A (n-i) = 0 := by
    apply Int.cast_injective (α:=ℂ);push_cast;exact h
  rw [← sum_erase_add _ _ (mem_range.mpr hn),tsub_zero,tsub_zero,ha.coeff_natDegree,one_mul,
      ← add_assoc] at hh
  rw [eq_neg_of_add_eq_zero_right hh,dvd_neg]
  refine dvd_add (dvd_mul_of_dvd_right (front_dvd he hu hd hA hn) _) (Finset.dvd_sum ?_)
  intro i hi
  exact dvd_mul_of_dvd_left (front_dvd he hu hd hA
    (Nat.pos_of_ne_zero (mem_erase.mp hi).1)) _

lemma scaled_newton (hQ : 0 < Q) (hu : 0 < u) (ha : A.Monic) (hd : A.natDegree = e*u)
    (hA : regular Q e u A) (h0 : A.coeff 0 ≠ 0) (hn : 0 < n) (hl : n < e) :
    (n:ℂ)*(scaledCoeff Q e u A n:ℂ) +
    ∑ i ∈ range n, (scaledCoeff Q e u A i:ℂ)*inverseTrace (cpoly A).roots (n-i) = 0 := by
  have hdeg : n ≤ A.natDegree := by rw [hd]; exact hl.le.trans (Nat.le_mul_of_pos_right _ hu)
  have ht := inverseTrace_newton ha h0 hn hdeg
  have heq (i : ℕ) (hi : i < e) :
      (A.coeff i:ℂ) = (Q:ℂ)^u * (scaledCoeff Q e u A i:ℂ) := by
    rw [scaled_eq hA i,Nat.div_eq_of_lt hi,tsub_zero,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  apply mul_left_cancel₀ (pow_ne_zero u (by exact_mod_cast hQ.ne' : (Q:ℂ) ≠ 0))
  rw [mul_zero,← ht,mul_add,mul_sum,heq n hl,mul_left_comm ((Q:ℂ)^u) (n:ℂ)]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [heq i ((mem_range.mp hi).trans hl),mul_assoc]

lemma scaled_const (hQ : 0 < Q) (h0 : (A.coeff 0).natAbs = Q^u) (e : ℕ) :
    scaledCoeff Q e u A 0 = 1 ∨ scaledCoeff Q e u A 0 = -1 := by
  rw [scaledCoeff,Nat.zero_div,tsub_zero]
  have hn : (Q:ℤ)^u ≠ 0 := by positivity
  rcases constant_sign h0 with h|h
  · left;rw [h,Nat.cast_pow,Int.ediv_self hn]
  · right;rw [h,Nat.cast_pow,show -((Q:ℤ)^u) = -1*(Q:ℤ)^u by ring,Int.mul_ediv_cancel _ hn]

lemma scaled_int (c : ℕ → ℤ) (T : ℕ → ℂ)
    (hc : c 0 = 1 ∨ c 0 = -1)
    (h : ∀ j, 0 < j → j < e →
      (j:ℂ)*(c j:ℂ) + ∑ i ∈ range j, (c i:ℂ)*T (j-i) = 0)
    (hn : 0 < n) (hl : n < e) : ∃ t : ℤ, T n = (t:ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := h n hn hl
    rw [← sum_erase_add _ _ (mem_range.mpr hn),tsub_zero,← add_assoc] at hh
    have hex : ∀ i ∈ (range n).erase 0, ∃ t : ℤ, T (n-i) = (t:ℂ) := by
      intro i hi
      obtain ⟨hi0,hi1⟩ := mem_erase.mp hi
      have := mem_range.mp hi1
      exact ih _ (by omega) (by omega) (by omega)
    choose! t ht using hex
    let z : ℤ := n*c n + ∑ i ∈ (range n).erase 0, c i*t i
    have heq : (z:ℂ) + (c 0:ℂ)*T n = 0 := by
      unfold z
      push_cast
      rw [sum_congr rfl (fun i hi => congrArg (fun x : ℂ => (c i:ℂ)*x) (ht i hi).symm)]
      exact hh
    rcases hc with h1|h1
    · refine ⟨-z,?_⟩
      rw [h1,Int.cast_one,one_mul] at heq
      rw [Int.cast_neg];exact eq_neg_of_add_eq_zero_right heq
    · refine ⟨z,?_⟩
      rw [h1,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at heq
      exact (sub_eq_zero.mp heq).symm

theorem inverse_scaled (hQ : 0 < Q) (hu : 0 < u) (ha : A.Monic)
    (hd : A.natDegree = e*u) (hA : regular Q e u A)
    (h0 : (A.coeff 0).natAbs = Q^u) (hn : 0 < n) (hl : n < e) :
    inverseTrace (cpoly A).roots n = (tint A n:ℂ) := by
  have hne : A.coeff 0 ≠ 0 := by
    intro h;rw [h,Int.natAbs_zero] at h0;exact (pow_pos hQ u).ne' h0.symm
  have hh := scaled_int _ _ (scaled_const hQ h0 e)
    (fun _ hj hj' => scaled_newton hQ hu ha hd hA hne hj hj') hn hl
  rw [tint,dif_pos hh]
  exact hh.choose_spec

#print axioms power_dvd
#print axioms inverse_scaled
end Trinomial.FiniteApplication
