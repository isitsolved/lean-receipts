import RowNewton8
import RowSelection8

/-! Section 3 and (6) for a selected integral pair. -/
noncomputable section
open Polynomial Finset Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {Q p N k d e h u v n : ℕ} {A B : ℤ[X]} {s : ℤ}

lemma reduce_recursion {R : Type*} [CommRing R] {c T : ℕ → R} {a b : R}
    (hc : IsUnit (c 0))
    (he : ∀ j, 0 < j → j < e → (j:R)*c j + ∑ i ∈ range j, c i*T (j-i) = 0)
    (hd : ∀ j, j < e → a*((j:R)*c j) = b*∑ i ∈ range j, c i)
    (hn : 0 < n) (hl : n < e) : a*T n + b = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs : ∑ i ∈ range n, c i*(a*T (n-i)+b) = 0 := by
      simp only [mul_add,mul_left_comm (c _) a,sum_add_distrib,← mul_sum,← sum_mul]
      rw [eq_neg_of_add_eq_zero_right (he n hn hl),mul_neg,hd n hl,mul_comm b,neg_add_cancel]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn) (by
      intro i hi hi0
      have := mem_range.mp hi
      rw [ih (n-i) (by omega) (by omega) (by omega),mul_zero]),tsub_zero] at hs
    exact hc.mul_right_inj.mp (hs.trans (mul_zero _).symm)

theorem inverse_congruence (hQ : 1 < Q) (he : 1 < e) (hu : 0 < u)
    (hs : s=1 ∨ s= -1) (ha : A.Monic) (hd : A.natDegree = e*u)
    (hA : regular Q e u A) (hB : regular Q e v B) (h0 : (A.coeff 0).natAbs = Q^u)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v)))
    (hn : 0 < n) (hl : n < e) :
    (Q:ℤ) ∣ ((u+v:ℕ):ℤ)*tint A n+u := by
  let _ : Fact (1 < Q) := ⟨hQ⟩
  have hq : 0 < Q := by omega
  have hne : A.coeff 0 ≠ 0 := by
    intro h;rw [h,Int.natAbs_zero] at h0;exact (pow_pos hq u).ne' h0.symm
  let c := scaledCoeff Q e u A
  have hm (j : ℕ) (hj : 0 < j) (hj' : j < e) :
      (j:ℤ)*c j + ∑ i ∈ range j, c i*tint A (j-i) = 0 := by
    apply Int.cast_injective (α:=ℂ)
    push_cast
    have hw := scaled_newton hq hu ha hd hA hne hj hj'
    rw [sum_congr rfl (fun i hi => congrArg (fun x : ℂ => (c i:ℂ)*x)
      (inverse_scaled hq hu ha hd hA h0 (by have := mem_range.mp hi;omega : 0 < j-i)
        (by omega)).symm)]
    exact hw
  have hunit : IsUnit (c 0:ZMod Q) := sign_isUnit Q (scaled_const hq h0 e)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  refine reduce_recursion (c:=fun i => (c i:ZMod Q)) (T:=fun j => (tint A j:ZMod Q))
    hunit ?_ (fun _ hj => coeff_cumulative hq he (by omega) (sign_isUnit Q hs) hA hB ha hd hf hj) hn hl
  intro j hj hj'
  have hh := congrArg (Int.cast : ℤ → ZMod Q) (hm j hj hj')
  push_cast at hh
  exact hh

theorem RowPair.all_congruences (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B d e h u v) (hn : 0 < n) (hl : n < e) :
    inverseTrace (cpoly A).roots n = (tint A n:ℂ) ∧
    (p:ℤ)^h ∣ sint A n ∧ (p:ℤ)^h ∣ (d:ℤ)*dint A n-u := by
  have hQ := f.Q_gt hr
  have hs := power_dvd (by omega) f.first f.left.monic f.degA f.regA hn
    (by rw [f.degA];exact hl.le.trans (Nat.le_mul_of_pos_right _ f.first))
  have ht := inverse_congruence hQ f.above f.first hr.2.1 f.left.monic f.degA f.regA f.regB
    f.constA f.product_eq hn hl
  rw [Nat.cast_pow] at hs
  rw [Nat.cast_pow,← f.count] at ht
  refine ⟨inverse_scaled (by omega) f.first f.left.monic f.degA f.regA f.constA hn hl,hs,?_⟩
  rw [dint,mul_sub,sub_sub]
  exact dvd_sub (dvd_mul_of_dvd_right hs _) ht

theorem tame_integral_traces (hr : (p,s,N,k) ∈ remaining) (ht : ¬p ∣ N.gcd k) :
    ∃ (A : ℤ[X]) (u : ℕ), Side p s N k A ∧ (A.eval 1).natAbs = 1 ∧
      0 < u ∧ u < N.gcd k ∧ A.natDegree = N/N.gcd k*u ∧
      ∀ n, 0 < n → n < N/N.gcd k →
        inverseTrace (cpoly A).roots n = (tint A n:ℂ) ∧
        (p:ℤ)^(k/N.gcd k) ∣ sint A n ∧
        (p:ℤ)^(k/N.gcd k) ∣ (N.gcd k:ℤ)*dint A n-u := by
  obtain ⟨A,B,u,v,f⟩ := tame_pair hr ht
  exact ⟨A,u,f.left,f.unit,f.first,f.count.symm ▸ Nat.lt_add_of_pos_right f.second,
    f.degA,fun _ hn hl => f.all_congruences hr hn hl⟩

#print axioms RowPair.all_congruences
#print axioms tame_integral_traces
end Trinomial.FiniteApplication
