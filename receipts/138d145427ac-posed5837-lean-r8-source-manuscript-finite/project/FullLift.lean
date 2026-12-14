import SplitBase
import RaiseLift
import UniqueLift
import LatticePower

/-!
# Lifting the full powers of both complementary factors

Write H = X^d + 1. The lattice argument supplies the full e-fold
multiplicities modulo p. For p ∤ d the two factors are then coprime,
and uniqueness lifts them to precision p^(a+1) whenever p^a ∣ e
and a < h.
-/

noncomputable section
open Polynomial
namespace Trinomial.Lifting

theorem full_lift_pair {d e p h a : ℕ} [Fact p.Prime] (hd : 0 < d) (he : 3 ≤ e)
    (hh : 0 < h) (hc : Nat.Coprime e h) (hpd : ¬ p ∣ d) (hea : p^a ∣ e) (haH : a < h)
    {A B : ℤ[X]} (ha : A.Monic) (hf : Trinomial.BinEnergy.poly d e (p^h) = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    ∃ P Q : ℤ[X], P.Monic ∧ Q.Monic ∧ P.natDegree ≤ d ∧
      (P*Q).map (red p) = X^d+1 ∧ A.map (red p) = (P.map (red p))^e ∧
      B.map (red p) = X*(Q.map (red p))^e ∧
      C ((p:ℤ)^(a+1)) ∣ A-P^e ∧ C ((p:ℤ)^(a+1)) ∣ B-X*Q^e := by
  have hF : X * (X^d+1)^e - C ((p:ℤ)^h) = A*B := by
    simpa only [BinEnergy.poly,Nat.cast_pow] using hf
  obtain ⟨R,hr,hR⟩ := lattice_power (d:=d) he hh hc A ha hu ⟨B,hF⟩
  have hAB : A.map (red p) * B.map (red p) = X * (X^d+1)^e := by
    rw [← Polynomial.map_mul,← hF,Polynomial.map_sub,Polynomial.map_mul,map_X,
      Polynomial.map_pow,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,
      map_C,map_pow,red_p,zero_pow hh.ne',C_0,sub_zero]
  have ha0 : (A.map (red p)).coeff 0 ≠ 0 := by
    rw [coeff_map]
    rcases hu with h|h <;> simp [h]
  obtain ⟨hcAB,S,hRS,hS⟩ := split_base hd (by omega) hpd hr hR hAB ha0
  have hsm : S.Monic := by
    apply hr.of_mul_monic_left
    rw [← hRS]
    simpa using monic_X_pow_add_C (1 : ZMod p) hd.ne'
  obtain ⟨P,hP,hPr⟩ := lift_monic hr
  obtain ⟨Q,hQ,hQs⟩ := lift_monic hsm
  have hdeg : P.natDegree ≤ d := by
    rw [← hP.natDegree_map (red p),hPr]
    have hdiv : R ∣ X^d+C 1 := ⟨S,by rw [C_1,hRS]⟩
    have t := natDegree_le_of_dvd hdiv (monic_X_pow_add_C 1 hd.ne').ne_zero
    rwa [natDegree_X_pow_add_C] at t
  have hPQ : (P*Q).map (red p) = X^d+1 := by rw [Polynomial.map_mul,hPr,hQs,hRS]
  have hpow : C ((p:ℤ)^(a+1)) ∣ (X^d+1)^e - (P*Q)^e := by
    apply raise_lift_mod hea
    change (X^d+1 : ℤ[X]).map (red p) = (P*Q).map (red p)
    rw [hPQ,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]
  have hph : C ((p:ℤ)^(a+1)) ∣ (C ((p:ℤ)^h) : ℤ[X]) :=
    map_dvd C (pow_dvd_pow (p:ℤ) haH)
  have hprod : C ((p:ℤ)^(a+1)) ∣ A*B - P^e*(X*Q^e) := by
    rw [← hF]
    convert dvd_sub (dvd_mul_of_dvd_right hpow X) hph using 1
    rw [mul_pow]
    ring
  have hap : A.map (red p) = (P^e).map (red p) := by rw [Polynomial.map_pow,hPr,hR]
  have hbq : B.map (red p) = (X*Q^e).map (red p) := by
    rw [Polynomial.map_mul,map_X,Polynomial.map_pow,hQs,hS]
  exact ⟨P,Q,hP,hQ,hdeg,hPQ,by rw [hPr,hR],by rw [hQs,hS],
    unique_factor_lift_pair ha (hP.pow e) hap hbq hcAB hprod⟩

theorem full_lift {d e p h a : ℕ} [Fact p.Prime] (hd : 0 < d) (he : 3 ≤ e)
    (hh : 0 < h) (hc : Nat.Coprime e h) (hpd : ¬ p ∣ d) (hea : p^a ∣ e) (haH : a < h)
    {A B : ℤ[X]} (ha : A.Monic) (hf : Trinomial.BinEnergy.poly d e (p^h) = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree ≤ d ∧ A.map (red p) = (P.map (red p))^e ∧
      C ((p:ℤ)^(a+1)) ∣ A-P^e := by
  obtain ⟨P,_,hm,_,hdeg,_,hR,_,hdiv,_⟩ := full_lift_pair hd he hh hc hpd hea haH ha hf hu
  exact ⟨P,hm,hdeg,hR,hdiv⟩

#print axioms full_lift_pair
#print axioms full_lift
end Trinomial.Lifting
