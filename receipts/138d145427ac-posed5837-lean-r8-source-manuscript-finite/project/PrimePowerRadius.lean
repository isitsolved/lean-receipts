import FullLift
import NormControl
import LiftWindow
import Mathlib.Data.Nat.Factorization.Basic
import EnergyApplication

noncomputable section
open Polynomial
namespace Trinomial
open Cubic BinEnergy Lifting

set_option maxHeartbeats 2000000

theorem first_small {d e p h j : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h) (hq : e < p^h)
    {A B : ℤ[X]} (ha : A.Monic) (hf : poly d e (p^h) = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hj : 0 < j)
    (hl : ∀ i < j, (diff A).coeff i = 0) (hn : ¬ (p:ℤ) ∣ (diff A).coeff j) :
    ((poly d e (p^h)).coeff j).natAbs ≤ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hjd : j ≤ d
  · exact early_small hd hj hjd
  by_cases hpE : p ∣ e
  · by_cases hpD : p ∣ d
    · have hdv : A ∣ X * (X^d+1)^e - C ((p:ℤ)^h) := by
        exact ⟨B,by simpa only [poly,Nat.cast_pow] using hf⟩
      obtain ⟨R,_,hR⟩ := lattice_power he hh hc A ha hu hdv
      have hpj := diff_sparse ha hR (a:=1) (by simpa using hpE) hn
      rw [pow_one] at hpj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have hdk : ¬ d ∣ k := by
        intro hv
        exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_trans hpD hv)).mp hpj)
      rw [coeff_succ _ _ _ _ hd,if_neg hdk]
      simp
    let a := e.factorization p
    have ha0 : p^a ∣ e := (hp.pow_dvd_iff_le_factorization (by omega : e ≠ 0)).mpr le_rfl
    have ha1 : ¬ p^(a+1) ∣ e := by
      rw [hp.pow_dvd_iff_le_factorization (by omega : e ≠ 0)]
      exact Nat.not_succ_le_self a
    have haH : a < h := by
      by_contra! hle
      exact hq.not_ge ((Nat.pow_le_pow_right hp.pos hle).trans (Nat.le_of_dvd (by omega) ha0))
    obtain ⟨P,hP,hdeg,hA,hL⟩ := full_lift hd he hh hc hpD ha0 haH ha hf hu
    obtain ⟨heq,h0⟩ := norm_base (by omega) ha hP hA hu
    have low := low_vanish (d:=d) heq hL hu (fun i hi => hl i (by omega))
    have lw := lift_window ha0 ha1 (normalized_zero hP) h0 low
    exact False.elim (hn (norm_control ha hP hdeg hA hu lw))
  · obtain ⟨i,hi,hi'⟩ := lattice_window hd he hh hc hpE ha hf hu ⟨j,hn⟩
    rw [hl i (by omega)] at hi'
    exact False.elim (hi' (dvd_zero _))

/-- Uniform in the reduced exponent, the prime, and the prime-power height. -/
theorem irreducible_radius {d e p h : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h)
    (hq : energyRadius e + 1 < p^h) :
    Irreducible (X * (X^d+1)^e - C ((p:ℚ)^h) : ℚ[X]) := by
  by_contra hn
  obtain ⟨A,B,ha,hb,hf,hu,hne⟩ := asymmetric_factor hd hp hh he hc hn
  obtain ⟨j,hj,hj',hl,hc',hb'⟩ := reduced_bound hd ha hb hf hu hne
  change p^h * ((diff A).coeff j).natAbs ≤ _ + energyRadius e at hb'
  have hmax := coeff_radius (e:=e) (q:=p^h) hd hj hj'
  have hc1 : ((diff A).coeff j).natAbs = 1 := by
    by_contra! hu'
    have ht := Nat.mul_le_mul_left (p^h) (show 2 ≤ ((diff A).coeff j).natAbs by omega)
    omega
  have hnc : ¬(p:ℤ) ∣ (diff A).coeff j := by
    intro hv
    have hp1 : (p:ℤ) ∣ 1 := by
      rcases (show (diff A).coeff j = 1 ∨ (diff A).coeff j = -1 by omega) with eq|eq
      · rwa [eq] at hv
      · simpa [eq] using hv
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
  have hrad := coeff_radius (d:=1) (e:=e) (q:=p) (j:=2) (by decide) (by decide) (by omega)
  have ec := coeff_step 1 e p 1 (by decide)
  norm_num at ec
  rw [ec] at hrad
  have hlow := first_small hd hp hh he hc (by omega) ha hf hu hj hl hnc
  rw [hc1,mul_one] at hb'
  omega

#print axioms first_small
#print axioms irreducible_radius
end Trinomial
