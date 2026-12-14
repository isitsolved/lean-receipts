import NormalizeLift
import LatticePower
import DiffSparse
import EnergyCriterion

noncomputable section
open Polynomial
namespace Trinomial.Lifting
open Cubic BinEnergy

lemma norm_base {p e : ℕ} [Fact p.Prime] {A P : ℤ[X]}
    (hepos : 0 < e) (ha : A.Monic) (hp : P.Monic) (hA : A.map (red p) = (P.map (red p))^e)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    A.natDegree = (P^e).natDegree ∧ ¬(p:ℤ) ∣ P.coeff 0 := by
  have h : A.map (red p) = (P^e).map (red p) := by rwa [Polynomial.map_pow]
  constructor
  · rw [← ha.natDegree_map (red p),h,(hp.pow e).natDegree_map]
  · intro hit
    have hz : red p (P.coeff 0) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hit
    have he := congrArg (fun Q : (ZMod p)[X] => Q.coeff 0) hA
    simp only [coeff_map] at he
    rw [coeff_zero_eq_eval_zero (p := (P.map (red p))^e),eval_pow,← coeff_zero_eq_eval_zero,coeff_map,hz] at he
    rw [zero_pow hepos.ne'] at he
    rcases hu with u|u <;> simp [u] at he

lemma norm_control {p e d j : ℕ} [Fact p.Prime] {A P : ℤ[X]}
    (ha : A.Monic) (hp : P.Monic) (hpd : P.natDegree ≤ d)
    (hA : A.map (red p) = (P.map (red p))^e)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hl : ∀ i ≤ d, (p:ℤ) ∣ (normalized P-P).coeff i) :
    (p:ℤ) ∣ (diff A).coeff j := by
  have hred : (normalized P).map (red p) = P.map (red p) := by
    rw [← sub_eq_zero,← Polynomial.map_sub]
    ext i
    rw [coeff_map,Polynomial.coeff_zero]
    by_cases hi : i ≤ d
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hl i hi)
    · have hlt := lt_of_le_of_lt
        (natDegree_sub_le (normalized P) P) (lt_of_le_of_lt
          (max_le (normalized_degree P) le_rfl) (lt_of_le_of_lt hpd (lt_of_not_ge hi)))
      rw [coeff_eq_zero_of_natDegree_lt hlt,map_zero]
  have hh : (normalized A).map (red p) = A.map (red p) := by
    have ee : A.map (red p) = (P^e).map (red p) := by rwa [Polynomial.map_pow]
    have h0 : red p (A.coeff 0) = red p ((P^e).coeff 0) := by
      rw [← coeff_map,← coeff_map,ee]
    calc
      (normalized A).map (red p) = (normalized (P^e)).map (red p) := by
        rw [normalized,normalized,Polynomial.map_mul,Polynomial.map_mul,
            map_C,map_C,h0,reverse,reverse,← reflect_map,← reflect_map,
            ← ha.natDegree_map (red p),ee,(hp.pow e).natDegree_map]
      _ = A.map (red p) := by rw [normalized_power,Polynomial.map_pow,hred,hA]
  have hc : C (A.coeff 0)*diff A = normalized A - A := by
    rw [diff,mul_sub,← mul_assoc]
    have hs : C (A.coeff 0)*C (A.coeff 0) = (1:ℤ[X]) := by rcases hu with u|u <;> simp [u]
    rw [hs,one_mul,normalized]
  have hz : (C (A.coeff 0)*diff A).map (red p) = 0 := by rw [hc,Polynomial.map_sub,hh,sub_self]
  have hD := (C_dvd_iff_dvd_coeff _ _).mp (ker_red hz) j
  rw [coeff_C_mul] at hD
  rcases hu with u|u <;> simpa [u] using hD

#print axioms norm_control
end Trinomial.Lifting
