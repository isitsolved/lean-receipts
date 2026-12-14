import Asymmetric
import BinomialBound
import PowerFirst

noncomputable section
open Polynomial Finset
namespace Trinomial
open Cubic BinEnergy

/-- Two integer thresholds. No floating point evaluation enters the proof. -/
def energyRadius (e : ℕ) := Nat.sqrt (Nat.choose (2*e) e)
def energyLimit (e : ℕ) := Nat.choose e (e/2) + energyRadius e

theorem irreducible_energy {d e p h : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hcop : Nat.Coprime e h)
    (hq : energyLimit e < p^h) :
    Irreducible (X * (X^d+1)^e - C ((p:ℚ)^h) : ℚ[X]) := by
  by_contra hn
  obtain ⟨A,B,ha,hb,hf,hu,hne⟩ := asymmetric_factor hd hp hh he hcop hn
  exact hq.not_ge (uniform_bound hd ha hb hf hu hne)

lemma coeff_radius {d e q j : ℕ} (hd : 0 < d) (hj : 0 < j) (hjn : j ≤ d*e+1) :
    ((poly d e q).coeff j).natAbs ≤ energyRadius e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hm : k ∈ range (d*e+1) := mem_range.mpr (by omega)
  have he := single_le_sum (f:=fun i => (poly d e q).coeff (i+1)^2)
    (fun i _ => sq_nonneg _) hm
  rw [energy_pos _ _ _ hd] at he
  rw [energyRadius,Nat.le_sqrt]
  have hq := sq_nonneg ((poly d e q).coeff (k+1))
  have hp : ((poly d e q).coeff (k+1)^2).natAbs ≤ Nat.choose (2*e) e := by omega
  simpa only [pow_two,Int.natAbs_mul] using hp

lemma early_small {d e q j : ℕ} (hd : 0 < d) (hj : 0 < j) (hjd : j ≤ d) :
    ((poly d e q).coeff j).natAbs ≤ 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [coeff_succ _ _ _ _ hd,Nat.div_eq_of_lt (by omega)]
  split_ifs <;> simp

/-- The prime case. Reduction modulo p places the first change within the
first d coefficients, where the unflipped coefficient is at most one. -/
theorem irreducible_prime_energy {d e p : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (he : 3 ≤ e) (hq : energyRadius e + 1 < p) :
    Irreducible (X * (X^d+1)^e - C (p:ℚ) : ℚ[X]) := by
  by_contra hn
  have hn' : ¬ Irreducible (X * (X^d+1)^e - C ((p:ℚ)^1) : ℚ[X]) := by simpa using hn
  obtain ⟨A,B,ha,hb,hf,hu,hne⟩ := asymmetric_factor hd hp (by decide : 0 < 1) he
    (Nat.coprime_one_right _) hn'
  rw [pow_one] at hf
  obtain ⟨j,hj,hj',hl,hc,hb'⟩ := reduced_bound hd ha hb hf hu hne
  change p * ((diff A).coeff j).natAbs ≤ _ + energyRadius e at hb'
  have hmax := coeff_radius (e:=e) (q:=p) hd hj hj'
  have hc1 : ((diff A).coeff j).natAbs = 1 := by
    by_contra! h
    have ht := Nat.mul_le_mul_left p (show 2 ≤ ((diff A).coeff j).natAbs by omega)
    omega
  have hnc : ¬(p:ℤ) ∣ (diff A).coeff j := by
    intro hv
    have hp1 : (p:ℤ) ∣ 1 := by
      rcases (show (diff A).coeff j = 1 ∨ (diff A).coeff j = -1 by omega) with eq|eq
      · rwa [eq] at hv
      · simpa [eq] using hv
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
  have hpe : ¬p ∣ e := by
    have hrad := coeff_radius (d:=1) (e:=e) (q:=p) (j:=2) (by decide) (by decide) (by omega)
    have ec := coeff_step 1 e p 1 (by decide)
    norm_num at ec
    rw [ec] at hrad
    intro hv
    have := Nat.le_of_dvd (by omega : 0 < e) hv
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi,hi'⟩ := Lifting.power_first (p:=p) (e:=e) hd (by omega) hpe hf ha hu ⟨j,hnc⟩
  have hjd : j ≤ d := by
    by_contra! h
    rw [hl i (by omega)] at hi'
    exact hi' (dvd_zero _)
  have hlow := early_small (e:=e) (q:=p) hd hj hjd
  rw [hc1,mul_one] at hb'
  omega

#print axioms irreducible_energy
#print axioms irreducible_prime_energy
end Trinomial
