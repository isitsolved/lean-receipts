import Erdos404.Q2ExactClass
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimePositiveMeasure
namespace Erdos404.Restart
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def AbsoluteLevel (p a k : ℕ) :=
  HasFactSumDiv p a k ∧ ¬ HasFactSumDiv p a (k+1)

theorem baseline_hit (p a : ℕ) [Fact p.Prime] : HasFactSumDiv p a (v p a) := by
  refine ⟨∅,by simp,?_⟩
  rw [Finset.sum_empty, add_zero]
  exact pow_padicValNat_dvd

theorem one_more_at_multiple {a j : ℕ} (ha : a < p*j)
    (h : HasFactSumDiv p a (v p (p*j))) :
    HasFactSumDiv p a (v p (p*j)+1) := by
  have reach : ReachableAt p a (p*j) :=
    (finite_witness_truncation p a _ _ pow_padicValNat_dvd).mp h
  have cover : CoversMod (risingTerms (p*j) p (p^1)) (p^1) := by
    rw [pow_one]
    exact single_row_covers_mod_p (dvd_mul_right p j)
  obtain ⟨S,hs,hd⟩ := tao_extra_digits_step ha reach cover
  exact ⟨S,fun n hn => (hs n hn).1,hd⟩

theorem inverse_window {a j t : ℕ}
    (hj : v p (p*j)+t < v p (p*(j+1)))
    (lift : a < p*j → HasFactSumDiv p a (v p (p*j)+t) →
      HasFactSumDiv p a (v p (p*j)+t+1)) :
    AbsoluteLevel p a (v p (p*j)+t) ↔ a/p = j ∧ ExactAt p a t := by
  have eq : a / p = j → v p a = v p (p*j) := by
    intro e
    have r : p*j+a%p = a := by rw [←e];exact Nat.div_add_mod a p
    unfold v
    conv_lhs => rw [←r, padicValNat_factorial_mul_add _ (Nat.mod_lt _ hp.out.pos)]
  constructor
  · intro h
    have lo : p*j ≤ a := le_of_not_gt fun ha => h.2 (lift ha h.1)
    have hi : a < p*(j+1) := by
      by_contra! hh
      have hv : v p (p*(j+1)) ≤ v p a := by
        unfold v
        rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero a)]
        exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hh)
      exact h.2 (hasFactSumDiv_mono (by omega) (baseline_hit p a))
    have div : a/p=j := by
      rw [Nat.mul_comm] at lo hi
      have h1 := (Nat.le_div_iff_mul_le hp.out.pos).mpr lo
      have h2 := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr hi
      omega
    exact ⟨div,by unfold ExactAt; rw [eq div];exact h⟩
  · rintro ⟨div,h⟩
    unfold ExactAt at h
    rw [eq div] at h
    exact h

theorem inverse_full {a j t H : ℕ} (hf : Full p H (p*j)) (ht : t < H)
    (hj : v p (p*j)+t < v p (p*(j+1))) :
    AbsoluteLevel p a (v p (p*j)+t) ↔ a/p = j ∧ ExactAt p a t := by
  apply inverse_window hj
  intro ha h
  exact hasFactSumDiv_mono (by omega) (extend ha h (Nat.le_add_right _ _) hf)

theorem inverse_baseline (a j : ℕ) :
    AbsoluteLevel p a (v p (p*j)) ↔ a/p = j ∧ a%p ∉ KpMod p 1 := by
  have hj : v p (p*j)+0 < v p (p*(j+1)) := by
    have h := growth (p:=p) (a:=p*j) (b:=p*(j+1)) (t:=1) (by rw [mul_one,Nat.mul_succ p j])
    omega
  have aux := inverse_window (a:=a) hj (by
    intro ha h
    exact one_more_at_multiple ha h)
  rw [Nat.add_zero] at aux
  rw [aux]
  unfold ExactAt
  rw [Nat.add_zero, and_iff_right (baseline_hit p a)]
  unfold v
  rw [hasFactSumDiv_iff_mod_mem_KpMod,pow_one]

end
end Erdos404.Restart
