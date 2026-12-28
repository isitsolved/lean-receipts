import AdjDensity
import AdjHit

namespace Blockwise
namespace AdjProb
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {m n k i j : ℕ} {T S : Finset ℕ}

def hitSet (n i : ℕ) := univ.filter (fun π : P n => Hit π i)

theorem inclusion (n : ℕ) :
    ((freeSet n).card:ℝ) =
      ∑ S ∈ (range (n-1)).powerset, (-1:ℝ)^S.card * hitCount n S := by
  have hfree : freeSet n = (range (n-1)).inf (fun i => (hitSet n i)ᶜ) := by
    ext π
    simp [freeSet,hitSet,Finset.mem_inf]
  have hh (S : Finset ℕ) : hitCount n S = (S.inf (hitSet n)).card := by
    unfold hitCount
    congr 1
    ext π
    simp [hitSet,Finset.mem_inf]
  have he := inclusion_exclusion_card_inf_compl (range (n-1)) (hitSet n)
  rw [hfree]
  simp only [hh]
  exact_mod_cast he

def damping (S : Finset ℕ) : ℝ := ((2:ℝ)^runsPairs S)⁻¹

def average (m k : ℕ) := (∑ S ∈ choices m k, damping S) / (m.choose k:ℝ)

def err (n k : ℕ) := average (n-1) k -
  (1-(k:ℝ)*(k-1)/(2*((n:ℝ)-1)))

theorem prefactor (hn : 1≤n) (hk : k<n) :
    ((-1:ℝ)^k * ((n-k).factorial:ℝ) * 2^k) / (n.factorial:ℝ) =
      ((-2:ℝ)^k / k.factorial) * (1-(k:ℝ)/n) / ((n-1).choose k:ℝ) := by
  have hn' : (0:ℝ)<n := by positivity
  have hk' : (0:ℝ)<k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf : (0:ℝ)<n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc : (0:ℝ)<(n-1).choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have he : ((n-1).choose k:ℝ) * n = n.choose k * ((n:ℝ)-k) := by
    have h := Nat.choose_mul_succ_eq (n-1) k
    rw [Nat.sub_add_cancel hn] at h
    rw [←Nat.cast_sub hk.le]
    exact_mod_cast h
  have he' : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk.le
  rw [show (-2:ℝ)= -1*2 by norm_num,mul_pow]
  field_simp
  calc
    _ = (k.factorial:ℝ) * (n-k).factorial * (((n-1).choose k:ℝ)*n) := by ring
    _ = _ := by rw [he,←he'];ring

theorem term_hit (hn : 1 ≤ n) (hk : k<n) (hS : S ∈ choices (n-1) k) :
    ((-1:ℝ)^S.card * hitCount n S) / (n.factorial:ℝ) =
      (((-2:ℝ)^k / k.factorial) * (1-(k:ℝ)/n) / ((n-1).choose k:ℝ)) * damping S := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
  have hr : runsPairs S ≤ k := by rw [←he];exact card_filter_le _ _
  rw [←prefactor hn hk,hitCount_formula hs,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      damping,show ((2:ℝ)^k) = 2^(k-runsPairs S)*2^runsPairs S by rw [←pow_add,Nat.sub_add_cancel hr]]
  have hp : (2:ℝ)^runsPairs S ≠ 0 := by positivity
  field_simp

theorem divide_sum {α : Type} (s : Finset α) (f : α → ℝ) (t : ℝ) :
    (∑ i ∈ s, f i) / t = ∑ i ∈ s, f i / t := by
  simp only [div_eq_mul_inv,sum_mul]

theorem Q_formula (n : ℕ) (hn : 1≤n) :
    Q n = ∑ k ∈ range n, ((-2:ℝ)^k/k.factorial) * (1-(k:ℝ)/n) *
      (1 - (k:ℝ)*(k-1)/(2*((n:ℝ)-1)) + err n k) := by
  rw [Q,inclusion,powerset_card_disjiUnion,card_range,Nat.sub_add_cancel hn,
      sum_disjiUnion,divide_sum]
  apply sum_congr rfl
  intro k hk
  rw [divide_sum]
  change (∑ S ∈ choices (n-1) k, ((-1:ℝ)^S.card*hitCount n S)/(n.factorial:ℝ)) = _
  rw [sum_congr rfl (fun S hS => term_hit hn (mem_range.mp hk) hS),←Finset.mul_sum]
  unfold err average
  ring

#print axioms Q_formula
end
end AdjProb
end Blockwise

