import MenageCount
import MenagePair
import MenageOrder
import MenageSix

open Polynomial
open scoped Polynomial
namespace Menage

private theorem expansion_half {d m : ℕ} (hm : 2 ≤ m) :
    expansion d m = ∑ j ∈ Finset.range (d/2+1), d.choose j * U ((d-2*j)*m) := by
  unfold expansion
  have hdim := Nat.le_mul_of_pos_right d (by omega : 0 < m)
  have hs : Finset.range (d/2+1) ⊆ Finset.range (d*m+1) := Finset.range_mono (by omega)
  calc
    _ = ∑ j ∈ Finset.range (d/2+1), summand (d*m) d m j := by
      symm
      apply Finset.sum_subset hs
      intro j _ hj
      have h := Finset.mem_range.not.mp hj
      simp [summand, if_neg (show ¬ 2*j ≤ d by omega)]
    _ = _ := Finset.sum_congr rfl (fun j hj => by
      have hj' := Finset.mem_range.mp hj
      simp [summand, if_pos (show 2*j ≤ d by omega), Nat.sub_mul])

/-- Exact positive expansion in ordinary ménage numbers, with U₀ = 1. -/
theorem productCount_expansion {d m : ℕ} (hm : 2 ≤ m) : productCount d m = expansion d m := by
  apply Nat.cast_injective (R:=ℤ)
  rw [productCount_facet hm]
  change facet (cyc m ^ d) = _
  rw [cyc_pow_half, map_sum, expansion_half hm, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  by_cases hd : 2*j=d
  · rw [if_pos hd]
    have he : d-2*j=0 := by omega
    simpa [he, U_zero] using facet_X_pow 0
  · rw [if_neg hd]
    have ha : 0 < d-2*j := by omega
    have hmul := Nat.le_mul_of_pos_left m ha
    exact (U_facet (m:=(d-2*j)*m) (by omega)).symm

private theorem quotient_large {n k : ℕ} (hk : 0 < k) (hkn : k < n) : 2 ≤ n/(n.gcd k) := by
  have hd := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  by_contra! h
  have hle := Nat.mul_le_mul_right (n.gcd k) (show n/(n.gcd k) ≤ 1 by omega)
  simp only [one_mul,he] at hle
  omega

/-- The full divisor ordering conjectured by Pontus von Brömssen in A354408. -/
theorem strict_gcd_order {n j k : ℕ} (hj : 0 < j) (hjn : j < n) (hk : 0 < k)
    (hkn : k < n) (hg : n.gcd j < n.gcd k) (hex : n ≠ 6 ∨ k ≠ 3) : T n j < T n k := by
  have hm := quotient_large hj hjn
  have hl := quotient_large hk hkn
  rw [T_gcd hj hjn, T_gcd hk hkn, productCount_expansion hm, productCount_expansion hl]
  have hjp : n.gcd j * (n / n.gcd j) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n j)
  have hkp : n.gcd k * (n / n.gcd k) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  apply expansion_strict (Nat.gcd_pos_of_pos_right n hj) hm hl (hjp.trans hkp.symm) hg
  rw [hjp]
  by_cases hn : n=6
  · subst n
    right
    have he : k ≠ 3 := hex.resolve_left (by simp)
    intro h3
    have hdiv := Nat.gcd_dvd_right 6 k
    rw [h3] at hdiv
    obtain ⟨t, ht⟩ := hdiv
    omega
  · exact Or.inl hn

theorem strict_above_first {n k : ℕ} (hk : 0 < k) (hkn : k < n) (hg : 1 < n.gcd k)
    (hex : n ≠ 6 ∨ k ≠ 3) : T n 1 < T n k := by
  apply strict_gcd_order (by decide) (by omega) hk hkn _ hex
  simpa using hg

theorem first_minimum {n k : ℕ} (hk : 0 < k) (hkn : k < n) : T n 1 ≤ T n k := by
  by_cases hg : 1 < n.gcd k
  · by_cases hx : n=6 ∧ k=3
    · rcases hx with ⟨rfl,rfl⟩
      rw [exceptional_values.1,exceptional_values.2.2]
    · exact (strict_above_first hk hkn hg (by tauto)).le
  · have hpos := Nat.gcd_pos_of_pos_right n hk
    have h1 : n.gcd k=1 := by omega
    rw [T_gcd hk hkn, T_gcd (k:=1) (by decide) (by omega)]
    simp [h1]

#print axioms strict_gcd_order
#print axioms strict_above_first
#print axioms first_minimum
#print axioms exceptional_values
end Menage
