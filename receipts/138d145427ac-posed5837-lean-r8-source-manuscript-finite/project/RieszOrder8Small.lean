import RieszOrder8Few

/-! §7. Exclude one- or two-point sides using both first congruences.
For p=2 the case of a single point suffices; for odd p the estimate
also excludes two. No restriction on the support period is needed. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p E H L u v N k : ℕ} {s : ℤ} {A B : ℤ[X]}

theorem RowPair.small_impossible (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N)
    (hs : (u ≤ 2 ∧ u < p^H) ∨ (v ≤ 2 ∧ v < p^H)) : False := by
  rcases hs with ⟨hu,hu'⟩|⟨hv,hv'⟩
  · have hd : A.natDegree ≤ 2*E+1 := by
      rw [f.degA,mul_comm E]
      exact (Nat.mul_le_mul_right E hu).trans (Nat.le_succ _)
    have h0 := small_side_first hr f hm f.left hd
    have hh := (f.congruences hr).2
    rw [h0,mul_zero,zero_sub,dvd_neg,← Nat.cast_pow,Int.natCast_dvd_natCast] at hh
    exact (Nat.not_dvd_of_pos_of_lt f.first hu') hh
  · have hd : B.natDegree ≤ 2*E+1 := by
      rw [f.degB,mul_comm E]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right E hv) 1
    have h0 := small_side_first hr f hm f.right hd
    have hh := (f.other_congruences hr (by decide : 0 < 1) f.above).2.2
    rw [h0,mul_zero,zero_sub,dvd_neg,← Nat.cast_pow,Int.natCast_dvd_natCast] at hh
    exact (Nat.not_dvd_of_pos_of_lt f.second hv') hh

theorem RowPair.no_small_side (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N)
    (hs : (u ≤ 2 ∨ v ≤ 2) ∧ (p=2 → u ≤ 1 ∨ v ≤ 1)) : False := by
  apply f.small_impossible hr hm
  have hp : p.Prime := hr.1
  have h2 := hp.two_le
  have hq := Nat.le_self_pow f.positive.ne' p
  omega

theorem RowPair.min_blocks (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N) :
    (if p=2 then 1 else 2) < min u v := by
  by_contra! h
  exact f.no_small_side hr hm (by split at h <;> omega)

#print axioms RowPair.small_impossible
#print axioms RowPair.no_small_side
#print axioms RowPair.min_blocks
end Trinomial.FiniteApplication
