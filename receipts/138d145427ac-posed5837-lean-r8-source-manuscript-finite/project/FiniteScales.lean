import FiniteFactor
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! §2. Both strict inequalities for the height, including boundary classification.
Reduction of the theorem to the exclusion of sequences with N tending to infinity. -/
noncomputable section
open Polynomial Filter
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ}

lemma boundary {z : ℂ} (hz : ‖z‖ ≤ 1) (ht : 2 ≤ ‖z+1‖) : z = 1 := by
  have h : ‖z+1‖^2 + ‖z-1‖^2 = 2*‖z‖^2 + 2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,
      Complex.normSq_sub,Complex.normSq_one]
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg z]

lemma base_two (hp : p.Prime) (hk : 0 < k) {n : ℕ} (he : p^k = 2^n) :
    p = 2 ∧ k = n := by
  have hd := hp.dvd_of_dvd_pow (show p ∣ 2^n by
    rw [← he];exact dvd_pow_self _ hk.ne')
  have h2 := (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left hp.ne_one
  subst p
  exact ⟨rfl,Nat.pow_right_injective (by decide : 2 ≤ 2) he⟩

theorem height_bounds (hr : (p,s,N,k) ∈ remaining) : 2 < p^k ∧ p^k < 2^N := by
  have hr0 := hr
  obtain ⟨hp,hs,hN,hk,he,_⟩ := hr0
  constructor
  · by_contra! hl
    have ht : p^k = 2 := le_antisymm hl (hp.two_le.trans (Nat.le_self_pow hk.ne' _))
    obtain ⟨A,hA,hu⟩ := unit_at_zero_of_two hr ht
    obtain ⟨z,hz,hb⟩ := nearby hA 0 hu
    simp only [Int.cast_zero,sub_zero] at hb
    have h := side_eq hA hz
    have hnorm := norm_eq hs h
    have hd : (p:ℝ)^k = 2 := by exact_mod_cast ht
    have hb' : ‖z‖^N ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg z) hb N
    have hw : 2 ≤ ‖z-1‖ := hd ▸ hnorm ▸ (mul_le_of_le_one_left (norm_nonneg _) hb')
    have hz' : z = -1 := by
      have hu' : -z = 1 := boundary (by rwa [norm_neg]) (by
        rw [show -z+1 = -(z-1) by ring,norm_neg];exact hw)
      exact neg_eq_iff_eq_neg.mp hu'
    obtain ⟨rfl,rfl⟩ := base_two hp hk (show p^k = 2^1 by simpa)
    apply he
    refine Or.inl ⟨rfl,rfl,?_⟩
    rw [hz',pow_one,Nat.cast_ofNat] at h
    have eq : (s:ℂ) = (-1:ℂ)^(N+1) := by rw [pow_succ];linear_combination -h / 2
    exact_mod_cast eq
  · by_contra! hl
    obtain ⟨A,hA,hu⟩ := unit_at_one hr
    obtain ⟨z,hz,hb⟩ := nearby hA 1 hu
    rw [Int.cast_one] at hb
    have h := side_eq hA hz
    have hnorm := norm_eq hs h
    have hle : (2:ℝ)^N ≤ (p:ℝ)^k := by exact_mod_cast hl
    have hw : 2 ≤ ‖z‖ := by
      by_contra! hh
      exact (pow_lt_pow_left₀ hh (norm_nonneg _) hN.ne').not_ge
        (hle.trans (hnorm.symm.le.trans (mul_le_of_le_one_right (by positivity) hb)))
    have hw' := boundary hb (by rwa [sub_add_cancel])
    have hz' : z = 2 := by linear_combination hw'
    rw [hz',show (2:ℂ)-1 = 1 by norm_num,norm_one,mul_one,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at hnorm
    obtain ⟨rfl,rfl⟩ := base_two hp hk (show p^k = 2^N by exact_mod_cast hnorm.symm)
    apply he
    refine Or.inr (Or.inl ⟨rfl,rfl,?_⟩)
    rw [hz',Nat.cast_ofNat,show (2:ℂ)-1 = 1 by norm_num,mul_one] at h
    have eq : (s:ℂ) = 1 := mul_right_cancel₀ (by norm_num : (2:ℂ)^k ≠ 0)
      (by rw [one_mul];exact h.symm)
    exact_mod_cast eq

theorem open_annulus (hr : (p,s,N,k) ∈ remaining) {z : ℂ}
    (h : z^N*(z-1) = (s:ℂ)*(p:ℂ)^k) : 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  have hs : s = 1 ∨ s = -1 := hr.2.1
  obtain ⟨hlo,hhi⟩ := height_bounds hr
  have hp : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast hlo
  have hq : (p:ℝ)^k < 2^N := by exact_mod_cast hhi
  rw [← norm_eq hs h] at hp hq
  constructor
  · by_contra! hh
    have hu := norm_sub_le z 1
    rw [norm_one] at hu
    have hv : ‖z‖^N ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg z) hh N
    exact hp.not_ge ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (by linarith))
  · by_contra! hh
    have hu := norm_sub_norm_le z 1
    rw [norm_one] at hu
    exact hq.not_ge ((pow_le_pow_left₀ (by norm_num) hh N).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))

lemma box (hr : (p,s,N,k) ∈ remaining) : k < N ∧ p < 2^N := by
  have hp : p.Prime := hr.1
  have hk : 0 < k := hr.2.2.2.1
  have hl := (height_bounds hr).2
  refine ⟨?_,lt_of_le_of_lt (Nat.le_self_pow hk.ne' _) hl⟩
  by_contra! hh
  exact hl.not_ge ((Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_le_pow_left hp.two_le k))

theorem degree_criterion : remaining.Finite ↔ ∃ B, degreeBound B := by
  refine ⟨exists_degreeBound,?_⟩
  rintro ⟨B,h⟩
  apply ((Set.finite_Iic (2^B:ℕ)).prod
    ((Set.finite_Icc (-1:ℤ) 1).prod ((Set.finite_Iic B).prod (Set.finite_Iic B)))).subset
  rintro ⟨p,s,N,k⟩ hr
  obtain ⟨hk,hp⟩ := box hr
  have hs : s = 1 ∨ s = -1 := hr.2.1
  have hN := h _ _ _ _ hr
  exact ⟨hp.le.trans (Nat.pow_le_pow_right (by decide) hN),⟨by change -1 ≤ s; omega,by change s ≤ 1; omega⟩,hN,by
    change k ≤ B; omega⟩

/-- Exactly the sequence formulation of the finiteness problem used in §2. -/
theorem sequence_criterion : remaining.Finite ↔
    ¬ ∃ a : ℕ → ℕ × ℤ × ℕ × ℕ, (∀ i, a i ∈ remaining) ∧
      Tendsto (fun i => (a i).2.2.1) atTop atTop := by
  rw [degree_criterion]
  constructor
  · rintro ⟨B,h⟩ ⟨a,ha,ht⟩
    obtain ⟨i,hi⟩ := (ht.eventually (eventually_ge_atTop (B+1))).exists
    obtain ⟨p,s,N,k,he⟩ : ∃ p s N k, a i = (p,s,N,k) := by
      exact ⟨_,_,_,_,rfl⟩
    have hm := ha i
    rw [he] at hm
    change B+1 ≤ (a i).2.2.1 at hi
    rw [he] at hi
    exact (h p s N k hm).not_gt hi
  · contrapose!
    unfold degreeBound
    push Not
    intro hx
    choose p s N k hr hn using hx
    refine ⟨fun i => (p i,s i,N i,k i),hr,tendsto_atTop.2 ?_⟩
    intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (hn i).le

#print axioms height_bounds
#print axioms open_annulus
#print axioms degree_criterion
#print axioms sequence_criterion
end Trinomial.FiniteApplication
