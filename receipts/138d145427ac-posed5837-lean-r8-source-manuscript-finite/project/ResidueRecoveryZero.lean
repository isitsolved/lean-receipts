import ResidueRecoveryInterval

/-! §12, (26). The positive and zero coefficients of the second
partial fraction sum are evaluated directly. The first sum is supplied
as the scaled difference on nonnegative indices. -/
noncomputable section
open Finset Trinomial.Residues Trinomial.AffineTail
namespace Trinomial.ResidueRecovery

def second (r : ℕ) (c t : ℝ) (P : ℕ → ℤ) (k : ℤ) :=
  ∑ i ∈ range 13, ∑ j ∈ range (r+1),
    if k = -(i:ℤ)-12*j then
      c*wt i*((P (i%12):ℝ)-t)*((-1:ℝ)^(r-j)*r.choose j)
    else 0

lemma second_pos (r : ℕ) (c t : ℝ) (P : ℕ → ℤ) (k : ℕ) (hk : 0 < k) :
    second r c t P k = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rw [if_neg (by omega)]

lemma second_zero (r : ℕ) (c t : ℝ) (P : ℕ → ℤ) :
    second r c t P 0 = c*((-1:ℝ)^r*((P 0:ℝ)-t)/2) := by
  unfold second
  rw [sum_eq_single_of_mem 0 (by simp),sum_eq_single_of_mem 0 (by simp)]
  · simp [wt]
    ring
  · intro j _ hj
    rw [if_neg (by omega)]
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega)]

theorem formula26 (r A : ℕ) (ha : A ≤ r+1) (c t E : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2/3)
    (P : ℕ → ℤ) (f g : ℕ → ℝ) (first : ℤ → ℝ)
    (hfirst : ∀ k : ℕ, first k = c*(diff 12 (r+1) f k / 2))
    (hsupport : ∀ k : ℕ, 3*A < k → first k = 0)
    (he : ∀ n : ℕ, 12 ∣ n → 100*(r+1) ≤ n → n ≤ 1000*(r+1) →
      |sampled (r+1) A (fun k => first k + second r c t P k) n| ≤ E)
    (hsmall : 3*cost (r+1) A E < c)
    (hf0 : f 0 = 0) (hg0 : g 0 = (P 0:ℝ)-t)
    (hint : ∀ n, 0 < n → ∃ z : ℤ, f n = (z:ℝ)-t)
    (hg : ∀ n, diff 12 (r+1) g n = 0)
    (htail : ∃ N, ∀ n, N ≤ n → f n = g n) :
    P 0 = 0 ∧ c*t ≤ cost (r+1) A E := by
  have h := lemma4 (r+1) A (by omega) ha _ _ he
  have h0 := h 0 (by omega) (by omega)
  rw [second_zero] at h0
  have h00 : first 0 = c*(diff 12 (r+1) f 0 / 2) := by simpa using hfirst 0
  have hz : |zeroResidue 12 r f (P 0) t| ≤ cost (r+1) A E / c := by
    rw [le_div_iff₀ hc,mul_comm,zeroResidue]
    rw [h00,← mul_add,abs_mul,abs_of_pos hc] at h0
    exact h0
  have hpos : ∀ n, 0 < n → |diff 12 (r+1) f n / 2| < 1/2 := by
    intro n hn
    have hp : |first n| ≤ cost (r+1) A E := by
      by_cases hle : n ≤ 3*A
      · simpa only [second_pos r c t P n hn,add_zero] using h n (by omega) (by omega)
      · rw [hsupport n (by omega),abs_zero]
        exact (abs_nonneg _).trans h0
    rw [hfirst,abs_mul,abs_of_pos hc] at hp
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith
  have hb : cost (r+1) A E / c < 1/3 := (div_lt_iff₀ hc).2 (by linarith)
  obtain ⟨hp,hq⟩ := zero_residue_bound 12 r (by decide) t _ f g (P 0)
    hf0 hg0 hint hpos hg htail hz ht hu hb
  exact ⟨hp,by rw [mul_comm]; exact (le_div_iff₀ hc).mp hq⟩

#print axioms formula26
end Trinomial.ResidueRecovery
