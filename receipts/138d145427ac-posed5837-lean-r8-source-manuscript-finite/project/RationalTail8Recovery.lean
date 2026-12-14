import RationalTail8Nodes

/-!
§12. Recovery at the positive poles gives the polynomial identity down to
index one. At zero both residues have the same sign and size. Only the
class-zero polynomial is required to take an integer value at zero.
-/
noncomputable section
open Finset Polynomial Trinomial.Residues Trinomial.AffineTail Trinomial.ResidueRecovery
namespace Trinomial.RationalTail

lemma second_positive (r : ℕ) (c t : ℝ) (P : ℕ → ℝ[X]) (k : ℕ) (hk : 0 < k) :
    secondCoeff r c t P k = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rw [if_neg (by omega)]

lemma second_at_zero (r : ℕ) (c t : ℝ) (P : ℕ → ℝ[X]) :
    secondCoeff r c t P 0 = c*((-1:ℝ)^r*((P 0).eval 0-t)/2) := by
  unfold secondCoeff
  rw [sum_eq_single_of_mem 0 (by simp),sum_eq_single_of_mem 0 (by simp)]
  · simp [wt,bin]
    ring
  · intro j _ hj
    rw [if_neg (by omega)]
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega)]

/-- Recovery from the actual two partial fractions. The third conclusion
includes the backward propagation step. -/
theorem recover (D : ℕ → ℤ) (P : ℕ → ℝ[X]) {A r : ℕ} (ha : A ≤ r+1)
    (hp : ∀ i < 12, (P i).natDegree ≤ r)
    (hint : ∀ n : ℕ, ∃ z : ℤ, (P (n%12)).eval (n:ℝ) = z)
    {c t e : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2/3)
    (he : ∀ n : ℕ, 12 ∣ n → 100*(r+1) ≤ n → n ≤ 1000*(r+1) →
      |sampled (r+1) A (coeffs r A D P c t) n| ≤ e)
    (hsmall : 3*cost (r+1) A e < c) :
    (P 0).eval 0 = 0 ∧ c*t ≤ cost (r+1) A e ∧
      ∀ n, 0 < n → patch A D P t n = cont P t n := by
  let f := patch A D P t
  have hf0 : f 0 = 0 := by simp [f,patch]
  have hi : ∀ n, 0 < n → ∃ z : ℤ, f n = (z:ℝ)-t := by
    intro n hn
    unfold f patch
    rw [if_neg hn.ne']
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨z,hz⟩ := hint n
      exact ⟨z,by rw [cont,hz]⟩
  have htail : ∃ N, ∀ n, N ≤ n → f n = cont P t n :=
    ⟨3*A+1,fun n hn => tail A D P t (by omega)⟩
  have hg := cont_diff P hp t
  have h := lemma4 (r+1) A (by omega) ha _ _ he
  obtain ⟨p,hp0⟩ := hint 0
  have hp' : (P 0).eval 0 = (p:ℝ) := by simpa using hp0
  have h0 := h 0 (by omega) (by omega)
  have hf : ∀ k : ℕ, first r c f k = c*(diff 12 (r+1) f k / 2) := by
    intro k
    rw [first,positive,mul_div_assoc]
  have hz : |zeroResidue 12 r f p t| ≤ cost (r+1) A e / c := by
    rw [le_div_iff₀ hc,mul_comm,zeroResidue]
    have hf' : first r c f 0 = c*(diff 12 (r+1) f 0 / 2) := by simpa using hf 0
    change |first r c f 0 + secondCoeff r c t P 0| ≤ _ at h0
    rw [second_at_zero,hp',hf',← mul_add,abs_mul,abs_of_pos hc] at h0
    exact h0
  have hpos : ∀ n, 0 < n → |diff 12 (r+1) f n / 2| < 1/2 := by
    intro n hn
    have hn' : |first r c f n| ≤ cost (r+1) A e := by
      by_cases hle : n ≤ 3*A
      · simpa only [coeffs,second_positive r c t P n hn,add_zero,f] using
          h n (by omega) (by omega)
      · have hn'' : (n:ℤ) ∉ poles (r+1) A := by rw [poles,mem_Icc];omega
        rw [first,show f = patch A D P t from rfl,supported A D P c t hp _ hn'',zero_div,abs_zero]
        exact (abs_nonneg _).trans h0
    rw [hf,abs_mul,abs_of_pos hc] at hn'
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith
  have hb : cost (r+1) A e / c < 1/3 := (div_lt_iff₀ hc).2 (by linarith)
  obtain ⟨hzero,hct⟩ := zero_residue_bound 12 r (by decide) t _ f (cont P t) p
    hf0 (by simp [cont,hp']) hi hpos hg htail hz ht hu hb
  refine ⟨by rw [hp',hzero,Int.cast_zero],by rw [mul_comm];exact (le_div_iff₀ hc).mp hct,?_⟩
  exact propagate 12 (r+1) (by decide) f (cont P t) (diff_vanish 12 r t f hi hpos) hg htail

/-- Equation (26) and the full positive-index extension on [1,T].
The data D only enter the analytic approximations on this finite interval. -/
theorem formula26 {a : ℤ → ℝ} (ha : Summable a) (hb : Summable (moment a))
    (D : ℕ → ℤ) (P : ℕ → ℝ[X]) {A r T : ℕ} (hA : A ≤ r+1)
    (hr : 0 < r) (hT : 1012*(r+1) ≤ T) (hp : ∀ i < 12, (P i).natDegree ≤ r)
    (hint : ∀ n : ℕ, ∃ z : ℤ, (P (n%12)).eval (n:ℝ) = z)
    (hfit : ∀ n : ℕ, 3*A ≤ n → n ≤ T → (P (n%12)).eval (n:ℝ) = D n)
    {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2/3) (lam u v F E δ : ℝ)
    (h3 : ∀ n : ℕ, 12 ∣ n → 100*(r+1) ≤ n → n ≤ 1000*(r+1) →
      |convolution (zDiff 12 (r+1) (moment a)) n -
        convolution (zDiff 12 (r+1) (oddMoment c (patch A D P t))) n| ≤ F)
    (h17 : ∀ k : ℕ, 0 < k → k ≤ T → |a k - c*((D k:ℝ)-t)/k| ≤ E)
    (h19 : ∀ k : ℕ, 0 < k → k ≤ T →
      |(k:ℝ)*convolution a k - (lam*c*((D k:ℝ)-t)+u*k+v)| ≤ δ)
    (hsmall : 3*cost (r+1) A (nodeError r F E δ) < c) :
    (P 0).eval 0 = 0 ∧ c*t ≤ cost (r+1) A (nodeError r F E δ) ∧
      ∀ n : ℕ, 0 < n → n ≤ T → (P (n%12)).eval (n:ℝ) = D n := by
  have he : ∀ n : ℕ, 12 ∣ n → 100*(r+1) ≤ n → n ≤ 1000*(r+1) →
      |sampled (r+1) A (coeffs r A D P c t) n| ≤ nodeError r F E δ := by
    intro n hd hl hh
    refine node_bound ha hb D P c t lam u v F E δ hr hp (by omega) hd (h3 n hd hl hh) ?_ ?_
    · intro k hk hk'
      rw [cont,hfit k (by omega) (by omega)]
      exact h17 k (by omega) (by omega)
    · intro k hk hk'
      rw [lhsModel,cont,hfit k (by omega) (by omega)]
      exact h19 k (by omega) (by omega)
  obtain ⟨hz,hct,hprop⟩ := recover D P hA hp hint hc ht hu he hsmall
  refine ⟨hz,hct,?_⟩
  intro n hn hn'
  by_cases h : n < 3*A
  · have hx := hprop n hn
    rw [patch,if_neg hn.ne',if_pos h,cont] at hx
    exact (sub_left_inj.mp hx).symm
  · exact hfit n (by omega) hn'

#print axioms recover
#print axioms formula26
end Trinomial.RationalTail
