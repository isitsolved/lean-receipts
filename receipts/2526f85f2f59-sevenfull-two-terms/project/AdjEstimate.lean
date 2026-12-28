import AdjSeries

/-!
# Second-order error for the adjacency-free permutation probability

This module starts from the finite inclusion-exclusion expansion. The
first-order contribution telescopes to a single factorially small term.
-/
noncomputable section
open Filter Real Finset
namespace AdjEstimate
set_option maxHeartbeats 2700000

def model (n : ℝ) (k : ℕ) := a k - (a k * ((k:ℝ)*(k+1)/2))/n

def term (n : ℝ) (k : ℕ) (e : ℝ) :=
  a k * (1-(k:ℝ)/n) * (1 - (k:ℝ)*(k-1)/(2*(n-1)) + e)

theorem residual {n k C e : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (he : |e| ≤ C*(k+1)^4/n^2) :
    |(1-k/n)*(1-k*(k-1)/(2*(n-1))+e) - (1-k*(k+1)/2/n)| ≤
      (|C|+1)*(k+1)^4/n^2 := by
  have hp : 0 < n := by linarith
  have ht : 0 < n-1 := by linarith
  have hid : (1-k/n)*(1-k*(k-1)/(2*(n-1))+e) - (1-k*(k+1)/2/n) =
      (1-k/n)*e + k*(k-1)^2/(2*n*(n-1)) := by
    field_simp
    ring
  have hle : k*(k-1)^2 ≤ (k+1)^4 := by
    calc
      _ ≤ (k+1)^2*(k+1)^2 := mul_le_mul (by nlinarith) (by nlinarith)
        (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h₀ : 0 ≤ 1-k/n := sub_nonneg.mpr ((div_le_one hp).mpr hkn)
  have h₁ : 1-k/n ≤ 1 := sub_le_self _ (by positivity)
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h₀, abs_of_nonneg (show 0 ≤ k*(k-1)^2/(2*n*(n-1)) by positivity)]
  have ha : (1-k/n)*|e| ≤ |C| *(k+1)^4/n^2 := by
    refine (mul_le_of_le_one_left (abs_nonneg e) h₁).trans (he.trans ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
  have hb : k*(k-1)^2/(2*n*(n-1)) ≤ (k+1)^4/n^2 :=
    div_le_div₀ (by positivity) hle (by positivity) (by nlinarith)
  linear_combination ha + hb

theorem term_bound {n k : ℕ} (hn : 2 ≤ n) (hkn : k < n) {C e : ℝ}
    (he : |e| ≤ C*((k:ℝ)+1)^4/(n:ℝ)^2) :
    |term n k e - model n k| ≤ (100*(|C|+1)/(n:ℝ)^2)*W k := by
  have h := residual (n := n) (k := k) (by exact_mod_cast hn)
    (by positivity) (by exact_mod_cast hkn.le) he
  have heq : term n k e - model n k =
      a k * ((1-(k:ℝ)/n)*(1-(k:ℝ)*(k-1)/(2*((n:ℝ)-1))+e)
        - (1-(k:ℝ)*(k+1)/2/n)) := by unfold term model; ring
  rw [heq, abs_mul]
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg (a k))).trans
  convert mul_le_mul_of_nonneg_left (weight k)
    (show 0 ≤ (|C|+1)/(n:ℝ)^2 by positivity) using 1 <;> ring

theorem model_sum (n : ℕ) (hn : 0 < n) :
    |(∑ k ∈ range n, model n k) - Real.exp (-2)| ≤
      200*Real.exp 4/(n:ℝ)^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he : (∑ k ∈ range (j+1), model (j+1:ℕ) k) =
      (∑ k ∈ range (j+1), a k) - (j:ℝ)*a j/((j+1:ℕ):ℝ) := by
    unfold model
    rw [sum_sub_distrib]
    congr 1
    rw [← cancellation j]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have ht := truncation (j+1) hn
  have hh : |(j:ℝ)*a j/((j+1:ℕ):ℝ)| ≤ 100*Real.exp 4/((j+1:ℕ):ℝ)^2 := by
    rw [Nat.cast_succ, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
        abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
    refine le_trans ?_ (boundary j)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (a j)]
  rw [he]
  have h := abs_sub_le ((∑ k ∈ range (j+1), a k) - (j:ℝ)*a j/((j+1:ℕ):ℝ))
    (∑ k ∈ range (j+1), a k) (Real.exp (-2))
  have hsub (A B : ℝ) : A-B-A = -B := by ring
  rw [hsub, abs_neg] at h
  linear_combination h + ht + hh

theorem estimate_at {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (E : ℕ → ℝ)
    (hE : ∀ k < n, |E k| ≤ C*((k:ℝ)+1)^4/(n:ℝ)^2) :
    |(∑ k ∈ range n, term n k (E k)) - Real.exp (-2)| ≤
      (100*(|C|+3)*Real.exp 4)/(n:ℝ)^2 := by
  refine (abs_sub_le _ (∑ k ∈ range n, model n k) _).trans ?_
  rw [← sum_sub_distrib]
  have hs : |∑ k ∈ range n, (term n k (E k) - model n k)| ≤
      (100*(|C|+1)/(n:ℝ)^2)*Real.exp 4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h := mul_le_mul_of_nonneg_left (wsumbound (range n))
      (show 0 ≤ 100*(|C|+1)/(n:ℝ)^2 by positivity)
    rw [Finset.mul_sum] at h
    exact le_trans (Finset.sum_le_sum fun k hk =>
      term_bound hn (mem_range.mp hk) (hE k (mem_range.mp hk))) h
  linear_combination hs + model_sum n (by omega)

theorem estimate (Q : ℕ → ℝ) (E : ℕ → ℕ → ℝ) (C : ℝ)
    (formula : ∀ᶠ n : ℕ in atTop, Q n = ∑ k ∈ range n,
      ((-2:ℝ)^k/k.factorial) * (1-(k:ℝ)/n) *
      (1 - (k:ℝ)*(k-1)/(2*((n:ℝ)-1)) + E n k))
    (bound : ∀ᶠ n : ℕ in atTop, ∀ k < n, |E n k| ≤ C*((k:ℝ)+1)^4/(n:ℝ)^2) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |Q n - Real.exp (-2)| ≤ M/(n:ℝ)^2 := by
  refine ⟨100*(|C|+3)*Real.exp 4, ?_⟩
  filter_upwards [formula,bound,eventually_ge_atTop 2] with n hf hb hn
  rw [hf]
  exact estimate_at hn (E n) hb

end AdjEstimate
#print axioms AdjEstimate.estimate

