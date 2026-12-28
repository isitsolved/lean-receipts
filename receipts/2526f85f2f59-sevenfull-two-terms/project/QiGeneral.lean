import QiTail
import QiContradiction

/-!
# Uniform counterexamples to Qi's sixth conjecture

For truncation at degree 2n+1, and any integer q ≥ 216(n+2)²,
a negative even derivative appears by order 32(n+2)²+4.
The contradiction uses just one term of the convolution for R'=R(log R)'.
-/

open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace QiGeneral
set_option maxHeartbeats 2500000

def H (q d i : ℕ) := C (R q d) (2*i)

theorem hpos {q : ℕ} (hq : 0 < q) (d i : ℕ) : 0 < H q d i := by
  rw [H, Cr_even]
  exact div_pos (gpos hq _) (gpos hq _)

theorem hratio {q : ℕ} (hq : 0 < q) (d i : ℕ) :
    (q:ℝ)/6*H q d i ≤ ((d:ℝ)+i+1)*H q d (i+1) ∧
    ((d:ℝ)+i+1)*H q d (i+1) ≤ ((q:ℝ)/6+(d+i))*H q d i := by
  have h := ratio hq (d+i)
  unfold H
  rw [Cr_even, Cr_even, ← add_assoc d i 1, ← mul_div_assoc, ← mul_div_assoc,
      ← mul_div_assoc]
  rw [Nat.cast_add] at h
  exact ⟨div_le_div_of_nonneg_right h.1 (gpos hq _).le,
    div_le_div_of_nonneg_right h.2 (gpos hq _).le⟩

theorem log_lower {q d : ℕ} (hq : 0 < q) (hd : 1 ≤ d)
    (hqd : 36*((d:ℝ)+1)^2 ≤ (q:ℝ)/6) :
    ((q:ℝ)/6)^2 ≤ 8*((d:ℝ)+1)^2*C (L q d) 4 := by
  rw [log_four hq]
  have hc := hratio hq d 0
  have hs : H q d 0 = 1 := by simp [H, rzero hq]
  rw [hs] at hc
  norm_num at hc
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine second_lower (by linarith) (by positivity) (hpos hq d 1) (hpos hq d 2)
    hqd hc.1 ?_ ?_
  · simpa using hc.2
  · simpa using (hratio hq d 1).1

theorem log_comparison {q : ℕ} (hq : 0 < q) (d r : ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ r+2 → 0 ≤ C (L q d) (2*k)) :
    2*C (L q d) 4*H q d r ≤ ((r:ℝ)+2)*H q d (r+2) := by
  let n := 2*r+3
  have hsum : C (deriv (L q d)) 3 * C (R q d) (n-3) ≤
      ∑ i ∈ Finset.range (n+1), C (deriv (L q d)) i * C (R q d) (n-i) := by
    refine Finset.single_le_sum (f := fun i => C (deriv (L q d)) i * C (R q d) (n-i)) ?_ (Finset.mem_range.mpr (show 3 < n+1 by unfold n; omega))
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold n at hi' ⊢
    dsimp only
    by_cases hodd : i%2 = 1
    · rw [Cder, show i+1 = 2*(i/2+1) by omega]
      have hb : 0 < C (R q d) (2*r+3-i) := by
        rw [show 2*r+3-i = 2*((2*r+3-i)/2) by omega]
        exact hpos hq _ _
      exact mul_nonneg (mul_nonneg (by positivity) (h _ (by omega) (by omega))) hb.le
    · rw [show 2*r+3-i=2*((2*r+3-i)/2)+1 by omega, Cr_odd hq, mul_zero]
  rw [log_rec hq, Cder, show n-3=2*r by unfold n; omega,
      show n+1=2*(r+2) by unfold n; omega] at hsum
  unfold n at hsum
  push_cast at hsum
  unfold H
  linear_combination hsum / 2


theorem negative_C {q d : ℕ} (hd : 1 ≤ d) (hq : 216*(d+1)^2 ≤ q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16*(d+1)^2+2 ∧ C (L q d) (2*k) < 0 := by
  by_contra! hn
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hq'' : 216*((d:ℝ)+1)^2 ≤ q := by exact_mod_cast hq
  have ht : 36*((d:ℝ)+1)^2 ≤ (q:ℝ)/6 := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let r := 16*(d+1)^2
  have hr : (r:ℝ) = 16*((d:ℝ)+1)^2 := by unfold r; push_cast; rfl
  have h₁ := (hratio hq' d r).2
  have h₂ := (hratio hq' d (r+1)).2
  have hlog := log_comparison hq' d r hn
  rw [hr] at h₁ hlog
  rw [Nat.cast_succ,hr] at h₂
  apply obstruction (show (2:ℝ) ≤ (d:ℝ)+1 by linarith) (by positivity) ht
    (hpos hq' d r) (hpos hq' d (r+1)) (hpos hq' d (r+2)) (log_lower hq' hd ht)
    _ _ hlog
  · linear_combination h₁
  · linear_combination h₂

/-- Counterexamples at every truncation order. The same negative derivative
persists in a whole neighborhood of zero. -/
theorem arbitrary_truncation (n q : ℕ) (hq : 216*(n+2)^2 ≤ q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16*(n+2)^2+2 ∧
      iteratedDeriv (2*k) (fun x => Real.log (R q (n+1) x)) 0 < 0 ∧
      ∀ᶠ y in 𝓝 (0:ℝ), iteratedDeriv (2*k) (fun x => Real.log (R q (n+1) x)) y < 0 := by
  obtain ⟨k, hk₁, hk₂, hk⟩ := negative_C (d := n+1) (by omega) hq
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hh : iteratedDeriv (2*k) (L q (n+1)) 0 < 0 := by
    by_contra! hg
    exact hk.not_ge (div_nonneg hg (factpos _).le)
  have hc : ContinuousAt (iteratedDeriv (2*k) (L q (n+1))) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact ((lAn hq' (n+1)).iterated_deriv _).continuousAt
  exact ⟨k, hk₁, hk₂, hh, hc.eventually (gt_mem_nhds hh)⟩

theorem not_LAM (n q : ℕ) (hq : 216*(n+2)^2 ≤ q) :
    ¬ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ioo (0:ℝ) 1,
      0 ≤ iteratedDeriv k (fun t => Real.log (R q (n+1) t)) x := by
  obtain ⟨k, hk, _, _, he⟩ := arbitrary_truncation n q hq
  have h := he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨x, hx, hx'⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and h).exists
  exact fun hp => hx'.not_ge (hp (2*k) (by omega) x hx)

end QiGeneral

#print axioms QiGeneral.r_exact
#print axioms QiGeneral.arbitrary_truncation
#print axioms QiGeneral.not_LAM

