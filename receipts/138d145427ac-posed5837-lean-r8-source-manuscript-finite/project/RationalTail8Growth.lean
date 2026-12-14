import CommutatorTransfer

/-!
§11, convergence for (25). A summable h-th difference is enough, with no
decay assumption on the original sequence. Its last primitive is bounded
by summing along each progression, and all earlier primitives have the
corresponding polynomial growth.
-/
noncomputable section
open Finset Filter Topology Trinomial.Residues Trinomial.CommutatorError
namespace Trinomial.RationalTail

def growth (f : ℤ → ℝ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, |f k| ≤ C*(|(k:ℝ)|+1)^d

lemma bounded_primitive (f : ℤ → ℝ)
    (hs : Summable (fun k : ℤ => f (k+12) - f k)) : growth f 0 := by
  let u (k : ℤ) := |f (k+12)-f k|
  have hu : Summable u := hs.abs
  let B := ∑' k, u k
  have hb (a : ℤ) (m : ℕ) : |f (a+12*m) - f a| ≤ B := by
    have he : (∑ j ∈ range m, u (a+12*j)) ≤ B := by
      rw [← Finset.sum_image (f:=u) (g:=fun j : ℕ => a+12*j) (by
        intro i _ j _ hij
        change a+12*(i:ℤ) = a+12*j at hij
        omega)]
      exact hu.sum_le_tsum _ (fun _ _ => abs_nonneg _)
    have hm := Finset.sum_range_sub (fun j : ℕ => f (a+12*j)) m
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,
      mul_add,mul_one,← add_assoc] at hm
    rw [← hm]
    exact (abs_sum_le_sum_abs _ _).trans he
  let S := ∑ i ∈ Icc (0:ℤ) 11, |f i|
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => abs_nonneg _)
  have hB : 0 ≤ B := tsum_nonneg (fun _ => abs_nonneg _)
  refine ⟨B+S,add_nonneg hB hS,?_⟩
  intro k
  let a := k%12
  have ha : |f a| ≤ S := single_le_sum (fun i _ => abs_nonneg (f i))
    (by rw [mem_Icc]; unfold a; omega : a ∈ Icc (0:ℤ) 11)
  have hx : |f k - f a| ≤ B := by
    by_cases hk : 0 ≤ k
    · have he : a+12*((k/12).toNat:ℤ) = k := by unfold a; omega
      simpa only [he] using hb a (k/12).toNat
    · have he : k+12*((-(k/12)).toNat:ℤ) = a := by unfold a; omega
      rw [abs_sub_comm]
      simpa only [he] using hb k (-(k/12)).toNat
  rw [pow_zero,mul_one,show f k = (f k - f a) + f a by ring]
  exact (abs_add_le _ _).trans (add_le_add hx ha)

lemma growth_step (f : ℤ → ℝ) {d : ℕ}
    (h : growth (fun k : ℤ => f (k+12) - f k) d) : growth f (d+1) := by
  obtain ⟨C,hC,hg⟩ := h
  let S := ∑ i ∈ Icc (-12:ℤ) 12, |f i|
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => abs_nonneg _)
  let B := C+S
  have hB : 0 ≤ B := add_nonneg hC hS
  have hcb : C ≤ B := le_add_of_nonneg_right hS
  have aux (k j : ℤ) (hj : |(j:ℝ)|+1 ≤ |(k:ℝ)|)
      (hi : |f j| ≤ B*(|(j:ℝ)|+1)^(d+1))
      (hd : |f k-f j| ≤ C*(|(k:ℝ)|+1)^d) :
      |f k| ≤ B*(|(k:ℝ)|+1)^(d+1) := by
    have hpow := pow_le_pow_left₀ (by positivity) (hj.trans
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))) d
    have hu : |f j| ≤ B*((|(k:ℝ)|+1)^d * |(k:ℝ)|) := by
      rw [pow_succ] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hpow hj (by positivity) (by positivity)) hB)
    have ht := (abs_add_le _ _).trans (add_le_add (hd.trans
      (mul_le_mul_of_nonneg_right hcb (by positivity))) hu)
    rw [sub_add_cancel] at ht
    rw [pow_succ,mul_add,mul_one,mul_add,add_comm]
    exact ht
  refine ⟨B,hB,?_⟩
  suffices ∀ n : ℕ, ∀ k : ℤ, k.natAbs = n → |f k| ≤ B*(|(k:ℝ)|+1)^(d+1) from
    fun k => this _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hn
    by_cases hk : k ∈ Icc (-12:ℤ) 12
    · have hs : |f k| ≤ S := single_le_sum (fun i _ => abs_nonneg (f i)) hk
      exact (hs.trans (le_add_of_nonneg_left hC)).trans
        (le_mul_of_one_le_right hB (one_le_pow₀ (by linarith [abs_nonneg (k:ℝ)])))
    rw [mem_Icc] at hk
    by_cases hpos : 0 < k
    · have hj : |((k-12:ℤ):ℝ)|+1 ≤ |(k:ℝ)| := by
        exact_mod_cast (by rw [← Int.natCast_natAbs,← Int.natCast_natAbs];omega : |k-12|+1 ≤ |k|)
      refine aux k (k-12) hj (ih _ (by omega) _ rfl) ?_
      have he := hg (k-12)
      simp only [sub_add_cancel] at he
      exact he.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
    · have hj : |((k+12:ℤ):ℝ)|+1 ≤ |(k:ℝ)| := by
        exact_mod_cast (by rw [← Int.natCast_natAbs,← Int.natCast_natAbs];omega : |k+12|+1 ≤ |k|)
      refine aux k (k+12) hj (ih _ (by omega) _ rfl) ?_
      rw [abs_sub_comm]
      exact hg k

/-- Every difference one or more orders below a summable difference grows
at most like the complementary power, with one degree saved. -/
theorem growth_of_summable {f : ℤ → ℝ} {h : ℕ} (hs : Summable (zDiff 12 h f))
    (i j : ℕ) (he : i+j+1 = h) : growth (zDiff 12 i f) j := by
  induction j generalizing i with
  | zero =>
    rw [← he,Nat.add_zero] at hs
    exact bounded_primitive _ hs
  | succ j ih =>
    exact growth_step _ (ih (i+1) (by omega))

#print axioms growth_of_summable
end Trinomial.RationalTail
