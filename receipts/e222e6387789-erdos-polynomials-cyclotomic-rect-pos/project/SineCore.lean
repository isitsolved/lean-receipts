import SinePositive
namespace ErdosPolynomial
open Real Finset

theorem rect_pos_of_witness (a b : ℕ) {θ : ℝ} (pos : 0 < θ) (ha : (a:ℝ)*θ ≤ π)
    (hb : (b:ℝ)*θ ≤ π) (bpos : 0 < b) (i : ℕ) (hi : i<a)
    (ix : ((i:ℝ)+1)*θ ≤ π/2) (low : π/2 ≤ (b:ℝ)*(((i:ℝ)+1)*θ))
    (high : (b:ℝ)*(((i:ℝ)+1)*θ) ≤ π+π/2) : 0 < rect a b θ := by
  let w (j : ℕ) := cost (((j:ℝ)+1)*θ) ((b:ℝ)*(((j:ℝ)+1)*θ))
  have big : 1 ≤ w i := cost_ge_one (by positivity) ix low high
  have nn : ∀ j ∈ range a, 0 ≤ w j := by
    intro j hj
    have bound : (j:ℝ)+1 ≤ a := by exact_mod_cast Finset.mem_range.mp hj
    exact cost_nonneg (by positivity) ((mul_le_mul_of_nonneg_right bound pos.le).trans ha)
  have cover : 1 ≤ ∑ j ∈ range a,w j := big.trans (single_le_sum nn (mem_range.mpr hi))
  have other : 0 ≤ cost ((b:ℝ)*θ) ((a:ℝ)*((b:ℝ)*θ)) := cost_nonneg (by positivity) hb
  have id := rect_identity a b θ pos ha hb bpos
  change 4*rect a b θ = 2*(∑ j ∈ range a, w j) + _ + _ at id
  linarith [Real.neg_one_le_sin ((a:ℝ)*((b:ℝ)*θ))]

theorem rect_pos_first_lobe (a b : ℕ) {θ : ℝ} (θpos : 0 < θ) (θlt : θ < π)
    (ap : 0<a) (bp : 0<b) (lobe : (a:ℝ)*b*θ ≤ π) : 0<rect a b θ := by
  unfold rect sineRow
  apply Finset.sum_pos'
  · intro i hi
    apply Finset.sum_nonneg
    intro j hj
    have u : (i:ℝ)+1≤a := by exact_mod_cast Finset.mem_range.mp hi
    have v : (j:ℝ)+1≤b := by exact_mod_cast Finset.mem_range.mp hj
    push_cast
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    calc
      ((j:ℝ)+1)*(((i:ℝ)+1)*θ) = (((i:ℝ)+1)*((j:ℝ)+1))*θ := by ring
      _ ≤ ((a:ℝ)*b)*θ := mul_le_mul_of_nonneg_right (mul_le_mul u v (by positivity) (by positivity)) θpos.le
      _ ≤ π := lobe
  · refine ⟨0,mem_range.mpr ap,?_⟩
    simp only [Nat.cast_zero, zero_add, one_mul]
    apply Finset.sum_pos'
    · intro j hj
      have v : (j:ℝ)+1≤b := by exact_mod_cast Finset.mem_range.mp hj
      have a1 : (1:ℝ)≤a := by exact_mod_cast ap
      have bv : (b:ℝ)*θ ≤ (a:ℝ)*(b*θ) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right a1 (by positivity : 0≤(b:ℝ)*θ)
      push_cast
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity) ((mul_le_mul_of_nonneg_right v θpos.le).trans (bv.trans (by linarith only [lobe, show (a:ℝ)*(b*θ)=(a:ℝ)*b*θ by ring])))
    · refine ⟨0,mem_range.mpr bp,?_⟩
      simpa using sin_pos_of_pos_of_lt_pi θpos θlt

theorem rect_pos (a b : ℕ) {θ : ℝ} (pos : 0 < θ) (θlt : θ < π) (ap : 0<a) (bp : 0<b)
    (ha : (a:ℝ)*θ ≤ π) (hb : (b:ℝ)*θ ≤ π) : 0 < rect a b θ := by
  by_cases small : (a:ℝ)*b*θ ≤ π
  · exact rect_pos_first_lobe a b pos θlt ap bp small
  push_neg at small
  have b2 : 2≤b := by
    by_contra! h
    have beq : b=1 := by omega
    subst b
    simp only [Nat.cast_one, mul_one] at small
    linarith
  have bt : 0<(b:ℝ)*θ := by positivity
  let k := ⌈π / (2*((b:ℝ)*θ))⌉₊
  have kp : 0<k := Nat.ceil_pos.mpr (by positivity)
  have ub : π / (2*((b:ℝ)*θ)) ≤ (k:ℝ) := Nat.le_ceil _
  have lb : (k:ℝ) < π/(2*((b:ℝ)*θ))+1 := Nat.ceil_lt_add_one (by positivity)
  have ka : k ≤ a := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos]))
  have top := (div_le_iff₀ (by positivity)).mp ub
  have prev := (lt_div_iff₀ (by positivity : 0<2*((b:ℝ)*θ))).mp (show (k:ℝ)-1 < π/(2*((b:ℝ)*θ)) by linarith)
  have realb : (2:ℝ) ≤ b := by exact_mod_cast b2
  have smallx : (k:ℝ)*θ ≤ π/2 := by
    by_cases one : k=1
    · rw [one];simp only [Nat.cast_one,one_mul]
      linarith [mul_le_mul_of_nonneg_right realb pos.le]
    · have kk : 2≤k := by omega
      have realk : (2:ℝ)≤k := by exact_mod_cast kk
      have split : (k:ℝ) ≤ 2*((k:ℝ)-1) := by linarith
      have mul := mul_le_mul_of_nonneg_right split (show 0≤(b:ℝ)*θ by positivity)
      have add := mul_le_mul_of_nonneg_right realb (show 0≤(k:ℝ)*θ by positivity)
      nlinarith [pi_pos]
  have keq : ((k-1:ℕ):ℝ)+1=k := by exact_mod_cast (show k-1+1=k by omega)
  apply rect_pos_of_witness a b pos ha hb bp (k-1) (by omega)
  · rwa [keq]
  · rw [keq];nlinarith
  · rw [keq];nlinarith
#print axioms rect_pos
end ErdosPolynomial
