import LocalBlock8

/-! Up to weighted order e-1, addition does not carry into another layer.
This gives a product identity truncated at any k < e. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8
variable {p e h i j k x y : ℕ} {a b : ℤ} {A B : ℤ[X]} [Fact p.Prime]

lemma part_sum_low {ι : Type*} {S : Finset ι} {f : ι → ℤ}
    (hk : k < e) (hlo : ∀ t ∈ S, f t ≠ 0 → x ≤ wt p e h i (f t)) :
    part p e h (x+k) i (∑ t ∈ S, f t) = ∑ t ∈ S, part p e h (x+k) i (f t) := by
  by_cases hex : ∃ r, x+k = h*i + e*r
  · obtain ⟨r,hr⟩ := hex
    apply part_sum (Nat.zero_le k |>.trans_lt hk)
    intro t ht hn
    have hbound := hlo t ht hn
    unfold wt at hbound ⊢
    by_cases hv : r ≤ padicValInt p (f t)
    · have := Nat.mul_le_mul_left e hv
      omega
    have hh := Nat.mul_le_mul_left e (show padicValInt p (f t)+1 ≤ r by omega)
    rw [Nat.mul_succ] at hh
    omega
  · have hz : ∀ a, part p e h (x+k) i a = 0 := by
      intro a
      by_contra hn
      exact hex ⟨_, (part_ne_iff.mp hn).2.symm⟩
    simp [hz]

lemma part_mul_sum (hx : a ≠ 0 → x ≤ wt p e h i a) (hy : b ≠ 0 → y ≤ wt p e h j b) :
    part p e h (x+y+k) (i+j) (a*b) = ∑ ij ∈ antidiagonal k,
      part p e h (x+ij.1) i a * part p e h (y+ij.2) j b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (hx ha)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (hy hb)
  have hz (l m : ℕ) (hne : (l,m) ≠ (r,s)) :
      part p e h (x+l) i a * part p e h (y+m) j b = 0 := by
    by_cases hl : l = r
    · have hm : m ≠ s := fun hm => hne (Prod.ext hl hm)
      simp [part, hs, hm.symm]
    simp [part, hr, Ne.symm hl]
  by_cases heq : r+s=k
  · rw [Finset.sum_eq_single_of_mem (r,s) (mem_antidiagonal.mpr heq)]
    · simp only [part, wt_mul ha hb, hr, hs, if_true, digit_mul ha hb]
      rw [if_pos (by omega)]
    · exact fun ⟨l,m⟩ _ hne => hz l m hne
  rw [part, wt_mul ha hb, hr, hs, if_neg (by omega)]
  symm
  apply Finset.sum_eq_zero
  rintro ⟨l,m⟩ hlm
  apply hz
  rintro hle
  rw [hle] at hlm
  exact heq (mem_antidiagonal.mp hlm)

lemma form_mul_low (hk : k < e) (hx : Lower p e h x A) (hy : Lower p e h y B) :
    form p e h (x+y+k) (A*B) = ∑ ij ∈ antidiagonal k,
      form p e h (x+ij.1) A * form p e h (y+ij.2) B := by
  ext n
  rw [coeff_form, coeff_mul, part_sum_low hk, finsetSum_coeff]
  · simp only [coeff_mul, coeff_form]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have hij' : i+j=n := mem_antidiagonal.mp hij
    rw [← hij']
    exact part_mul_sum (hx i) (hy j)
  · rintro ⟨i,j⟩ hij hn
    have hij' : i+j=n := mem_antidiagonal.mp hij
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    rw [← hij', wt_mul ha hb]
    exact Nat.add_le_add (hx i ha) (hy j hb)

end Trinomial.LocalBlock8

