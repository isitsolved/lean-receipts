import B26.Transfer

/-!
The sharp unrestricted parity reduction. All bounds here concern the
signed exterior product with arbitrary complex coefficients.
-/
namespace B26.Fock
open Finset Balance
noncomputable section
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

omit [LinearOrder ι] in
lemma sq_zero {y : State ι} (h : sq y = 0) : y = 0 := by
  rw [sq_eq] at h
  funext i
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖y j‖)).mp h i (mem_univ _)
  simpa using he

/-- The transfer estimate for adjacent cuts, valid in both parities. -/
theorem transfer {p q : ℕ} {B : ℝ} (hpq : p+1+q ≤ Fintype.card ι)
    (hb : 0 ≤ B) (prev : Bound ι p (q+1) B) :
    Bound ι (p+1) q (B * (((p:ℝ)+1+q)*((Fintype.card ι : ℝ)-q) /
      (((p:ℝ)+1)*(Fintype.card ι:ℝ)))) := by
  intro x y hx hy
  have hm : (0:ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hq : (q:ℝ) < Fintype.card ι := by exact_mod_cast (by omega : q < Fintype.card ι)
  have hP : 0 < (p:ℝ)+1 := by positivity
  have hX := sq_nn x
  rcases (sq_nn y).eq_or_lt with hY | hY
  · have hy0 := sq_zero hY.symm
    have hz : wedge x y = 0 := by subst y; funext s; simp [wedge]
    rw [hz, ← hY,mul_zero]
    simp [sq,ip]
  let μ := ((p:ℝ)+1) * sq x / (Fintype.card ι:ℝ)
  let z := wedge x y
  have hz := wedge_deg hx hy
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have htr : ∑ i, sq (lower (unitVec i) x) = (Fintype.card ι:ℝ)*μ := by
    simp_rw [lower_unit]
    rw [ann_trace hx, Nat.cast_add, Nat.cast_one]
    unfold μ; field_simp
  have htr' : 0 < ∑ i, sq (raise (unitVec i) y) := by
    simp_rw [raise_unit]
    rw [cre_trace hy]
    exact mul_pos (sub_pos.mpr hq) hY
  have H := balanced _ _ _ _ (mul_nonneg hb hμ) (lower_quad x) (raise_quad y)
    (lower_quad z) (term_quad x y z) (fun _ => sq_nn _) (fun _ => sq_nn _)
    htr htr' (local_step hx hy prev z)
  simp only [lower_unit,raise_unit,term_trace hx,cre_trace hy] at H
  unfold z at H
  rw [ann_trace hz] at H
  simp only [Nat.cast_add,Nat.cast_one] at H
  change (((p:ℝ)+1)*sq (wedge x y))^2 ≤ _ at H
  rcases (sq_nn (wedge x y)).eq_or_lt with h|h
  · rw [← h]
    have := sub_pos.mpr hq
    positivity
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hP 2) h)
  calc
    _ = (((p:ℝ)+1)*sq (wedge x y))^2 := by ring
    _ ≤ _ := H
    _ = _ := by unfold μ; field_simp

private lemma ratio (a b c : ℕ) :
    yang (a+1) b c =
      yang a b c * (((a:ℝ)+b+1)*(a+c+1) / ((a+1)*(a+b+c+1))) := by
  unfold yang
  rw [show a+1+b = a+b+1 by omega,show a+1+c = a+c+1 by omega,
      show a+b+1+c = a+b+c+1 by omega]
  simp only [fac_succ, Nat.cast_add]
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem odd_to_even {a b c : ℕ}
    (hm : Fintype.card ι = 2*(a+1+b+c))
    (h : Bound ι (2*a+1) (2*b+1) (yang a b c)) :
    Bound ι (2*(a+1)) (2*b) (yang (a+1) b c) := by
  have T := transfer (p := 2*a+1) (q := 2*b) (by omega : 2*a+1+1+2*b ≤ Fintype.card ι)
    (yang_pos a b c).le h
  rw [show 2*a+1+1=2*(a+1) by omega,hm] at T
  rw [ratio]
  convert T using 2
  push_cast
  field_simp
  ring

/-- With the physical space and total particle number held fixed, the
catalogue upper bound at K = 2k−1 implies the one at K = 2k. -/
theorem catalogue_step {m n k : ℕ} (hm : Fintype.card ι = 2*m) (hn : n ≤ m)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : Bound ι (2*k-1) (2*n-(2*k-1)) (catalogue m n (2*k-1))) :
    Bound ι (2*k) (2*n-2*k) (catalogue m n (2*k)) := by
  rw [← yang_catalogue hn (by omega),show (2*k-1)/2=k-1 by omega,
    show (2*n-(2*k-1))/2=n-k by omega, show 2*n-(2*k-1)=2*(n-k)+1 by omega,
    show 2*k-1=2*(k-1)+1 by omega] at h
  have H := odd_to_even (by omega : Fintype.card ι = 2*(k-1+1+(n-k)+(m-n))) h
  rw [show k-1+1=k by omega] at H
  rw [← yang_catalogue hn (by omega), show 2*k/2=k by omega,
    show (2*n-2*k)/2=n-k by omega,show 2*n-2*k=2*(n-k) by omega]
  exact H
end
end B26.Fock
