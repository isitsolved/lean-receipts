import B26.PairBound

/-! Symmetry, monotonicity and the binomial form of the Yang coefficient. -/
namespace B26
noncomputable section

def yang (a b c : ℕ) : ℝ :=
  fac (a+b) * fac (a+c) * fac (b+c) / (fac a * fac b * fac c * fac (a+b+c))

lemma yang_pos (a b c : ℕ) : 0 < yang a b c :=
  div_pos (mul_pos (mul_pos (fac_pos _) (fac_pos _)) (fac_pos _))
    (mul_pos (mul_pos (mul_pos (fac_pos _) (fac_pos _)) (fac_pos _)) (fac_pos _))

lemma yang_swap (a b c : ℕ) : yang a b c = yang b a c := by
  unfold yang
  rw [Nat.add_comm b a]
  ring

lemma yang_step (a b c : ℕ) : yang a b c ≤ yang (a+1) b c := by
  have e : yang (a+1) b c =
      yang a b c * (((a:ℝ)+b+1)*(a+c+1) / ((a+1)*(a+b+c+1))) := by
    unfold yang
    rw [show a+1+b = a+b+1 by omega, show a+1+c = a+c+1 by omega,
        show a+b+1+c = a+b+c+1 by omega]
    simp only [fac_succ, Nat.cast_add]
    rw [div_mul_div_comm]
    congr 1 <;> ring
  rw [e]
  apply le_mul_of_one_le_right (yang_pos ..).le
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [show 0 ≤ (b:ℝ)*c by positivity]

lemma yang_mono {a b i j : ℕ} (c : ℕ) (hi : a ≤ i) (hj : b ≤ j) :
    yang a b c ≤ yang i j c := by
  have h : ∀ b, Monotone fun a => yang a b c :=
    fun b => monotone_nat_of_le_succ fun a => yang_step a b c
  refine (h b hi).trans ?_
  change yang i b c ≤ _
  rw [yang_swap i b, yang_swap i j]
  exact h i hj

lemma choose_fac (a b : ℕ) :
    ((a+b).choose a : ℝ) = fac (a+b) / (fac a * fac b) := by
  apply (eq_div_iff (mul_pos (fac_pos _) (fac_pos _)).ne').2
  rw [← mul_assoc]
  unfold fac
  have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at e
  exact_mod_cast e

theorem yang_choose (a b c : ℕ) :
    yang a b c = ((a+b).choose a : ℝ) * ((a+c).choose a : ℝ) /
      ((a+b+c).choose a : ℝ) := by
  rw [show a+b+c = a+(b+c) by omega, choose_fac, choose_fac, choose_fac]
  unfold yang
  rw [Nat.add_assoc a b c]
  have ha := fac_pos a
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos (a+(b+c))
  have hbc := fac_pos (b+c)
  field_simp

lemma yang_weights {d a b c : ℕ} (he : d = a+b+c) :
    (factor d a b c)^2 * yang a b c = weight d a * weight d b * weight d c := by
  unfold factor yang weight
  rw [show d-a = b+c by omega, show d-b = a+c by omega, show d-c = a+b by omega, ← he]
  have ha := fac_pos a
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos d
  field_simp

variable {ι : Type*} [DecidableEq ι]

theorem pair_bound (U : Finset ι) (a b c : ℕ) (f g h : Finset ι → ℝ)
    (he : U.card = a+b+c) (hf : Supported U a f) (hg : Supported U b g)
    (hh : Supported U c h) (ht : 0 ≤ triple U f g h) :
    triple U f g h ^ 2 ≤ yang a b c * energy U f * energy U g * energy U h := by
  have H := pow_le_pow_left₀ (mul_nonneg (factor_pos ..).le ht)
    (mean_bound U a b c f g h he hf hg hh) 2
  simp only [mul_pow,rms_sq] at H
  apply le_of_mul_le_mul_left _ (pow_pos (factor_pos U.card a b c) 2)
  refine H.trans (le_of_eq ?_)
  simp only [← mul_assoc, yang_weights he]
  ring

end
end B26
