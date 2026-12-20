import B26.Partitions

namespace B26
noncomputable section
open Finset

private lemma assemble {a b c s X Y Z x y z u v w t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s) (he : s = a+b+c)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hx : s * X^2 = a*x^2 + (s-a)*u^2)
    (hy : s * Y^2 = b*y^2 + (s-b)*v^2)
    (hz : s * Z^2 = c*z^2 + (s-c)*w^2)
    (ht : s*t ≤ a*(x*v*w) + b*(u*y*w) + c*(u*v*z)) : t ≤ X * Y * Z := by
  apply le_of_mul_le_mul_left _ hs
  refine ht.trans ?_
  have h := site_bound ha hb hc x u y v z w
  rw [← he, show b+c = s-a by linarith, show a+c = s-b by linarith,
      show a+b = s-c by linarith, ← hx, ← hy, ← hz] at h
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = s * (a*x*v*w + b*u*y*w + c*u*v*z)^2 := by ring
    _ ≤ _ := h
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι]

/-- A sharp trilinear estimate for arbitrary coefficients on the fixed-size
subsets of a finite set. Only the support restrictions are needed. -/
theorem mean_bound (U : Finset ι) (a b c : ℕ) (f g h : Finset ι → ℝ)
    (he : U.card = a+b+c) (hf : Supported U a f) (hg : Supported U b g)
    (hh : Supported U c h) :
    factor U.card a b c * triple U f g h ≤ rms U a f * rms U b g * rms U c h := by
  induction U using Finset.induction_on generalizing a b c f g h with
  | empty =>
    simp only [card_empty] at he
    obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    simpa [rms, triple, energy, weight, factor, Real.sqrt_sq_eq_abs, abs_mul] using
      (le_abs_self (f ∅ * g ∅ * h ∅))
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi] at he
    have he' : (U.card:ℝ)+1 = (a:ℝ)+b+c := by exact_mod_cast he
    apply assemble (by positivity) (by positivity) (by positivity) (by positivity)
      he' (rms_nn ..) (rms_nn ..) (rms_nn ..) (rms_insert hi hf)
      (rms_insert hi hg) (rms_insert hi hh)
    rw [card_insert_of_notMem hi, triple_insert hi, ← mul_assoc, mul_add, mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · cases a with
      | zero =>
        have e : triple U (takeSite i f) g h = 0 := by
          refine sum_eq_zero fun s hs => sum_eq_zero fun t _ => ?_
          simp [hf.zero_take s (mem_powerset.mp hs)]
        simp [e]
      | succ a =>
        rw [factor_left, mul_assoc]
        simp only [Nat.succ_sub_one, Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left
          (ih a b c _ _ _ (by omega) (hf.take hi) hg.skip hh.skip) (by positivity)
    · cases b with
      | zero =>
        have e : triple U f (takeSite i g) h = 0 := by
          refine sum_eq_zero fun s _ => sum_eq_zero fun t ht => ?_
          simp [hg.zero_take t ((mem_powerset.mp ht).trans sdiff_subset)]
        simp [e]
      | succ b =>
        rw [factor_mid, mul_assoc]
        simp only [Nat.succ_sub_one, Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left
          (ih a b c _ _ _ (by omega) hf.skip (hg.take hi) hh.skip) (by positivity)
    · cases c with
      | zero =>
        have e : triple U f g (takeSite i h) = 0 := by
          refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
          simp [hh.zero_take ((U \ s) \ t) (sdiff_subset.trans sdiff_subset)]
        simp [e]
      | succ c =>
        rw [factor_right, mul_assoc]
        simp only [Nat.succ_sub_one, Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left
          (ih a b c _ _ _ (by omega) hf.skip hg.skip (hh.take hi)) (by positivity)
end
end B26
