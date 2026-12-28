import QiInflection

open Set Real Filter
open scoped Topology
noncomputable section
namespace QiArc
set_option maxHeartbeats 2300000

theorem F_sign (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (deriv (deriv (L n)) x < 0 ↔ F n x < 0) ∧
    (0 < deriv (deriv (L n)) x ↔ 0 < F n x) ∧
    (deriv (deriv (L n)) x = 0 ↔ F n x = 0) := by
  have he := Epos n x
  have hu := unonneg n x
  have hp : 0 < (2*(n:ℝ)+1)/(x^2*(1+U n x)^2*E n x) := by positivity
  rw [relation n hx]
  exact ⟨⟨fun h => neg_of_mul_neg_right h hp.le, fun h => mul_neg_of_pos_of_neg hp h⟩, mul_pos_iff_of_pos_left hp,
    by simp [hp.ne']⟩

theorem ldiff (n : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (L n)) x := by
  have hu := unonneg n x
  have h := uder n hx
  have hd : DifferentiableAt ℝ
      (fun y => -(2*(n:ℝ)+1)*U n y / (y*(1+U n y))) x :=
    ((h.const_mul (-(2*(n:ℝ)+1))).div ((hasDerivAt_id' x).mul (h.const_add 1))
      (show x*(1+U n x) ≠ 0 by positivity)).differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (lder n hy).deriv

theorem F_positive_somewhere (n : ℕ) : ∃ x : ℝ, 1 < x ∧ 0 < F n x := by
  have hu : 0 < U n 1 := by
    have he := mrec n 1
    rw [eq_div_iff (by positivity)] at he
    unfold U A
    have hp := mul_pos (show 0 < 2*(n:ℝ)+1 by positivity) (sub_pos.mpr (mlt n 1))
    linear_combination hp - he
  have hl : deriv (L n) 1 < 0 := by
    rw [(lder n zero_lt_one).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hu) (by positivity)
  have hl' : 0 < -deriv (L n) 1 := neg_pos.mpr hl
  let y := 1 + (2*(n:ℝ)+1)/(-deriv (L n) 1)
  have hy : 1 < y := lt_add_of_pos_right _ (by positivity)
  have hy' : 0 < y := by linarith
  have him : -(2*(n:ℝ)+1)/y < deriv (L n) y := by
    have hv := unonneg n y
    rw [(lder n hy').deriv]
    field_simp
    linarith [show 0 < 2*(n:ℝ)+1 by positivity]
  have hs : deriv (L n) 1 < -(2*(n:ℝ)+1)/y := by
    rw [lt_div_iff₀ hy']
    have he : (-deriv (L n) 1) * (y-1) = (2*(n:ℝ)+1) := by
      unfold y
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hl'.ne']
    linarith
  have hc : ContinuousOn (deriv (L n)) (Icc 1 y) :=
    fun _ hx => (ldiff n (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (deriv (L n)) (Ioo 1 y) :=
    fun _ hx => (ldiff n (zero_lt_one.trans hx.1)).differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (deriv (L n)) hy hc hd
  refine ⟨x,hx.1,(F_sign n (zero_lt_one.trans hx.1)).2.1.mp ?_⟩
  rw [he]
  exact div_pos (sub_pos.mpr (hs.trans him)) (sub_pos.mpr hy)

/-- Existence, uniqueness and signs on both sides of the inflection point. -/
theorem arctan_inflection (n : ℕ) :
    ∃ ξ : ℝ, 1 < ξ ∧ deriv (deriv (L n)) ξ = 0 ∧
      (∀ x ∈ Ioo 0 ξ, deriv (deriv (L n)) x < 0) ∧
      (∀ x ∈ Ioi ξ, 0 < deriv (deriv (L n)) x) ∧
      (∀ x ∈ Ioi (0:ℝ), deriv (deriv (L n)) x = 0 → x = ξ) := by
  obtain ⟨x,hx,hfx⟩ := F_positive_somewhere n
  have h₁ := (F_sign n zero_lt_one).1.mp (seventh_deriv n zero_lt_one le_rfl)
  obtain ⟨ξ,hξ,he⟩ := intermediate_value_Icc hx.le (cF n).continuousOn
    (show (0:ℝ) ∈ Icc (F n 1) (F n x) from ⟨h₁.le,hfx.le⟩)
  have hξ' : 1 < ξ := lt_of_le_of_ne hξ.1 (by intro h; rw [← h] at he; exact h₁.ne he)
  have hneg (z : ℝ) (hz : z ∈ Ioo 0 ξ) : deriv (deriv (L n)) z < 0 := by
    rcases le_or_gt z 1 with h|h
    · exact seventh_deriv n hz.1 h
    · exact (F_sign n hz.1).1.mpr ((Fmono n h.le hξ.1 hz.2).trans_eq he)
  have hpos (z : ℝ) (hz : z ∈ Ioi ξ) : 0 < deriv (deriv (L n)) z := by
    have hz' := lt_trans hξ' hz
    exact (F_sign n (zero_lt_one.trans hz')).2.1.mpr
      (he.symm.trans_lt (Fmono n hξ.1 hz'.le hz))
  refine ⟨ξ,hξ',(F_sign n (zero_lt_one.trans hξ')).2.2.mpr he,hneg,hpos,?_⟩
  intro z hz h
  rcases lt_trichotomy z ξ with hlt|heq|hgt
  · exact False.elim ((hneg z ⟨hz,hlt⟩).ne h)
  · exact heq
  · exact False.elim ((hpos z hgt).ne' h)

end QiArc
#print axioms QiArc.arctan_inflection

