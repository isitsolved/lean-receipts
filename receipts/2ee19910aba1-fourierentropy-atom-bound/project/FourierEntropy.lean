import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy for normalized absolute values in finite Fourier analysis

MathOverflow 490919, equation (2), and IsItSolved IIS-L-28980.
Both probability laws use absolute values to the first power.
The pointwise argument is the finite Fourier case of the primary uncertainty
principle of Avi Wigderson and Yuval Wigderson, arXiv:2006.11206, Theorem 2.3.
-/

noncomputable section
open Finset
namespace FourierEntropy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy in nats. The summand vanishes at zero. -/
def entropy (p : α → ℝ) : ℝ := ∑ x, p x * (-Real.log (p x))

/-- The sum of the absolute values. -/
def mass (f : α → ℂ) : ℝ := ∑ x, ‖f x‖

/-- Absolute values divided by their sum. -/
def law (f : α → ℂ) (x : α) : ℝ := ‖f x‖ / mass f

theorem mass_pos {f : α → ℂ} (hf : f ≠ 0) : 0 < mass f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  exact sum_pos' (fun _ _ => norm_nonneg _) ⟨x, mem_univ x, norm_pos_iff.mpr hx⟩

theorem law_nonneg (f : α → ℂ) (x : α) : 0 ≤ law f x :=
  div_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

theorem sum_law {f : α → ℂ} (hf : f ≠ 0) : ∑ x, law f x = 1 := by
  simp only [law, ← Finset.sum_div]
  exact div_self (mass_pos hf).ne'

theorem entropy_lower {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {N : ℝ} (hN : 0 < N) (h : ∀ x, p x ≤ 1 / N) :
    Real.log N ≤ entropy p := by
  calc
    Real.log N = ∑ x, p x * Real.log N := by rw [← sum_mul, hs, one_mul]
    _ ≤ entropy p := by
      refine sum_le_sum fun x _ => ?_
      rcases (hp x).eq_or_lt with hx | hx
      · simp [← hx]
      · have hh := Real.log_le_log hx (h x)
        rw [Real.log_div one_ne_zero hN.ne', Real.log_one, zero_sub] at hh
        exact mul_le_mul_of_nonneg_left (by linarith) hx.le

/-- The product law of independent draws. -/
def joint (p : α → ℝ) (q : β → ℝ) (z : α × β) : ℝ := p z.1 * q z.2

theorem sum_joint {p : α → ℝ} {q : β → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    ∑ z, joint p q z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint, ← mul_sum, hq, mul_one, hp]

theorem entropy_joint {p : α → ℝ} {q : β → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    entropy (joint p q) = entropy p + entropy q := by
  have expand (a b : ℝ) :
      a * b * (-Real.log (a * b)) =
        a * (-Real.log a) * b + a * (b * (-Real.log b)) := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [Real.log_mul ha hb]
    ring
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [joint, expand, sum_add_distrib, ← mul_sum, hq, mul_one]
  rw [← sum_mul, hp, one_mul]

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized Fourier transform, indexed by all complex characters. -/
def fourier (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ y, f y * χ (-y)

theorem inversion (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, fourier f χ * χ x = (Fintype.card G : ℂ) * f x := by
  classical
  calc
    _ = ∑ y, f y * ∑ χ : AddChar G ℂ, χ (x - y) := by
      simp only [fourier, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul, add_comm (-y), sub_eq_add_neg]
    _ = _ := by
      simp [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_comm]

theorem fourier_ne_zero {f : G → ℂ} (hf : f ≠ 0) : fourier f ≠ 0 := by
  intro h
  apply hf
  funext x
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e := (inversion f x).symm
  rw [h] at e
  exact (mul_eq_zero.mp (show (Fintype.card G : ℂ) * f x = 0 by simpa using e)).resolve_left hN

theorem forward_bound (f : G → ℂ) (χ : AddChar G ℂ) : ‖fourier f χ‖ ≤ mass f := by
  unfold fourier
  refine (norm_sum_le _ _).trans ?_
  simp [mass, AddChar.norm_apply]

theorem inverse_bound (f : G → ℂ) (x : G) :
    (Fintype.card G : ℝ) * ‖f x‖ ≤ mass (fourier f) := by
  rw [← Complex.norm_natCast, ← norm_mul, ← inversion]
  refine (norm_sum_le _ _).trans ?_
  simp [mass, AddChar.norm_apply]

/-- Each atom of the independent product law has mass at most the reciprocal group order. -/
theorem atom_bound {f : G → ℂ} (hf : f ≠ 0) (x : G) (χ : AddChar G ℂ) :
    law f x * law (fourier f) χ ≤ 1 / (Fintype.card G : ℝ) := by
  have hN : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold law
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (mass_pos hf)
    (mass_pos (fourier_ne_zero hf))) hN, one_mul, mul_comm _ (Fintype.card G : ℝ),
    ← mul_assoc, mul_comm (mass f)]
  exact mul_le_mul (inverse_bound f x) (forward_bound f χ) (norm_nonneg _)
    (mass_pos (fourier_ne_zero hf)).le

/-- Entropic uncertainty for every nonzero complex-valued function. -/
theorem uncertainty {f : G → ℂ} (hf : f ≠ 0) :
    Real.log (Fintype.card G : ℝ) ≤ entropy (law f) + entropy (law (fourier f)) := by
  have h := sum_law hf
  have h' := sum_law (fourier_ne_zero hf)
  rw [← entropy_joint h h']
  refine entropy_lower (p := joint (law f) (law (fourier f))) ?_ (sum_joint h h')
    (Nat.cast_pos.mpr Fintype.card_pos) ?_
  · exact fun z => mul_nonneg (law_nonneg f z.1) (law_nonneg (fourier f) z.2)
  · exact fun z => atom_bound hf z.1 z.2

/-- Equation (2) with its original probability law on the group. -/
theorem probability_uncertainty (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1) :
    let q := law (fourier (fun x => (μ x : ℂ)))
    entropy μ + entropy q = entropy (joint μ q) ∧
    Real.log (Fintype.card G : ℝ) ≤ entropy (joint μ q) := by
  let f : G → ℂ := fun x => (μ x : ℂ)
  have hn (x : G) : ‖f x‖ = μ x := by simp [f, Real.norm_eq_abs, abs_of_nonneg (hμ x)]
  have hm : mass f = 1 := by simpa only [mass, hn] using hs
  have hf : f ≠ 0 := by
    intro h
    simp [h, mass] at hm
  have he : law f = μ := by funext x; rw [law, hn, hm, div_one]
  have hj := entropy_joint hs (sum_law (fourier_ne_zero hf))
  refine ⟨hj.symm, hj.symm ▸ ?_⟩
  simpa only [he] using uncertainty hf

open scoped Classical

/-- The support as a finite set. -/
def supp (f : α → ℂ) : Finset α := univ.filter (fun x => f x ≠ 0)

theorem supp_pos {f : α → ℂ} (hf : f ≠ 0) : 0 < ((supp f).card : ℝ) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩)

theorem entropy_upper {f : α → ℂ} (hf : f ≠ 0) :
    entropy (law f) ≤ Real.log ((supp f).card : ℝ) := by
  let k : ℝ := (supp f).card
  have hk : 0 < k := supp_pos hf
  have hs : ∑ x ∈ supp f, law f x = 1 := by
    rw [supp, sum_filter_of_ne, sum_law hf]
    intro x _ hx hfx
    exact hx (by simp [law, hfx])
  calc
    entropy (law f) = ∑ x ∈ supp f, law f x * (-Real.log (law f x)) := by
      symm
      apply sum_filter_of_ne
      intro x _ hx hfx
      exact hx (by simp [law, hfx])
    _ ≤ ∑ x ∈ supp f, (law f x * Real.log k + (k⁻¹ - law f x)) := by
      refine sum_le_sum fun x hx => ?_
      have hp : 0 < law f x :=
        div_pos (norm_pos_iff.mpr (mem_filter.mp hx).2) (mass_pos hf)
      have ht := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hk) hp)
      rw [Real.log_div (inv_pos.mpr hk).ne' hp.ne', Real.log_inv] at ht
      have hh := mul_le_mul_of_nonneg_right ht hp.le
      rw [sub_mul (k⁻¹ / law f x), div_mul_cancel₀ _ hp.ne', one_mul] at hh
      linarith only [hh]
    _ = Real.log k := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hs,
        one_mul, show ((supp f).card : ℝ) * k⁻¹ = 1 from mul_inv_cancel₀ hk.ne',
        sub_self, add_zero]

/-- Equation (1) follows by bounding both entropies by log support size. -/
theorem support_uncertainty {f : G → ℂ} (hf : f ≠ 0) :
    Fintype.card G ≤ (supp f).card * (supp (fourier f)).card := by
  have hg := fourier_ne_zero hf
  have h := (uncertainty hf).trans (add_le_add (entropy_upper hf) (entropy_upper hg))
  rw [← Real.log_mul (supp_pos hf).ne' (supp_pos hg).ne',
    Real.log_le_log_iff (Nat.cast_pos.mpr Fintype.card_pos)
      (mul_pos (supp_pos hf) (supp_pos hg)), ← Nat.cast_mul] at h
  exact Nat.cast_le.mp h

end FourierEntropy
