import TraceConvolution
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! §5. Exact logarithmic Fourier expansion, before any replacement of radii.
The argument uses the power series inside the unit disk, first for a single
reciprocal root and then for arbitrary multisets with multiplicity. -/
noncomputable section
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
open scoped ComplexConjugate

namespace Trinomial.FourierTrace

def pairTerm (z : ℂ) (j n : ℕ) : ℝ :=
  (z^(j+n)).re + ‖z‖^(2*min j n) * (z^((j-n)+(n-j))).re

private lemma re_cross (z : ℂ) {j n : ℕ} (h : n ≤ j) :
    (z^j * conj (z^n)).re = ‖z‖^(2*n) * (z^(j-n)).re := by
  have e : z^j = z^n * z^(j-n) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [e,mul_right_comm,Complex.mul_conj,Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq,norm_pow,← pow_mul,Nat.mul_comm n 2]

lemma pairTerm_eq (z : ℂ) (j n : ℕ) :
    pairTerm z j n = 2 * (z^j).re * (z^n).re := by
  have hs : (z^j * conj (z^n)).re = ‖z‖^(2*min j n) * (z^((j-n)+(n-j))).re := by
    rcases le_total n j with h|h
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h,add_zero,re_cross z h]
    · rw [min_eq_left h,Nat.sub_eq_zero_of_le h,zero_add,← re_cross z h,
        ← Complex.conj_re (z^j * _),map_mul,starRingEnd_self_apply,mul_comm]
  rw [pairTerm,← hs,pow_add,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma log_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => (z^j).re / j) (-Real.log ‖1-z‖) := by
  simpa only [Complex.div_natCast_re,Complex.neg_re,Complex.log_re]
    using Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)

theorem one_root {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    HasSum (fun j : ℕ => -(pairTerm z j n) / (2*j))
      (Real.log ‖1-z‖ * (z^n).re) := by
  have h := ((log_series hz).neg).mul_right (z^n).re
  rw [neg_neg] at h
  refine h.congr_fun ?_
  intro j
  rw [pairTerm_eq,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

def U (Z : Multiset ℂ) (n : ℕ) : ℝ :=
  (Z.map fun β => Real.log ‖1-β⁻¹‖ * (β⁻¹^n).re).sum

def seriesTerm (Z : Multiset ℂ) (n j : ℕ) : ℝ :=
  -(Z.map fun β => pairTerm β⁻¹ j n).sum / (2*j)

lemma expansion (Z : Multiset ℂ) (hz : ∀ β ∈ Z, 1 < ‖β‖) (n : ℕ) :
    HasSum (seriesTerm Z n) (U Z n) := by
  induction Z using Multiset.induction_on with
  | empty =>
    have e : seriesTerm 0 n = fun _ => 0 := by funext j; simp [seriesTerm]
    simp [U,e]
  | cons β Z ih =>
    have hb : ‖β⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hz β (Multiset.mem_cons_self _ _))
    have hs := (one_root hb n).add (ih (fun z h => hz z (Multiset.mem_cons_of_mem h)))
    have e : U (β ::ₘ Z) n = Real.log ‖1-β⁻¹‖ * (β⁻¹^n).re + U Z n := by simp [U]
    rw [e]
    refine hs.congr_fun ?_
    intro j
    simp [seriesTerm,add_div]
    ring

variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

theorem U_expansion (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (n : ℕ) :
    HasSum (seriesTerm (cpoly A).roots n) (U (cpoly A).roots n) :=
  expansion _ (fun _ hz => (open_annulus hr (side_eq ha hz)).1) n

/-- The logarithmic constant from the two evaluations, for either factor. -/
def offset (A : ℤ[X]) : ℝ :=
  Real.log (A.eval 1).natAbs - Real.log (A.eval 0).natAbs

private lemma log_evals (Z : Multiset ℂ) (hz : ∀ β ∈ Z, 1 < ‖β‖) :
    U Z 0 = Real.log (Z.map fun β => ‖1-β‖).prod -
      Real.log (Z.map fun β => ‖β‖).prod := by
  have h0 (β : ℂ) (h : 1 < ‖β‖) : 0 < ‖β‖ := by linarith
  have h1 (β : ℂ) (h : 1 < ‖β‖) : 0 < ‖1-β‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at h
    exact lt_irrefl _ h
  induction Z using Multiset.induction_on with
  | empty => simp [U]
  | cons β Z ih =>
    have hb := hz β (Multiset.mem_cons_self _ _)
    have hZ : ∀ z ∈ Z, 1 < ‖z‖ := fun _ h => hz _ (Multiset.mem_cons_of_mem h)
    have h₁ : 0 < (Z.map fun z => ‖1-z‖).prod := by
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨z,hz',rfl⟩ := Multiset.mem_map.mp hx
      exact h1 z (hZ z hz')
    have h₀ : 0 < (Z.map fun z => ‖z‖).prod := by
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨z,hz',rfl⟩ := Multiset.mem_map.mp hx
      exact h0 z (hZ z hz')
    have he : 1-β⁻¹ = (β-1)/β := by
      have : β ≠ 0 := norm_pos_iff.mp (h0 β hb)
      field_simp
    have hid : U (β ::ₘ Z) 0 = Real.log ‖1-β⁻¹‖ + U Z 0 := by simp [U]
    rw [hid,ih hZ,he,norm_div,norm_sub_rev β,Real.log_div (h1 β hb).ne' (h0 β hb).ne',
      Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
      Real.log_mul (h1 β hb).ne' h₁.ne',Real.log_mul (h0 β hb).ne' h₀.ne']
    ring

theorem U_zero (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    U (cpoly A).roots 0 = offset A := by
  rw [log_evals _ (fun _ hz => (open_annulus hr (side_eq ha hz)).1),
    offset,prod_norm A ha.monic 1,prod_norm A ha.monic 0]
  simp

lemma T_series (Z : Multiset ℂ) (hz : ∀ β ∈ Z, 1 < ‖β‖) :
    HasSum (fun j : ℕ => reciprocalTrace Z j / j) (-U Z 0) := by
  refine (expansion Z hz 0).neg.congr_fun ?_
  intro j
  by_cases hj : j = 0
  · simp [hj,seriesTerm]
  have hterm : (Z.map fun β => pairTerm β⁻¹ j 0).sum =
      2*(Z.map fun β => (β⁻¹^j).re).sum := by
    clear hz
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons β Z ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,ih]
      simp [pairTerm_eq,mul_add]
  rw [seriesTerm,hterm,reciprocalTrace,if_neg (by exact_mod_cast hj),Int.natAbs_natCast]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem first_log_identity (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    HasSum (fun j : ℕ => reciprocalTrace (cpoly A).roots j / j) (-offset A) := by
  rw [← U_zero hr ha]
  exact T_series _ (fun _ hz => (open_annulus hr (side_eq ha hz)).1)

def weight (n j : ℕ) : ℝ := kernel n j + kernel n (-(j:ℤ)) - 1/(j:ℝ)

theorem kernel_remainder (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (n : ℕ) :
    HasSum (fun j : ℕ => weight n j * reciprocalTrace (cpoly A).roots j)
      (convolution (reciprocalTrace (cpoly A).roots) n + offset A) := by
  have hs := (trace_summable (cpoly A).roots
    (fun _ hz => (open_annulus hr (side_eq ha hz)).1)).1
  have h := (conv_summable hs n).hasSum.nat_add_neg
  have hzero : reciprocalTrace (cpoly A).roots 0 = 0 := by simp [reciprocalTrace]
  rw [hzero,mul_zero,add_zero] at h
  have hh := h.sub (first_log_identity hr ha)
  rw [sub_neg_eq_add] at hh
  refine hh.congr_fun ?_
  intro j
  have hneg : reciprocalTrace (cpoly A).roots (-(j:ℤ)) = reciprocalTrace (cpoly A).roots j :=
    by simp [reciprocalTrace]
  rw [weight,hneg,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem weight_tail (n j : ℕ) (hj : n < j) :
    weight n j = (n:ℝ)^2 / (j*((j:ℝ)^2 - (n:ℝ)^2)) := by
  have h : (n:ℝ) < j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hs : 0 < (n:ℝ) + j := by positivity
  have hd : 0 < (j:ℝ)^2 - (n:ℝ)^2 := by nlinarith
  rw [weight,kernel,kernel,Int.cast_natCast,Int.cast_neg,Int.cast_natCast,sub_neg_eq_add,
    abs_of_neg (sub_neg.mpr h),abs_of_pos hs,neg_sub]
  have : 0 < (j:ℝ) - n := by linarith
  field_simp
  ring

#print axioms U_expansion
#print axioms first_log_identity
#print axioms kernel_remainder
#print axioms weight_tail
end Trinomial.FourierTrace
