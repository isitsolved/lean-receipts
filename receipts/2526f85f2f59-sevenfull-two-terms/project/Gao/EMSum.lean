import Gao.Function
import Gao.Remainder

/-! A finite Euler–Maclaurin identity, followed by passage to infinity.
We use an explicit primitive on each unit interval. -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Gao

def boundary (s x : ℝ) :=
  x ^ (1-s) / (s-1) + x ^ (-s) / 2 + s / 12 * x ^ (-s-1)

private def prim (s a x : ℝ) :=
  x ^ (1-s) / (1-s) - (x-a-1/2) * x ^ (-s)
  - s/2 * ((x-a)^2 - (x-a) + 1/6) * x ^ (-s-1)
  - (s*(s+1)/6) * bernoulliThree (x-a) * x ^ (-s-2)

private lemma prim_deriv {s a x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    HasDerivAt (prim s a) (emP s * bernoulliThree (x-a) * x ^ (-(s+3))) x := by
  have hr (p : ℝ) := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')
  have ht := (hasDerivAt_id' x).sub_const a
  have hb := (((ht.pow 3).sub (((ht.pow 2).const_mul 3).div_const 2)).add (ht.div_const 2))
  have h := ((((hr (1-s)).div_const (1-s)).sub ((ht.sub_const (1/2)).mul (hr (-s)))).sub
    (((((ht.pow 2).sub ht).add_const (1/6)).const_mul (s/2)).mul (hr (-s-1)))).sub
      ((hb.const_mul (s*(s+1)/6)).mul (hr (-s-2)))
  convert h using 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, emP, bernoulliThree]
  rw [show 1-s-1 = -s by ring, show -s-1-1 = -s-2 by ring,
    show -s-2-1 = -(s+3) by ring, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs.ne)]
  ring

private lemma prim_left {s a : ℝ} :
    prim s a a = -boundary s a + a ^ (-s) := by
  unfold prim boundary bernoulliThree
  rw [show 1 - s = -(s-1) by ring, div_neg]
  ring

private lemma prim_right {s a : ℝ} :
    prim s a (a+1) = -boundary s (a+1) := by
  unfold prim boundary bernoulliThree
  rw [show 1 - s = -(s-1) by ring, div_neg]
  ring

private lemma kernel_interval {q s a b : ℝ} (hq : 1 ≤ q) (hs : 1 < s)
    (ha : q ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (emKernel q 0 s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact (emKernel_integrable hq 0 (by linarith : -1 < s)).mono_set
    (fun x hx => ha.trans_lt hx.1)

theorem em_step {s q : ℝ} (hq : 1 ≤ q) (hs : 1 < s) (n : ℕ) :
    (q+n) ^ (-s) = boundary s (q+n) - boundary s (q+n+1)
      - emP s * ∫ x in (q+n)..(q+n+1), emKernel q 0 s x := by
  have hp : 0 < q + n := by positivity
  have h : (∫ x in (q+n)..(q+n+1), emP s * emKernel q 0 s x) =
      prim s (q+n) (q+n+1) - prim s (q+n) (q+n) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    · intro x hx
      exact (prim_deriv (a := q+n) hs (hp.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hf : Int.fract (x-q) = x-(q+n) := by
        rw [← Int.fract_sub_natCast (x-q) n, sub_sub]
        exact Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [emKernel, hf, pow_zero, mul_one, ← mul_assoc]
      exact prim_deriv hs (hp.trans hx.1)
    · exact (kernel_interval hq hs (by linarith [(Nat.cast_nonneg (α := ℝ) n)] : q ≤ q+n)
        (by linarith : q+n ≤ q+n+1)).const_mul _
  rw [intervalIntegral.integral_const_mul, prim_left, prim_right] at h
  linarith

theorem em_partial {s q : ℝ} (hq : 1 ≤ q) (hs : 1 < s) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i:ℝ)+q) ^ (-s) = boundary s q - boundary s (q+n)
      - emP s * ∫ x in q..(q+n), emKernel q 0 s x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : q ≤ q + n := by simp
    rw [Finset.sum_range_succ, ih, add_comm (n:ℝ) q, em_step hq hs n,
      Nat.cast_succ, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (kernel_interval hq hs le_rfl hn) (kernel_interval hq hs hn (by linarith : q+n ≤ q+n+1))]
    ring

lemma boundary_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (boundary s) atTop (𝓝 0) := by
  have h (t : ℝ) (ht : t < 0) : Tendsto (fun x : ℝ => x ^ t) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr ht)
  simpa [boundary] using (((h (1-s) (by linarith)).div_const (s-1)).add
    ((h (-s) (by linarith)).div_const 2)).add
      ((h (-s-1) (by linarith)).const_mul (s / 12))

theorem hurwitz_em_of_gt_one {q s : ℝ} (hq : 1 ≤ q) (hs : 1 < s) :
    (hurwitz q s).re = boundary s q + emRemainder q s := by
  have hsum : HasSum (fun n : ℕ => ((n:ℝ)+q) ^ (-s)) (hurwitz q s).re := by
    refine (Complex.hasSum_re (hasSum_hurwitz (zero_lt_one.trans_le hq)
      (s := s) hs)).congr_fun ?_
    intro n
    rw [zterm_real (by positivity), Complex.ofReal_re]
  have ht : Tendsto (fun n : ℕ => q + (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop q tendsto_natCast_atTop_atTop
  have hi := intervalIntegral_tendsto_integral_Ioi q
    (emKernel_integrable hq 0 (by linarith : -1 < s)) ht
  have h := ((tendsto_const_nhds (x := boundary s q)).sub
    ((boundary_tendsto hs).comp ht)).sub (hi.const_mul (emP s))
  have he := hsum.tendsto_sum_nat
  simp_rw [em_partial hq hs] at he
  simpa [emRemainder, emMoment, sub_eq_add_neg] using tendsto_nhds_unique he h

end Gao
