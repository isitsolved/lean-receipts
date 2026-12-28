import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Real-parameter Hurwitz zeta, constructed from the periodic Mathlib parameter.
The finite part is obtained by removing the singularity before restriction to ℝ. -/

noncomputable section
open Set Filter Topology Complex HurwitzZeta
namespace Gao

def cut (q : ℝ) : ℕ := ⌈q⌉₊ - 1
def base (q : ℝ) : ℝ := q - cut q

lemma base_mem {q : ℝ} (hq : 0 < q) : base q ∈ Ioc (0:ℝ) 1 := by
  have hp : 1 ≤ ⌈q⌉₊ := Nat.ceil_pos.mpr hq
  unfold base cut
  rw [Nat.cast_sub hp, Nat.cast_one]
  constructor
  · linarith [Nat.ceil_lt_add_one hq.le]
  · linarith [Nat.le_ceil q]

/-- The analytic summand at a positive real argument. -/
def zterm (x : ℝ) (s : ℂ) := Complex.exp (-s * (Real.log x : ℂ))

lemma zterm_eq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    zterm x s = 1 / (x : ℂ) ^ s := by
  rw [zterm, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le, one_div, ← Complex.exp_neg]
  congr 1
  ring

lemma zterm_real {x : ℝ} (hx : 0 < x) (s : ℝ) :
    zterm x s = ((x ^ (-s) : ℝ) : ℂ) := by
  rw [zterm, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

lemma diff_zterm (x : ℝ) : Differentiable ℂ (zterm x) := by
  unfold zterm
  fun_prop

/-- On 0 < a ≤ 1 the periodic representative is already the ordinary
Hurwitz zeta. Elsewhere we remove the first ⌈q⌉−1 terms. -/
def hurwitz (q : ℝ) (s : ℂ) : ℂ :=
  hurwitzZeta (base q : UnitAddCircle) s -
    ∑ k ∈ Finset.range (cut q), zterm (k + base q) s

theorem hasSum_hurwitz {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => zterm (n + q) s) (hurwitz q s) := by
  have hb := base_mem hq
  have ha : HasSum (fun n : ℕ => zterm (n + base q) s)
      (hurwitzZeta (base q : UnitAddCircle) s) := by
    refine (hasSum_hurwitzZeta_of_one_lt_re ⟨hb.1.le, hb.2⟩ hs).congr_fun ?_
    intro n
    rw [zterm_eq (by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hb.1)]
    push_cast
    rfl
  refine ((hasSum_nat_add_iff' (cut q)).mpr ha).congr_fun ?_
  intro n
  simp only [Nat.cast_add, base]
  congr 1
  ring

theorem hasSum_hurwitz_cpow {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / (n + q : ℂ) ^ s) (hurwitz q s) := by
  refine (hasSum_hurwitz hq hs).congr_fun ?_
  intro n
  rw [zterm_eq (by positivity)]
  push_cast
  rfl

/-- Multiplication by s-1, with the value at 1 given by the residue. -/
def poleRemoved (a : UnitAddCircle) : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * hurwitzZeta a s) 1 1

theorem diff_poleRemoved (a : UnitAddCircle) : Differentiable ℂ (poleRemoved a) := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (1:ℂ)) univ_mem).mp ⟨?_, ?_⟩
  · intro s hs
    have hn : s ≠ 1 := hs.2
    have h : DifferentiableAt ℂ (fun z => (z-1) * hurwitzZeta a z) s :=
      ((differentiableAt_id.sub_const _).mul (differentiableAt_hurwitzZeta a hn))
    exact (h.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hn] with z hz
      exact Function.update_of_ne hz _ _)).differentiableWithinAt
  · exact continuousAt_update_same.mpr (hurwitzZeta_residue_one a)

/-- The entire finite part ζ(s,q) − 1/(s−1), including s=1. -/
def regular (q : ℝ) (s : ℂ) : ℂ :=
  dslope (poleRemoved (base q : UnitAddCircle)) 1 s -
    ∑ k ∈ Finset.range (cut q), zterm (k + base q) s

theorem diff_regular (q : ℝ) : Differentiable ℂ (regular q) := by
  have hd : Differentiable ℂ (dslope (poleRemoved (base q : UnitAddCircle)) 1) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
      (diff_poleRemoved _).differentiableOn)
  unfold regular
  exact hd.sub (Differentiable.fun_sum fun i _ => diff_zterm _)

theorem regular_eq (q : ℝ) {s : ℂ} (hs : s ≠ 1) :
    regular q s = hurwitz q s - 1 / (s - 1) := by
  unfold regular hurwitz
  rw [dslope_of_ne _ hs, slope_def_field, poleRemoved, Function.update_self,
    Function.update_of_ne hs]
  rw [sub_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs), sub_right_comm]

theorem analyticAt_hurwitz (q : ℝ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (hurwitz q) s := by
  have ha := (diff_regular q).analyticAt s
  have hb : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) s :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)
  refine (ha.add hb).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  simp [regular_eq q (show z ≠ 1 from hz)]

theorem regular_add_one {q : ℝ} (hq : 0 < q) :
    regular (q+1) = fun s => regular q s - zterm q s := by
  have hd : Differentiable ℂ (fun s => regular q s - zterm q s) :=
    (diff_regular q).sub (diff_zterm q)
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
    (fun s _ => (diff_regular _).analyticAt s) (fun s _ => hd.analyticAt s)
    (z₀ := 2) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num))] with s hs
  have ht : 1 < s.re := hs
  have hn : s ≠ 1 := by rintro rfl; simp at ht
  have ha := (hasSum_nat_add_iff' 1).mpr (hasSum_hurwitz hq ht)
  have hb : HasSum (fun n : ℕ => zterm (n + (q+1)) s) (hurwitz q s - zterm q s) := by
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at ha
    refine ha.congr_fun ?_
    intro n
    push_cast
    congr 1
    ring
  change regular (q+1) s = regular q s - zterm q s
  rw [regular_eq _ hn, regular_eq _ hn, (hasSum_hurwitz (by linarith : 0 < q+1) ht).unique hb]
  ring

theorem regular_real {q : ℝ} (hq : 0 < q) (s : ℝ) : (regular q s).im = 0 := by
  have h : (fun x : ℝ => (regular q x).im) = (fun _ => 0) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ)
      (fun x _ => ((diff_regular q).analyticAt _).im_ofReal)
      (fun _ _ => analyticAt_const) (z₀ := 2) ?_
    filter_upwards [lt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with x hx
    have hx' : 1 < (x : ℂ).re := hx
    have hn : (x : ℂ) ≠ 1 := by exact_mod_cast (show 1 < x from hx).ne'
    have hh := Complex.hasSum_im (hasSum_hurwitz hq hx')
    have hz : HasSum (fun _ : ℕ => (0 : ℝ)) (hurwitz q x).im := by
      refine hh.congr_fun ?_
      intro n
      simp [zterm_real (show 0 < (n:ℝ) + q by positivity)]
    change (regular q x).im = 0
    have hr : (1:ℂ) / ((x:ℂ) - 1) = ((1 / (x-1) : ℝ) : ℂ) := by push_cast; rfl
    rw [regular_eq q hn, Complex.sub_im, hz.unique hasSum_zero, hr, Complex.ofReal_im, sub_zero]
  exact congrFun h s

theorem hurwitz_real {q : ℝ} (hq : 0 < q) {s : ℝ} (hs : s ≠ 1) :
    (hurwitz q s).im = 0 := by
  have h := regular_real hq s
  rw [regular_eq q (show (s : ℂ) ≠ 1 by exact_mod_cast hs)] at h
  have hr : (1:ℂ) / ((s:ℂ) - 1) = ((1 / (s-1) : ℝ) : ℂ) := by push_cast; rfl
  simpa [hr] using h

end Gao
