import TanCoeffs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
noncomputable section
open Real Finset Set Filter Topology
namespace TanTail

def Expansion (u : ℕ → ℝ) (p : ℕ → ℕ) (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, |x| < R → HasSum (fun k => u k * x^(p k)) (f x)

lemma mono_bound {s r : ℝ} (hr : 0 < r) (hs : r < s)
    (m : ℕ) : (m:ℝ)*r^(m-1) ≤
      ((r/s)/(1-r/s)^2/r)*s^m := by
  have hs' : 0 < s := hr.trans hs
  have h0 : 0 ≤ r/s := by positivity
  have h1 : r/s < 1 := (div_lt_one hs').mpr hs
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := r/s)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  have h2 : (m:ℝ)*(r/s)^m ≤ (r/s)/(1-r/s)^2 :=
    h.summable.le_tsum m (fun k _ => by positivity) |>.trans_eq h.tsum_eq
  cases m with
  | zero => simp; positivity
  | succ n =>
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < s^(n+1))] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    simpa only [Nat.add_sub_cancel, mul_assoc, pow_succ r] using h2

lemma Expansion.diff {u : ℕ → ℝ} {p : ℕ → ℕ} {R : ℝ} {f : ℝ → ℝ}
    (h : Expansion u p R f) (x : ℝ) (hx : |x| < R) :
    DifferentiableAt ℝ f x ∧
      HasSum (fun k => u k * p k * x^(p k - 1)) (deriv f x) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  have hr0 : 0 < r := (abs_nonneg _).trans_lt hr
  have hs0 : 0 < s := hr0.trans hs
  let C := (r/s)/(1-r/s)^2/r
  let g := fun (k : ℕ) (y : ℝ) => u k*y^(p k)
  let dg := fun (k : ℕ) (y : ℝ) => u k*p k*y^(p k-1)
  have hb : ∀ k y, y ∈ Ioo (-r) r → ‖dg k y‖ ≤ C*‖u k*s^(p k)‖ := by
    intro k y hy
    have hy' := (abs_lt.mpr hy).le
    simp only [dg, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hs0]
    calc
      _ ≤ |u k| * (p k:ℝ) * r^(p k-1) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc]
        convert mul_le_mul_of_nonneg_left (mono_bound hr0 hs (p k)) (abs_nonneg (u k)) using 1
        unfold C
        ring
  have hu := ((h s (by rwa [abs_of_pos hs0])).summable.norm).mul_left C
  have hder : ∀ k y, y ∈ Ioo (-r) r → HasDerivAt (g k) (dg k y) y := by
    intro k y _
    simpa only [g, dg, mul_assoc] using (hasDerivAt_pow (p k) y).const_mul (u k)
  have hm : x ∈ Ioo (-r) r := abs_lt.mp hr
  have ha := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hder hb
    hm (h x hx).summable hm
  have he : f =ᶠ[𝓝 x] (fun y => ∑' k, g k y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy
    exact (h y ((abs_lt.mpr hy).trans hr')).tsum_eq.symm
  have ha' := ha.congr_of_eventuallyEq he
  refine ⟨ha'.differentiableAt, ?_⟩
  rw [ha'.deriv]
  exact (Summable.of_norm_bounded hu (fun k => hb k x hm)).hasSum


lemma Expansion.jet {u : ℕ → ℝ} {p : ℕ → ℕ} {R : ℝ} {f : ℝ → ℝ}
    (h : Expansion u p R f) (m : ℕ) :
    Expansion (fun k => u k * (p k).descFactorial m) (fun k => p k-m) R (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    apply (ih.diff x hx).2.congr_fun
    intro k
    dsimp only
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

lemma Expansion.smooth {u : ℕ → ℝ} {p : ℕ → ℕ} {R : ℝ} {f : ℝ → ℝ}
    (h : Expansion u p R f) (m : ℕ) : ContDiffOn ℝ m f (Ioo (-R) R) := by
  have hd : DifferentiableOn ℝ f (Ioo (-R) R) := fun x hx =>
    (h.diff x (abs_lt.mpr hx)).1.differentiableWithinAt
  induction m generalizing u p f with
  | zero => simpa using hd.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hd, by simp, ?_⟩
    have hd' : Expansion (fun k => u k * p k) (fun k => p k-1) R (deriv f) :=
      fun x hx => (h.diff x hx).2
    exact ih hd' (fun x hx => (hd'.diff x (abs_lt.mpr hx)).1.differentiableWithinAt)

lemma Expansion.positive {u : ℕ → ℝ} {R : ℝ} {f : ℝ → ℝ}
    (h : Expansion u (fun k => 2*k+2) R f) (hu : ∀ k, 0 < u k)
    (m : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x < R) :
    0 < iteratedDeriv m f x := by
  have hs := h.jet m x (by rwa [abs_of_pos hx])
  rw [← hs.tsum_eq]
  apply hs.summable.tsum_pos _ m
  · have := hu m
    have : 0 < (2*m+2).descFactorial m := Nat.descFactorial_pos.mpr (by omega)
    positivity
  · intro k
    have := hu k
    positivity

lemma Expansion.second {u : ℕ → ℝ} {R : ℝ} {f : ℝ → ℝ}
    (h : Expansion u (fun k => 2*k+2) R f) (hu : ∀ k, 0 < u k)
    {x : ℝ} (hx : |x| < R) : 0 < iteratedDeriv 2 f x := by
  have hs := h.jet 2 x hx
  rw [← hs.tsum_eq]
  apply hs.summable.tsum_pos _ 0
  · simpa [Nat.descFactorial_self] using (show 0 < u 0*((2:ℕ).factorial:ℝ) from by
      have := hu 0
      positivity)
  · intro k
    have := hu k
    simp only [Nat.add_sub_cancel, pow_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (sq_nonneg _) _)

end TanTail

