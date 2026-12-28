import QiStieltjes

open Filter Real Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace QiSine
set_option maxHeartbeats 3200000

abbrev F := ℝ × ℝ → ℝ
def I (f : F) := ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, f (s,t)

theorem row_cont {f : F} (hf : Continuous f) (s : ℝ) :
    Continuous (fun t => f (s,t)) := hf.comp (continuous_const.prodMk continuous_id)

theorem cr {f : F} (hf : Continuous f) :
    Continuous (fun s => ∫ t in (0:ℝ)..1, f (s,t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => f (s,t)) hf _ _

theorem Isub {f g : F} (hf : Continuous f) (hg : Continuous g) :
    I (fun p => f p - g p) = I f - I g := by
  unfold I
  rw [← intervalIntegral.integral_sub ((cr hf).intervalIntegrable _ _)
    ((cr hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  exact intervalIntegral.integral_sub ((row_cont hf s).intervalIntegrable _ _)
    ((row_cont hg s).intervalIntegrable _ _)

theorem Iadd {f g : F} (hf : Continuous f) (hg : Continuous g) :
    I (fun p => f p + g p) = I f + I g := by
  unfold I
  rw [← intervalIntegral.integral_add ((cr hf).intervalIntegrable _ _)
    ((cr hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  exact intervalIntegral.integral_add ((row_cont hf s).intervalIntegrable _ _)
    ((row_cont hg s).intervalIntegrable _ _)

theorem Iscale (r : ℝ) (f : F) :
    I (fun p => r * f p) = r * I f := by
  unfold I
  simp only [intervalIntegral.integral_const_mul]

theorem Inonneg {f : F} (h : ∀ p, 0 ≤ f p) : 0 ≤ I f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => h _

theorem Ipos {f : F} (hf : Continuous f) (h : ∀ p, 0 ≤ f p)
    (ht : ∃ t ∈ Icc (0:ℝ) 1, 0 < f (1,t)) : 0 < I f := by
  refine intervalIntegral.integral_pos zero_lt_one (cr hf).continuousOn ?_
    ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
  · exact fun _ _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => h _
  · exact intervalIntegral.integral_pos zero_lt_one (row_cont hf 1).continuousOn
      (fun _ _ => h _) ht

def u (p : ℝ × ℝ) := U p.1 p.2
def w (n : ℕ) (p : ℝ × ℝ) := u p ^ n / D p.2
def g (x : ℝ) (p : ℝ × ℝ) := u p / (1-x^2*u p)
def v (n : ℕ) (x : ℝ) (p : ℝ × ℝ) := w n p / (1-x^2*u p)
def M (n : ℕ) (x : ℝ) := I (v n x)
def P (n : ℕ) := I (w n)
def T (n : ℕ) (x : ℝ) := I (fun p => w n p * (g x p)^2)

theorem cw (n : ℕ) : Continuous (w n) :=
  (cu.pow n).div (cd.comp continuous_snd) (fun _ => (dpos _).ne')

theorem cv (n : ℕ) {x : ℝ} (hx : InRange x) : Continuous (v n x) :=
  (cw n).div (continuous_const.sub (continuous_const.mul cu)) (fun _ => (denom hx _ _).ne')

theorem cg {x : ℝ} (hx : InRange x) : Continuous (g x) :=
  cu.div (continuous_const.sub (continuous_const.mul cu)) (fun _ => (denom hx _ _).ne')

theorem wn (n : ℕ) (p : ℝ × ℝ) : 0 ≤ w n p :=
  div_nonneg (pow_nonneg (urange _ _).1 _) (dpos _).le

theorem wp (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < w n (1,t) := by
  have hd := dpos t
  simp only [w, u, U, abs_one, min_self]
  positivity

theorem mp (n : ℕ) {x : ℝ} (hx : InRange x) : 0 < M n x :=
  Ipos (cv n hx) (fun p => div_nonneg (wn n p) (denom hx _ _).le)
    ⟨1, right_mem_Icc.mpr zero_le_one, div_pos (wp n zero_lt_one) (denom hx _ _)⟩

theorem pp (n : ℕ) : 0 < P n :=
  Ipos (cw n) (wn n) ⟨1, right_mem_Icc.mpr zero_le_one, wp n zero_lt_one⟩

theorem mzero (n : ℕ) : M n 0 = P n := by
  unfold M P v
  simp

theorem v_succ (n : ℕ) (x : ℝ) (p : ℝ × ℝ) : v (n+1) x p = w n p * g x p := by
  unfold v w g
  rw [pow_succ]
  ring

theorem mrec (n : ℕ) {x : ℝ} (hx : InRange x) :
    M n x = P n + x^2*M (n+1) x := by
  have he : v n x = (fun p => w n p + x^2 * v (n+1) x p) := by
    funext p
    rw [v_succ]
    have hp : 0 < 1-x^2*u p := denom hx _ _
    unfold v g
    field_simp
    ring
  unfold M P
  rw [he, Iadd (cw n) (continuous_const.mul (cv _ hx)), Iscale]

end QiSine

