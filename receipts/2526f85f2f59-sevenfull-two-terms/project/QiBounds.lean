import QiJets

open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace QiGeneral
set_option maxHeartbeats 2200000

def Good (f : ℝ → ℝ) := AnalyticAt ℝ f 0 ∧ ∀ i, 0 ≤ C f i

theorem Good.mul {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun i => ?_⟩
  rw [Cmul hf.1 hg.1]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hf.2 _) (hg.2 _)

theorem Good.scale {f : ℝ → ℝ} (hf : Good f) {r : ℝ} (hr : 0 ≤ r) :
    Good (fun x => r * f x) := by
  refine ⟨analyticAt_const.mul hf.1, fun i => ?_⟩
  rw [Cscale hf.1]
  exact mul_nonneg hr (hf.2 _)

theorem Good.eq {f g : ℝ → ℝ} (hf : Good f) (h : g =ᶠ[𝓝 0] f) : Good g :=
  ⟨hf.1.congr h.symm, fun n => by rw [Ceq h]; exact hf.2 n⟩

theorem goodA : Good A := by
  refine ⟨aAn, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [aZero]
    | 1 => rw [aOne]
    | n+2 =>
      apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < ((n:ℝ)+2)*(n+3) by positivity)
      rw [aStep]
      exact mul_nonneg (sq_nonneg _) (ih n (by omega))

def G (q : ℕ) (x : ℝ) := (A x)^q
theorem gAn (q : ℕ) : AnalyticAt ℝ (G q) 0 := aAn.pow q

theorem goodG (q : ℕ) : Good (G q) := by
  induction q with
  | zero =>
    refine ⟨gAn 0, fun n => ?_⟩
    cases n with
    | zero => simp [G]
    | succ n => unfold G; simp [C, iteratedDeriv_const]
  | succ q ih =>
    simpa only [G, pow_succ] using ih.mul goodA

def Lo (f : ℝ → ℝ) (r : ℝ) (x : ℝ) := deriv f x - r * (x * f x)
def Hi (f : ℝ → ℝ) (r : ℝ) (x : ℝ) := r * (x * f x) + x * (x * deriv f x) - deriv f x

theorem CLo {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (r : ℝ) (i : ℕ) :
    C (Lo f r) (i+1) = ((i:ℝ)+2)*C f (i+2) - r*C f i := by
  unfold Lo
  erw [Csub hf.deriv (analyticAt_const.mul (analyticAt_id.mul hf)),
      Cscale (analyticAt_id.mul hf), Cx hf, Cder]
  push_cast
  ring

theorem CHi {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (r : ℝ) (i : ℕ) :
    C (Hi f r) (i+1) = (r+i)*C f i - ((i:ℝ)+2)*C f (i+2) := by
  have he : C (fun x => x * deriv f x) i = (i:ℝ)*C f i := by
    cases i with
    | zero => simp
    | succ i => rw [Cx hf.deriv, Cder, Nat.cast_succ]
  unfold Hi
  have h₁ := (analyticAt_const (v := r)).mul (analyticAt_id.mul hf)
  have h₂ := analyticAt_id.mul (analyticAt_id.mul hf.deriv)
  erw [Csub (h₁.add h₂) hf.deriv, Cadd h₁ h₂,
      Cscale (analyticAt_id.mul hf), Cx hf, Cx (analyticAt_id.mul hf.deriv), he, Cder]
  push_cast
  ring


theorem loA : Good (Lo A (1/3)) := by
  refine ⟨aAn.deriv.sub (analyticAt_const.mul (analyticAt_id.mul aAn)), ?_⟩
  intro n
  cases n with
  | zero =>
    have h := Cder A 0
    rw [aOne, C0] at h
    simp [Lo, h]
  | succ n =>
    rw [CLo aAn]
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (n:ℝ)+3 by positivity)
    have h := goodA.2 n
    have hs : 0 ≤ ((n:ℝ)^2+5*n/3) * C A n := by positivity
    linear_combination hs - aStep n

theorem hiA : Good (Hi A (1/3)) := by
  refine ⟨((analyticAt_const.mul (analyticAt_id.mul aAn)).add
    (analyticAt_id.mul (analyticAt_id.mul aAn.deriv))).sub aAn.deriv, ?_⟩
  intro n
  cases n with
  | zero =>
    have h := Cder A 0
    rw [aOne, C0] at h
    simp [Hi, h]
  | succ n =>
    rw [CHi aAn]
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (n:ℝ)+3 by positivity)
    have h := goodA.2 n
    have hs : 0 ≤ (4*(n:ℝ)/3) * C A n := by positivity
    linear_combination hs + aStep n

theorem loG {q : ℕ} (hq : 0 < q) : Good (Lo (G q) (q/3)) := by
  apply (((goodG (q-1)).mul loA).scale (Nat.cast_nonneg (α := ℝ) q)).eq
  filter_upwards [aAn.eventually_analyticAt] with x hx
  have h : deriv (G q) x = (q:ℝ) * A x^(q-1) * deriv A x :=
    (hx.differentiableAt.hasDerivAt.pow q).deriv
  unfold Lo
  rw [h, G, G]
  have he : A x^q = A x^(q-1) * A x := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [he]
  ring

theorem hiG {q : ℕ} (hq : 0 < q) : Good (Hi (G q) (q/3)) := by
  apply (((goodG (q-1)).mul hiA).scale (Nat.cast_nonneg (α := ℝ) q)).eq
  filter_upwards [aAn.eventually_analyticAt] with x hx
  have h : deriv (G q) x = (q:ℝ) * A x^(q-1) * deriv A x :=
    (hx.differentiableAt.hasDerivAt.pow q).deriv
  unfold Hi
  rw [h, G, G]
  have he : A x^q = A x^(q-1) * A x := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [he]
  ring


theorem Cbound {q : ℕ} (hq : 0 < q) (i : ℕ) :
    (q:ℝ)/3 * C (G q) i ≤ ((i:ℝ)+2)*C (G q) (i+2) ∧
    ((i:ℝ)+2)*C (G q) (i+2) ≤ ((q:ℝ)/3+i) * C (G q) i := by
  have hl := (loG hq).2 (i+1)
  have hu := (hiG hq).2 (i+1)
  rw [CLo (gAn q)] at hl
  rw [CHi (gAn q)] at hu
  exact ⟨sub_nonneg.mp hl, sub_nonneg.mp hu⟩

theorem oddC {q : ℕ} (hq : 0 < q) (n : ℕ) : C (G q) (2*n+1) = 0 := by
  induction n with
  | zero =>
    have h := (hiG hq).2 0
    rw [C0, Hi, ← C0 (deriv (G q)), Cder (G q)] at h
    norm_num at h ⊢
    exact le_antisymm h ((goodG q).2 1)
  | succ n ih =>
    have h := (Cbound hq (2*n+1)).2
    rw [ih,mul_zero] at h
    rw [show 2*(n+1)+1=2*n+1+2 by omega]
    exact le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) ((goodG q).2 _)

def g (q n : ℕ) := C (G q) (2*n)

theorem ratio {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (q:ℝ)/6 * g q n ≤ ((n:ℝ)+1) * g q (n+1) ∧
    ((n:ℝ)+1) * g q (n+1) ≤ ((q:ℝ)/6+n) * g q n := by
  unfold g
  rw [show 2*(n+1)=2*n+2 by omega]
  have h := Cbound hq (2*n)
  push_cast at h
  constructor
  · linear_combination h.1 / 2
  · linear_combination h.2 / 2

theorem gpos {q : ℕ} (hq : 0 < q) (n : ℕ) : 0 < g q n := by
  induction n with
  | zero => simp [g, G, aZero]
  | succ n ih =>
    have h := lt_of_lt_of_le (mul_pos (show 0 < (q:ℝ)/6 by positivity) ih) (ratio hq n).1
    exact pos_of_mul_pos_right h (by positivity)

end QiGeneral

