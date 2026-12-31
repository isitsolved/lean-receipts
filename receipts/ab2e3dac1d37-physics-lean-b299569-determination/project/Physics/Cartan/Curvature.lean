import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Physics.Frame.Planes

section
/-! Actual four-dimensional epsilon contractions, evaluated in an
oriented orthonormal coframe. -/

namespace FieldTheory.Cartan.Contractions

open scoped BigOperators
abbrev Idx := Fin 4
abbrev Curvature := Idx → Idx → Idx → Idx → ℝ

private def inversion (i j : Idx) : ℕ := if j < i then 1 else 0

/-- Levi-Civita symbol in the oriented coframe. -/
def epsilon (a b c d : Idx) : ℝ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else (-1) ^ (inversion a b + inversion a c + inversion a d +
    inversion b c + inversion b d + inversion c d)

/-- Raising one diagonal Lorentz index. -/
def sign (a : Idx) : ℝ := if a = 0 then -1 else 1

/-- Coefficient of (Q_a(K)wedge h^s) in the oriented volume.
The factor 1/2 is the standard expansion of a two-form whose components
are evaluations on ordered pairs. -/
noncomputable def qVolume (K : Curvature) (s a : Idx) : ℝ :=
  (1 / 2) * ∑ b, ∑ c, ∑ d, ∑ i, ∑ j,
    epsilon a b c d * epsilon i j d s * sign b * sign c * K b c i j

/-- Mixed Ricci components, with the first index raised. -/
def mixedRicci (K : Curvature) (s a : Idx) : ℝ :=
  sign s * curvatureRicci K s a

def SkewLeft (K : Curvature) : Prop := ∀ a b i j, K a b i j = -K b a i j
def SkewRight (K : Curvature) : Prop := ∀ a b i j, K a b i j = -K a b j i

private def canonical (K : Curvature) (a b i j : Idx) : ℝ :=
  if a = b ∨ i = j then 0
  else (if a ≤ b then 1 else -1) * (if i ≤ j then 1 else -1) *
    K (min a b) (max a b) (min i j) (max i j)

private theorem canonical_eq (K : Curvature) (hl : SkewLeft K) (hr : SkewRight K)
    (a b i j : Idx) : K a b i j = canonical K a b i j := by
  by_cases hab : a = b
  · subst b
    simp only [canonical, true_or, ite_true]
    linear_combination hl a a i j / 2
  by_cases hij : i = j
  · subst j
    simp only [canonical, or_true, ite_true]
    linear_combination hr a b i i / 2
  simp only [canonical, hab, hij, or_self, ite_false]
  by_cases h₁ : a ≤ b <;> by_cases h₂ : i ≤ j
  · simp [h₁, h₂]
  · rw [hr a b i j]
    have h₂' : j ≤ i := (lt_of_not_ge h₂).le
    simp [h₁, h₂, h₂']
  · rw [hl a b i j]
    have h₁' : b ≤ a := (lt_of_not_ge h₁).le
    simp [h₁, h₂, h₁']
  · rw [hl a b i j, hr b a i j]
    have h₁' : b ≤ a := (lt_of_not_ge h₁).le
    have h₂' : j ≤ i := (lt_of_not_ge h₂).le
    simp [h₁, h₂, h₁', h₂']

private theorem ricci_sum (K : Curvature) (a b : Idx) :
    curvatureRicci K a b = ∑ i, sign i * K i a i b := rfl

set_option maxHeartbeats 2000000 in
/-- The geometric vector contraction is the negative of the checked trace
reversal. The sign is fixed here by Q ∧ h^s in the displayed orientation. -/
theorem q_is_trace_reversal (K : Curvature) (hl : SkewLeft K) (hr : SkewRight K)
    (s a : Idx) : qVolume K s a = -traceReverse (mixedRicci K) s a := by
  simp only [traceReverse, mixedRicci, ricci_sum, qVolume]
  simp_rw [canonical_eq K hl hr]
  fin_cases s <;> fin_cases a <;>
    norm_num [Fin.sum_univ_succ, epsilon, inversion, sign, canonical] <;> ring

abbrev Torsion := Idx → Idx → Idx → ℝ

/-- The oriented coefficient of the connection equation
εₐᵦcd Tᶜ∧hᵈ wedged with hˢ. -/
noncomputable def torsionVolume (T : Torsion) (s a b : Idx) : ℝ :=
  (1 / 2) * ∑ c, ∑ d, ∑ i, ∑ j,
    epsilon a b c d * epsilon i j d s * T c i j

private def canonicalT (T : Torsion) (c i j : Idx) : ℝ :=
  if i = j then 0 else (if i ≤ j then 1 else -1) * T c (min i j) (max i j)

private theorem canonicalT_eq (T : Torsion) (hs : ∀ c i j, T c i j = -T c j i)
    (c i j : Idx) : T c i j = canonicalT T c i j := by
  by_cases h : i = j
  · subst j
    simp only [canonicalT, ite_true]
    linear_combination hs c i i / 2
  by_cases hj : i ≤ j
  · simp [canonicalT, h, hj]
  · rw [hs c i j]
    have hj' : j ≤ i := (lt_of_not_ge hj).le
    simp [canonicalT, h, hj, hj']

set_option maxHeartbeats 2000000 in
/-- The geometric epsilon contraction is the negative of the component
torsion detector. Unlike the coframe itself, the matrix indices here are
internal and the calculation takes place in an oriented coframe. -/
theorem torsion_is_detector (T : Torsion) (hs : ∀ c i j, T c i j = -T c j i)
    (s a b : Idx) : torsionVolume T s a b = -torsionDetector T s a b := by
  simp only [torsionVolume, torsionDetector, torsionTrace]
  simp_rw [canonicalT_eq T hs]
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ, epsilon, inversion, canonicalT] <;> ring

/-- The full torsion equation is equivalent to zero torsion. -/
theorem torsionVolume_zero_iff (T : Torsion) (hs : ∀ c i j, T c i j = -T c j i) :
    torsionVolume T = 0 ↔ T = 0 := by
  have he : torsionVolume T = -torsionDetector T := by
    funext s a b
    exact torsion_is_detector T hs s a b
  rw [he, neg_eq_zero, torsionDetector_zero_iff (by decide)]

/-- The four-dimensional geometric Q equation is equivalent to
vanishing mixed Ricci of shifted curvature. -/
theorem qVolume_zero_iff (K : Curvature) (hl : SkewLeft K) (hr : SkewRight K) :
    qVolume K = 0 ↔ mixedRicci K = 0 := by
  have he : qVolume K = -traceReverse (mixedRicci K) := by
    funext s a
    exact q_is_trace_reversal K hl hr s a
  rw [he, neg_eq_zero, traceReverse_zero_iff (by decide)]

private theorem metricEntry (a b : Idx) :
    lorentzMetric a b = if a = b then sign a else 0 := rfl

/-- Background constant-curvature tensor in the same coframe. -/
def constantCurvature (c : ℝ) (a b i j : Idx) : ℝ :=
  c * (lorentzMetric a i * lorentzMetric b j - lorentzMetric a j * lorentzMetric b i)

private theorem constantRicci (c : ℝ) (a b : Idx) :
    curvatureRicci (constantCurvature c) a b = 3 * c * lorentzMetric a b := by
  rw [ricci_sum]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ, constantCurvature, metricEntry, sign] <;> ring

/-- The geometric Q equation for shifted curvature is precisely Einstein
with Ricci constant 3c, in the same orthonormal coframe. -/
theorem q_of_shift_zero_iff (R : Curvature) (hl : SkewLeft R) (hr : SkewRight R) (c : ℝ) :
    qVolume (fun a b i j => R a b i j - constantCurvature c a b i j) = 0 ↔
      ∀ a b, curvatureRicci R a b = 3 * c * lorentzMetric a b := by
  let K : Curvature := fun a b i j => R a b i j - constantCurvature c a b i j
  change qVolume K = 0 ↔ _
  have skl : SkewLeft K := by
    intro a b i j
    dsimp only [K, constantCurvature]
    rw [hl a b i j]
    ring
  have skr : SkewRight K := by
    intro a b i j
    dsimp only [K, constantCurvature]
    rw [hr a b i j]
    ring
  have diff (a b : Idx) :
      curvatureRicci K a b = curvatureRicci R a b - 3 * c * lorentzMetric a b := by
    rw [← constantRicci]
    simp only [ricci_sum, K, mul_sub, Finset.sum_sub_distrib]
  rw [qVolume_zero_iff K skl skr]
  constructor
  · intro hz a b
    have he : mixedRicci K a b = 0 := congrFun (congrFun hz a) b
    have hn : sign a ≠ 0 := by unfold sign; split_ifs <;> norm_num
    rw [mixedRicci, diff] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  · intro h
    funext a b
    simp [mixedRicci, diff, h]

end FieldTheory.Cartan.Contractions
end

section
/-! What the projections forget, written at the level at which the losses occur. -/

namespace FieldTheory.Projections

/-- `a,b` label the two form slots of the torsion difference.
The connection difference has its internal slots in positions `b,c`. -/
def solder {I : Type*} (χ : I → I → I → ℝ) (a b c : I) : ℝ :=
  χ a b c - χ b a c

noncomputable def contorsion {I : Type*} (t : I → I → I → ℝ) (a b c : I) : ℝ :=
  (t a b c - t b c a + t c a b) / 2

theorem contorsion_internal_skew {I : Type*} (t : I → I → I → ℝ)
    (skew : ∀ a b c, t a b c = -t b a c) (a b c : I) :
    contorsion t a b c = -contorsion t a c b := by
  unfold contorsion
  rw [skew a c b, skew c b a, skew b a c]
  ring

theorem solder_contorsion {I : Type*} (t : I → I → I → ℝ)
    (skew : ∀ a b c, t a b c = -t b a c) :
    solder (contorsion t) = t := by
  funext a b c
  unfold solder contorsion
  rw [skew b a c, skew a c b, skew c b a]
  ring

theorem contorsion_solder {I : Type*} (χ : I → I → I → ℝ)
    (skew : ∀ a b c, χ a b c = -χ a c b) :
    contorsion (solder χ) = χ := by
  funext a b c
  simp only [solder, contorsion]
  rw [skew b a c, skew c b a, skew a c b]
  ring

section Scale

/-- This is exactly the coefficient in the labelled [Pᵤ,Pᵥ] channel. -/
def displacementCoefficient (H : ℝ) : ℝ := -H^2

def vacuumLambda (H : ℝ) : ℝ := 3*H^2

theorem lambda_from_displacement (H : ℝ) :
    vacuumLambda H = -3 * displacementCoefficient H := by
  unfold vacuumLambda displacementCoefficient
  ring

end Scale
end FieldTheory.Projections
end

section
/-! The two vacuum equations in an invertible moving frame on an open chart.
Curvature is computed from the connection field and its first derivatives;
it is not a second independent input. -/
namespace FieldTheory.Cartan.FieldVacuum

open FieldTheory.Cartan.Contractions FieldTheory.Projections
open scoped BigOperators Topology
noncomputable section

abbrev Point := Idx → ℝ
abbrev Frame := Point → (Point ≃L[ℝ] Point)
abbrev Connection := Point → Idx → Idx → Idx → ℝ

/-- The columns of the inverse coframe are the moving tangent vectors. -/
def axis (E : Frame) (i : Idx) (x : Point) : Point := E x (Pi.single i 1)

def along (E : Frame) (i : Idx) (f : Point → ℝ) (x : Point) : ℝ :=
  fderiv ℝ f x (axis E i x)

/-- Structure coefficients of the actual Lie bracket of the two frame
fields, with the output index lowered in the Lorentz frame. -/
def bracket (E : Frame) (x : Point) (i j a : Idx) : ℝ :=
  sign a * ((E x).symm
    (fderiv ℝ (axis E j) x (axis E i x) -
     fderiv ℝ (axis E i) x (axis E j x))) a

private theorem bracket_skew (E : Frame) (x : Point) (i j a : Idx) :
    bracket E x i j a = -bracket E x j i a := by
  simp only [bracket, map_sub, Pi.sub_apply]
  ring

/-- Connection coefficients have all indices lowered:
Γᵢⱼₖ = ⟨∇ᵢEⱼ,Eₖ⟩. Since the frame metric is constant, metric
compatibility is precisely skewness in the last two slots. -/
def LorentzOn (U : Set Point) (Γ : Connection) : Prop :=
  ∀ x ∈ U, ∀ i j k, Γ x i j k = -Γ x i k j

/-- The moving-frame Koszul formula is the existing algebraic inverse of
the solder map applied to the bracket. -/
def levi (E : Frame) : Connection := fun x => contorsion (bracket E x)

theorem levi_lorentz (E : Frame) (U : Set Point) : LorentzOn U (levi E) :=
  fun x _ => contorsion_internal_skew _ (bracket_skew E x)

/-- T(Eᵢ,Eⱼ) = ∇ᵢEⱼ − ∇ⱼEᵢ − [Eᵢ,Eⱼ], with output index raised. -/
def torsion (E : Frame) (Γ : Connection) (x : Point) (a i j : Idx) : ℝ :=
  sign a * (solder (Γ x) i j a - bracket E x i j a)

theorem torsion_zero_iff (E : Frame) (Γ : Connection) (x : Point)
    (hΓ : ∀ i j k, Γ x i j k = -Γ x i k j) :
    torsion E Γ x = 0 ↔ Γ x = levi E x := by
  constructor
  · intro hz
    have h : solder (Γ x) = bracket E x := by
      funext i j a
      have hh := congrFun (congrFun (congrFun hz a) i) j
      change sign a * (_ - _) = 0 at hh
      have hn : sign a ≠ 0 := by unfold sign; split <;> norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)
    exact (contorsion_solder _ hΓ).symm.trans (congrArg contorsion h)
  · intro h
    funext a i j
    simp [torsion, h, levi, solder_contorsion _ (bracket_skew E x)]

/-- Lowered coefficients of R(Eᵢ,Eⱼ)E_b. The last term subtracts the
covariant derivative along [Eᵢ,Eⱼ]; it is essential in a moving frame. -/
def curvature (E : Frame) (Γ : Connection) (x : Point) (a b i j : Idx) : ℝ :=
  along E i (fun y => Γ y j b a) x - along E j (fun y => Γ y i b a) x +
  ∑ k, sign k * (Γ x j b k * Γ x i k a - Γ x i b k * Γ x j k a -
    bracket E x i j k * Γ x k b a)

theorem curvature_right (E : Frame) (Γ : Connection) (x : Point) :
    SkewRight (curvature E Γ x) := by
  intro a b i j
  unfold curvature
  simp_rw [bracket_skew E x j i]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

private theorem along_skew (E : Frame) (Γ : Connection) {U : Set Point}
    (hU : IsOpen U) (hg : LorentzOn U Γ) {x : Point} (hx : x ∈ U)
    (k i a b : Idx) :
    along E k (fun y => Γ y i a b) x = -along E k (fun y => Γ y i b a) x := by
  have h : (fun y => Γ y i a b) =ᶠ[𝓝 x] -(fun y => Γ y i b a) :=
    Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hg y hy i a b)
  unfold along
  rw [h.fderiv_eq, fderiv_neg]
  rfl

theorem curvature_left (E : Frame) (Γ : Connection) {U : Set Point}
    (hU : IsOpen U) (hg : LorentzOn U Γ) {x : Point} (hx : x ∈ U) :
    SkewLeft (curvature E Γ x) := by
  intro a b i j
  unfold curvature
  rw [along_skew E Γ hU hg hx i j b a, along_skew E Γ hU hg hx j i b a,
    neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [hg x hx j b k, hg x hx i b k, hg x hx i k a, hg x hx j k a, hg x hx k b a]
    ring

/-- Curvature depends on the germ of the connection, not merely its value
at one point. This is why torsion must vanish on an open patch. -/
theorem curvature_congr (E : Frame) {Γ Γ' : Connection} {U : Set Point}
    (hU : IsOpen U) (h : Set.EqOn Γ Γ' U) {x : Point} (hx : x ∈ U) :
    curvature E Γ x = curvature E Γ' x := by
  have germ := h.eventuallyEq_of_mem (hU.mem_nhds hx)
  have hd (k i a b : Idx) :
      along E k (fun y => Γ y i a b) x = along E k (fun y => Γ' y i a b) x := by
    unfold along
    exact congrArg (fun A : Point →L[ℝ] ℝ => A (axis E k x))
      ((germ.fun_comp (fun g => g i a b)).fderiv_eq (𝕜 := ℝ))
  funext a b i j
  simp only [curvature, hd, h hx]

end
end FieldTheory.Cartan.FieldVacuum
end

section
/-! The crossed vector row cancels on the same moving-frame curvature used
in the Einstein equation. The only second-order identity is Jacobi for actual
vector fields in the chart. -/
namespace FieldTheory.Cartan.FieldVacuum

open FieldTheory.Cartan.Contractions FieldTheory.Projections
open scoped BigOperators Topology ContDiff
noncomputable section

private abbrev LB := VectorField.lieBracket ℝ (E := Point)

private def raw (E : Frame) (i j : Idx) (x : Point) : Point :=
  (E x).symm (LB (axis E i) (axis E j) x)

private theorem lower (E : Frame) (x : Point) (i j a : Idx) :
    bracket E x i j a = sign a * raw E i j x a := rfl

private theorem expand_frame (E : Frame) (x v : Point) :
    ∑ n, ((E x).symm v) n • axis E n x = v := by
  calc
    _ = ∑ n, E x (Pi.single n (((E x).symm v) n)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show Pi.single n (((E x).symm v) n) =
          (((E x).symm v) n) • (Pi.single n 1 : Point) by
            rw [← Pi.single_smul]; simp]
      exact ((E x).map_smul _ _).symm
    _ = _ := by rw [← map_sum, Finset.univ_sum_single, (E x).apply_symm_apply]

private theorem sum_bracket (V : Point → Point) (W : Idx → Point → Point)
    (x : Point) (hW : ∀ n, DifferentiableAt ℝ (W n) x) (s : Finset Idx) :
    LB V (∑ n ∈ s, W n) x = ∑ n ∈ s, LB V (W n) x := by
  induction s using Finset.induction_on with
  | empty => simp [LB, VectorField.lieBracket_zero_right]
  | @insert n s hn ih =>
    have hS : DifferentiableAt ℝ (∑ l ∈ s, W l) x := by
      rw [show (∑ l ∈ s, W l) = (fun y => ∑ l ∈ s, W l y) from funext fun _ => Finset.sum_apply ..]
      exact DifferentiableAt.fun_sum fun l _ => hW l
    have ha : LB V (W n + ∑ l ∈ s, W l) x =
        LB V (W n) x + LB V (∑ l ∈ s, W l) x :=
      VectorField.lieBracket_add_right (hW n) hS
    rw [Finset.sum_insert hn, Finset.sum_insert hn, ha, ih]

/-- Smoothness of the frame through the only two derivatives used below. -/
private def RegularAt (E : Frame) (x : Point) : Prop :=
  (∀ i, ContDiffAt ℝ 2 (axis E i) x) ∧
  DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x

private theorem draw (E : Frame) {x : Point} (hr : RegularAt E x) (i j a : Idx) :
    DifferentiableAt ℝ (fun y => raw E i j y a) x := by
  have h : ContDiffAt ℝ 1 (LB (axis E i) (axis E j)) x :=
    (hr.1 i).lieBracket_vectorField (hr.1 j) (by norm_num)
  exact differentiableAt_pi.mp (hr.2.clm_apply (h.differentiableAt (by norm_num))) a

private theorem nested_component (E : Frame) {x : Point} (hr : RegularAt E x)
    (i j k a : Idx) :
    ((E x).symm (LB (axis E i) (LB (axis E j) (axis E k)) x)) a =
      along E i (fun y => raw E j k y a) x +
      ∑ n, raw E j k x n * raw E i n x a := by
  let Z (n : Idx) (y : Point) := raw E j k y n • axis E n y
  have hZ (n : Idx) : DifferentiableAt ℝ (Z n) x :=
    (draw E hr j k n).smul ((hr.1 n).differentiableAt (by norm_num))
  have he : LB (axis E j) (axis E k) = ∑ n, Z n := by
    funext y
    rw [Finset.sum_apply]
    exact (expand_frame E y _).symm
  rw [he, sum_bracket _ _ _ hZ]
  have hz (n : Idx) :
      LB (axis E i) (Z n) x =
        along E i (fun y => raw E j k y n) x • axis E n x +
        raw E j k x n • LB (axis E i) (axis E n) x :=
    VectorField.lieBracket_smul_right (draw E hr j k n)
      ((hr.1 n).differentiableAt (by norm_num))
  simp only [hz, map_sum, map_add, map_smul, axis, ContinuousLinearEquiv.symm_apply_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  simp [Pi.single_apply, mul_ite, raw, along, axis]

private theorem jacobi (E : Frame) {x : Point} (hr : RegularAt E x) (i j k a : Idx) :
    let pair := fun i j k => along E i (fun y => raw E j k y a) x +
      ∑ n, raw E j k x n * raw E i n x a
    pair i j k + pair j k i + pair k i j = 0 := by
  dsimp only
  rw [← nested_component E hr i j k a, ← nested_component E hr j k i a,
    ← nested_component E hr k i j a]
  let X := axis E
  have swap (u v : Idx) : LB (X u) (X v) = -LB (X v) (X u) :=
    funext fun _ => VectorField.lieBracket_swap
  have hh := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := 2)
    (by simp) (hr.1 i) (hr.1 j) (hr.1 k)
  change LB (X i) (LB (X j) (X k)) x = LB (LB (X i) (X j)) (X k) x +
    LB (X j) (LB (X i) (X k)) x at hh
  have hs : LB (LB (X i) (X j)) (X k) x = -LB (X k) (LB (X i) (X j)) x :=
    VectorField.lieBracket_swap
  rw [hs, swap i k] at hh
  have hn (V W : Point → Point) : LB V (-W) x = -LB V W x := by
    simp [LB, VectorField.lieBracket_eq, fderiv_neg, sub_eq_add_neg, add_comm]
  rw [hn] at hh
  have ch := congrArg (fun v : Point => ((E x).symm v) a) hh
  simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply] at ch
  change ((E x).symm (LB (X i) (LB (X j) (X k)) x)) a + _ + _ = 0
  linarith

private theorem levi_differentiable (E : Frame) {x : Point} (hr : RegularAt E x)
    (i j k : Idx) : DifferentiableAt ℝ (fun y => levi E y i j k) x := by
  have hb (a b c : Idx) : DifferentiableAt ℝ (fun y => bracket E y a b c) x :=
    (draw E hr a b c).const_mul (sign c)
  change DifferentiableAt ℝ
    (fun y => (bracket E y i j k - bracket E y j k i + bracket E y k i j) / 2) x
  fun_prop (disch := apply hb)

private theorem levi_solder (E : Frame) (x : Point) (i j a : Idx) :
    levi E x i j a - levi E x j i a = bracket E x i j a :=
  congrFun (congrFun (congrFun
    (solder_contorsion _ (fun u v c => by
      simp only [bracket, map_sub, Pi.sub_apply]; ring)) i) j) a

private theorem derivative_solder (E : Frame) {x : Point} (hr : RegularAt E x)
    (l i j a : Idx) :
    along E l (fun y => levi E y i j a) x - along E l (fun y => levi E y j i a) x =
      sign a * along E l (fun y => raw E i j y a) x := by
  have h : (fun y => levi E y i j a) - (fun y => levi E y j i a) =
      (fun y => sign a * raw E i j y a) :=
    funext fun y => levi_solder E y i j a
  have d := congrArg (fun f : Point → ℝ => fderiv ℝ f x (axis E l x)) h
  simp only [fderiv_sub (levi_differentiable E hr i j a) (levi_differentiable E hr j i a),
    sub_apply, fderiv_const_mul (draw E hr i j a),
    smul_apply, smul_eq_mul] at d
  exact d

private theorem raised (E : Frame) (x : Point) (i j k : Idx) :
    sign k * bracket E x i j k = raw E i j x k := by
  rw [lower, ← mul_assoc]
  have h : sign k * sign k = 1 := by unfold sign; split <;> norm_num
  rw [h, one_mul]

/-- First Bianchi for the very same curvature that enters the Q contraction.
There is no independent Bianchi hypothesis: the three derivative and product
terms reduce to the Jacobi identity for the frame vector fields. -/
theorem levi_bianchi (E : Frame) (x : Point)
    (hframe : ∀ i, ContDiffAt ℝ 2 (axis E i) x)
    (hdual : DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x)
    (a i j k : Idx) : bianchiRow (curvature E (levi E) x) a i j k = 0 := by
  have hr : RegularAt E x := ⟨hframe, hdual⟩
  let G := levi E x
  let c := bracket E x
  have hG (i j a : Idx) : G i j a - G j i a = c i j a := levi_solder E x i j a
  have products (n : Idx) :
      sign n * (G k i n * G j n a - G j i n * G k n a - c j k n * G n i a) +
      sign n * (G i j n * G k n a - G k j n * G i n a - c k i n * G n j a) +
      sign n * (G j k n * G i n a - G i k n * G j n a - c i j n * G n k a) =
      sign a * (raw E j k x n * raw E i n x a + raw E k i x n * raw E j n x a +
        raw E i j x n * raw E k n x a) := by
    calc
      _ = sign n * c j k n * c i n a + sign n * c k i n * c j n a +
          sign n * c i j n * c k n a := by
            simp only [← hG]; ring
      _ = _ := by
        dsimp only [c]
        rw [raised, raised, raised, lower E x i n a, lower E x j n a, lower E x k n a]
        ring
  have sumprod := Finset.sum_congr (s₁ := Finset.univ) rfl (fun n _ => products n)
  rw [← Finset.mul_sum] at sumprod
  simp only [Finset.sum_add_distrib] at sumprod
  have h := jacobi E hr i j k a
  dsimp only at h
  have eq1 := derivative_solder E hr i j k a
  have eq2 := derivative_solder E hr j k i a
  have eq3 := derivative_solder E hr k i j a
  simp only [G, c] at sumprod
  unfold bianchiRow curvature
  linear_combination sumprod + eq1 + eq2 + eq3 + sign a * h

/-- Subtracting the calibrated space-form curvature leaves the same cyclic
row. This is a statement about the curvature germ of a torsion-free field. -/
theorem shifted_bianchi (E : Frame) (Γ : Connection) {U : Set Point} (hU : IsOpen U)
    (he : Set.EqOn Γ (levi E) U) {x : Point} (hx : x ∈ U)
    (hframe : ∀ i, ContDiffAt ℝ 2 (axis E i) x)
    (hdual : DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x)
    (c : ℝ) (a i j k : Idx) :
    bianchiRow (fun a b i j => curvature E Γ x a b i j - constantCurvature c a b i j)
      a i j k = 0 := by
  rw [curvature_congr E hU he hx]
  have h := levi_bianchi E x hframe hdual a i j k
  have hsym (l m : Idx) : lorentzMetric l m = lorentzMetric m l := by
    by_cases e : l = m
    · rw [e]
    · simp [lorentzMetric, e, Ne.symm e]
  have hz := constant_curvature_bianchi lorentzMetric hsym a i j k
  unfold bianchiRow at *
  unfold constantCurvature
  linear_combination h - c * hz

end
end FieldTheory.Cartan.FieldVacuum
end

section
/-! All nondegenerate four-dimensional coefficient pencils have the same
open-patch zero set. The electric/magnetic pairing uses the six independent
entries of the antisymmetric bivector equation, not an abstract detector. -/
namespace FieldTheory.Cartan.FieldVacuum

open FieldTheory.Cartan.Contractions FieldTheory.Projections
open scoped BigOperators ContDiff
noncomputable section

def shifted (E : Frame) (Γ : Connection) (x : Point) (H : ℝ) : Curvature :=
  fun a b i j => curvature E Γ x a b i j - constantCurvature (H^2) a b i j

/-- B(K) wedged with the s-th coframe element in the same oriented volume
convention as Q. The alternating array is summed over all ordered triples. -/
def bVolume (K : Curvature) (s a : Idx) : ℝ :=
  (1/6) * ∑ i, ∑ j, ∑ k, epsilon i j k s * bianchiRow K a i j k

end
end FieldTheory.Cartan.FieldVacuum
end
