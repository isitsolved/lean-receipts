import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Physics.Frame.Pairing

section
/-! The linear algebra of the Cartan vacuum, after evaluating the response in
a coframe. The geometric identifications of the component maps are separate
from the algebraic tests below. -/

namespace FieldTheory.Cartan

open scoped BigOperators

section Trace

variable {D : ℕ}

def torsionTrace (T : Fin D → Fin D → Fin D → ℝ) (b : Fin D) : ℝ :=
  ∑ a, T a a b

/-- The entries of the all-dimensional torsion detector in a coframe. -/
def torsionDetector (T : Fin D → Fin D → Fin D → ℝ) (s a b : Fin D) : ℝ :=
  T s a b + (if s = b then torsionTrace T a else 0) -
    (if s = a then torsionTrace T b else 0)

theorem detector_trace (T : Fin D → Fin D → Fin D → ℝ) (b : Fin D) :
    ∑ a, torsionDetector T a a b = (2 - (D : ℝ)) * torsionTrace T b := by
  classical
  simp only [torsionDetector, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change torsionTrace T b + torsionTrace T b - (D : ℝ) * torsionTrace T b = _
  ring

theorem torsionDetector_zero_iff (hD : 3 ≤ D) (T : Fin D → Fin D → Fin D → ℝ) :
    torsionDetector T = 0 ↔ T = 0 := by
  constructor
  · intro hz
    have ht (b : Fin D) : torsionTrace T b = 0 := by
      have he := detector_trace T b
      rw [hz] at he
      simp only [Pi.zero_apply, Finset.sum_const_zero] at he
      have hD' : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      exact (mul_eq_zero.mp he.symm).resolve_left (by linarith)
    funext s a b
    have h := congrFun (congrFun (congrFun hz s) a) b
    simpa [torsionDetector, ht] using h
  · rintro rfl
    funext s a b
    simp [torsionDetector, torsionTrace]

/-- Twice-negated trace reversal, the coframe component formula of the
torsion-free vector equation. -/
def traceReverse (r : Fin D → Fin D → ℝ) (s a : Fin D) : ℝ :=
  (if s = a then ∑ b, r b b else 0) - 2 * r s a

theorem traceReverse_zero_iff (hD : 3 ≤ D) (r : Fin D → Fin D → ℝ) :
    traceReverse r = 0 ↔ r = 0 := by
  constructor
  · intro hz
    have h (s a : Fin D) : traceReverse r s a = 0 :=
      congrFun (congrFun hz s) a
    have ht : ∑ a, r a a = 0 := by
      have hf : ∑ a, traceReverse r a a = 0 := by simp [h]
      simp only [traceReverse, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ite_true] at hf
      have hD' : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      exact (mul_eq_zero.mp (show ((D : ℝ) - 2) * (∑ a, r a a) = 0 by linarith)).resolve_left (by linarith)
    funext s a
    have he : 2 * r s a = 0 := by simpa [traceReverse, ht] using h s a
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  · rintro rfl
    funext s a
    simp [traceReverse]

end Trace

section Bianchi

/-- Components of the coefficient cyclic sum of K contracted with the
coframe. In this formula the coframe has already been set to the basis. -/
def bianchiRow {D : ℕ} (K : Fin D → Fin D → Fin D → Fin D → ℝ)
    (a i j k : Fin D) : ℝ :=
  K a i j k + K a j k i + K a k i j

/-- The constant-curvature subtraction contributes zero to the cyclic
component sum. The formula uses an arbitrary symmetric metric component
array, after lowering the first internal index. -/
theorem constant_curvature_bianchi {D : ℕ} (g : Fin D → Fin D → ℝ)
    (hg : ∀ i j, g i j = g j i) (a i j k : Fin D) :
    bianchiRow (fun a b i j => g a i * g b j - g a j * g b i) a i j k = 0 := by
  simp only [bianchiRow]
  rw [hg i k, hg j i, hg k j]
  ring

end Bianchi

section Bracket

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- The elementary q-skew operator with labelled bivector u ∧ v. -/
def generator (u v : E) (w : E) : E :=
  q v w • u - q u w • v

def displacement (H : ℝ) (n u w : E) : E :=
  H • generator q u n w

/-- The displacement bracket retains the curvature scale before any
rescaling of its labels. -/
theorem displacement_bracket (symm : ∀ x y, q x y = q y x)
    (H : ℝ) (n u v : E) (hn : q n n = 1) (hu : q n u = 0) (hv : q n v = 0)
    (w : E) :
    displacement q H n u (displacement q H n v w) -
      displacement q H n v (displacement q H n u w) =
      (-H ^ 2) • generator q u v w := by
  simp only [displacement, generator, map_sub, map_smul, smul_eq_mul,
    hn, hu, hv, symm u n, symm v n, smul_sub, smul_smul,
    mul_zero, mul_one, sub_zero, zero_sub, neg_smul, smul_neg, pow_two]
  rw [symm u v]
  module

end Bracket

section EinsteinWitness

private def lorentzSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def lorentzMetric (i j : Fin 4) : ℝ := if i = j then lorentzSign i else 0

private def onePlane (i : Fin 4) : Bool := decide (i.val < 2)

/-- Curvature components of a product of two surfaces of curvature k:
mixed components vanish. This states the pointwise curvature model,
not a construction of a smooth product metric. -/
def productCurvature (k : ℝ) (i j r s : Fin 4) : ℝ :=
  if onePlane i = onePlane j ∧ onePlane i = onePlane r ∧ onePlane i = onePlane s then
    k * (lorentzMetric i r * lorentzMetric j s - lorentzMetric i s * lorentzMetric j r)
  else 0

def curvatureRicci (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  ∑ i : Fin 4, lorentzSign i * R i a i b

theorem productRicci (k : ℝ) (i j : Fin 4) :
    curvatureRicci (productCurvature k) i j = k * lorentzMetric i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [curvatureRicci, Fin.sum_univ_succ, productCurvature, onePlane, lorentzMetric, lorentzSign]

end EinsteinWitness

end FieldTheory.Cartan
end

section
/- A coordinate change on the five-label sector, with no chosen basis from an existence proof. -/
namespace Single
noncomputable section
open FieldTheory.Foundation FieldTheory.Cartan FieldTheory.RealForm
open scoped Matrix
abbrev Ix := Fin 5
abbrev Vec := Ix → ℝ
abbrev Mat := Matrix Ix Ix ℝ
abbrev Cal := {h : ℝ // 0 < h}

def seed (h : Cal) (p : Mat × Mat) : Prop :=
  ((∀ i, 0 < p.1 i i) ∧ ∀ i j, (p.1 i j)^2 = if i = j then 1 else 0) ∧
  PermInvariant (m := 2) p.2 ∧ Function.Involutive (euclideanAction (m := 2) p.2) ∧
  twoComponents (Metric.sphere (0 : EuclideanSpace ℝ Ix) h.val⁻¹ ∩
    (fixed (euclideanAction (m := 2) p.2) : Set (EuclideanSpace ℝ Ix))ᶜ) ∧
  ∀ x y, euclidean (m := 2) (p.2 *ᵥ x) (p.2 *ᵥ y) = euclidean (m := 2) x y

def ground : Mat × Mat := (1, thetaMatrix (m:=2))
theorem seed_iff (h : Cal) (p : Mat × Mat) : seed h p ↔ p = ground := by
  have e := Set.ext_iff.mp (orthogonal_reflection_determination (m:=2) (inv_pos.mpr h.property)) p.2
  change _ ↔ p.2 = thetaMatrix (m:=2) at e
  unfold seed
  rw [gram_identity]
  rw [Prod.ext_iff]
  exact and_congr_right fun _ => e

def S (x : Vec) := ∑ i, x i
def s := Real.sqrt 5
theorem hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
def d (x : Vec) := ((s+1)*x 0 - (1+s/5)*S x)/4
def e (x : Vec) := x 0 + d x - s/5*S x
def U (x : Vec) (i : Ix) := x i + d x - (if i = 0 then e x else 0)
theorem U0 (x : Vec) : U x 0 = s/5*S x := by simp [U, e]
theorem off (x : Vec) {i : Ix} (hi : i ≠ 0) : U x i = x i + d x := by simp [U,hi]
theorem SU (x : Vec) : S (U x) = s*x 0 := by
  change (∑ i, U x i) = _
  simp [U, Finset.sum_sub_distrib, Finset.sum_add_distrib, d, e, S]
  ring
theorem dU (x : Vec) : d (U x) = -d x := by
  unfold d
  rw [U0, SU]
  linear_combination ((S x - x 0)/20) * hs
theorem Uinv : Function.Involutive U := by
  intro x
  funext i
  by_cases hi : i = 0
  · subst i
    rw [U0, SU]
    linear_combination (x 0 / 5) * hs
  · rw [off _ hi, off _ hi, dU]; ring

theorem dotU (x y : Vec) :
    euclidean (m:=2) (U x) y = euclidean (m:=2) x y + d x * S y - e x * y 0 := by
  simp [euclidean, U, S, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
theorem adj (x y : Vec) : euclidean (m:=2) (U x) y = euclidean (m:=2) x (U y) := by
  have comm (a b : Vec) : euclidean (m:=2) a b = euclidean (m:=2) b a := by
    simp [euclidean, mul_comm]
  rw [comm x (U y), dotU, dotU, comm y x]
  unfold e d
  ring
theorem iso (x y : Vec) : euclidean (m:=2) (U x) (U y) = euclidean (m:=2) x y := by
  rw [adj, Uinv y]
abbrev T := theta (m:=2)
theorem ST (x : Vec) : S (T x) = -S x := by
  have h := mean_theta (m:=2) x
  change S (T x) / ((2+3 : ℕ) : ℝ) = -(S x / ((2+3 : ℕ) : ℝ)) at h
  norm_num at h
  linarith
theorem Ti (x : Vec) (i : Ix) : T x i = x i - 2*(S x/5) := by
  norm_num [T, theta, mean, S]
theorem dT (x : Vec) : d (T x) = d x + 2*(S x/5) := by
  unfold d
  rw [ST, Ti]; ring
theorem intertwine (x : Vec) (i : Ix) : U (T x) i = if i = 0 then -U x i else U x i := by
  by_cases h : i = 0
  · subst i; rw [ite_eq_left rfl,U0,U0,ST]; ring
  · rw [ite_eq_right h,off _ h,off _ h,dT,Ti]; ring

def mark (i : Ix) : Bool := decide (i = 0)
def sg (i : Ix) : ℝ := FieldTheory.RealForm.sign (mark i)
def axis (i : Ix) : Vec := fun j => if j = i then 1 else 0
def qRow (x : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun y := ∑ t, sg t * x t * y t
  map_add' y z := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    change (∑ t, sg t * x t * (r * y t)) = r * ∑ t, sg t * x t * y t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
theorem qRow_apply (x y : Vec) : qRow x y = ∑ t, sg t * x t * y t := rfl

def q : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ where
  toFun := qRow
  map_add' x y := by
    apply LinearMap.ext
    intro w
    change qRow (x+y) w = qRow x w + qRow y w
    simp only [qRow_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext
    intro w
    change qRow (r • x) w = r * qRow x w
    simp only [qRow_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring

theorem q_apply (x y : Vec) : q x y = ∑ t, sg t * x t * y t := rfl
theorem q_sym (x y : Vec) : q x y = q y x := by
  rw [q_apply, q_apply]
  exact Finset.sum_congr rfl fun t _ => by ring
theorem q_axis (x : Vec) (j : Ix) : q x (axis j) = sg j * x j := by
  simp [q_apply, axis, mul_ite]

def polarized (p : Mat × Mat) (x y : Vec) : ℝ :=
  euclidean (m:=2) (p.2 *ᵥ (U x)) (p.1 *ᵥ (U y))
theorem signed_chart (x y : Vec) : polarized ground x y = q x y := by
  change euclidean (m:=2) (thetaMatrix (m:=2) *ᵥ U x) ((1 : Mat) *ᵥ U y) = _
  rw [Matrix.one_mulVec, thetaMatrix_action, ← iso (T (U x)) (U y), Uinv y]
  unfold euclidean
  rw [q_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [intertwine, Uinv x]
  by_cases h : i=0 <;> simp [sg, mark, FieldTheory.RealForm.sign, h]
end
end Single
end

section
namespace Single
open FieldTheory.Cartan
noncomputable section
def L (a : ℝ) (u v : Vec) : Mat := fun i j =>
  a * (sg j * v j * u i - sg j * u j * v i)
theorem signedL (a : ℝ) (u v : Vec) (i j : Ix) :
    sg i * L a u v i j + sg j * L a u v j i = 0 := by
  unfold L
  ring

theorem Lcol (a : ℝ) (u v : Vec) (j : Ix) :
    (fun t => L a u v t j) = displacement q a v u (axis j) := by
  funext t
  simp only [L, displacement, generator, q_axis, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

theorem Lapply (a : ℝ) (u v w : Vec) (i : Ix) :
    (∑ t, L a u v i t * w t) = displacement q a v u w i := by
  simp only [L, displacement, generator, q_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem Lprod (a b : ℝ) (u v x y : Vec) (i j : Ix) :
    (L a u v * L b x y) i j =
      displacement q a v u (displacement q b y x (axis j)) i := by
  rw [Matrix.mul_apply, ← Lcol b x y j]
  exact Lapply a u v (fun t => L b x y t j) i

theorem bracketL (H : ℝ) (n u v : Vec) (hn : q n n = 1) (hu : q n u = 0) (hv : q n v = 0) :
    L H u n * L H v n - L H v n * L H u n = L (-(H^2)) u v := by
  ext i j
  rw [Matrix.sub_apply, Lprod, Lprod]
  have h := displacement_bracket q q_sym H n u v hn hu hv (axis j)
  change _ = displacement q (-(H^2)) v u (axis j) at h
  rw [← Lcol (-(H^2)) u v j] at h
  exact congrFun h i

def fromSeed (p : Mat × Mat) (a : ℝ) (u v : Vec) : Mat := fun i j =>
  a * (polarized p v (axis j) * u i - polarized p u (axis j) * v i)
theorem from_ground (a : ℝ) (u v : Vec) : fromSeed ground a u v = L a u v := by
  ext i j
  simp only [fromSeed, L, signed_chart, q_axis]

abbrev J := Fin 4
abbrev Planes := J → J → Mat
def space (i : J) := axis i.succ
def boostMatrix (p : Mat × Mat) (i : J) := fromSeed p 1 (space i) (axis 0)
def rotations (p : Mat × Mat) (i j : J) :=
  boostMatrix p i * boostMatrix p j - boostMatrix p j * boostMatrix p i
def standard (i j : J) := L 1 (space i) (space j)

theorem boostBracket (i j : J) : rotations ground i j = standard i j := by
  unfold rotations boostMatrix standard
  rw [from_ground, from_ground]
  ext k l
  rw [Matrix.sub_apply, Lprod, Lprod]
  have orth (r : J) : q (axis 0) (space r) = 0 := by
    simp [space, q_axis, axis]
  have timelike : q (axis 0) (axis 0) = -1 := by
    simp [q_axis, axis, sg, mark, FieldTheory.RealForm.sign]
  change _ = (fun t => L 1 (space i) (space j) t l) k
  rw [Lcol]
  simp only [displacement, generator, map_sub, map_smul, smul_eq_mul,
    timelike, orth, q_sym (space i) (axis 0), q_sym (space j) (axis 0),
    q_sym (space j) (space i), Pi.smul_apply, Pi.sub_apply]
  ring

theorem standardEntry (i j a b : J) :
    standard i j a.succ b.succ =
      (if a=i ∧ b=j then (1:ℝ) else 0) - (if a=j ∧ b=i then (1:ℝ) else 0) := by
  simp [standard, L, sg, mark, FieldTheory.RealForm.sign, space, axis]
  split_ifs <;> simp_all
end
end Single
end
