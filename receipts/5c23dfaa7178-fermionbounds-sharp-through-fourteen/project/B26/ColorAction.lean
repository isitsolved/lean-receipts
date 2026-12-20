import B26.ColorOrbit
import B26.ThreeForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Multiplying three-by-three matrices and applying them to the
three copies of the exterior algebra. -/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

variable {R : Type} [CommRing R]
def mm (A B : Mat R) : Mat R := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

abbrev Flags := Bool × Bool × Bool
def occ (s : Flags) := occupancy s.1 s.2.1 s.2.2

lemma top_as_det (A : Mat R) : top A = Matrix.det (Matrix.of A) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, top, pair, first, second]
  ring

lemma top_mul (A B : Mat R) : top (mm A B) = top A * top B := by
  have h : Matrix.of (mm A B) = Matrix.of A * Matrix.of B := by
    ext i j
    simp [mm, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]
  rw [top_as_det, top_as_det, top_as_det, h, Matrix.det_mul]

set_option maxHeartbeats 600000 in
lemma cauchy_binet (A B : Mat R) (s t : Occup) :
    minor (mm A B) s t =
      ∑ u : Flags, minor A s (occ u) * minor B (occ u) t := by
  cases s <;> cases t <;>
    simp only [Flags, Fintype.sum_prod_type, Fintype.sum_bool, occ, occupancy, minor,
      zero_mul, mul_zero, one_mul, zero_add, add_zero, top_mul]
  · simp only [mm]; ring
  · simp only [pair, first, second, mm]; ring

variable {ι : Type} [LinearOrder ι] [Fintype ι]

def flags (ι : Type) [LinearOrder ι] [Fintype ι] : Config ι ≃ (ι → Flags) where
  toFun s i := (decide (i ∈ s.1), decide (i ∈ s.2.1), decide (i ∈ s.2.2))
  invFun f := (univ.filter fun i => (f i).1,
    univ.filter fun i => (f i).2.1, univ.filter fun i => (f i).2.2)
  left_inv s := by simp
  right_inv f := by funext i; simp

lemma block_mul (A B : Mat R) (s t : Config ι) :
    block (mm A B) s t = ∑ u : Config ι, block A s u * block B u t := by
  let f (i : ι) (u : Flags) := minor A (site i s) (occ u) * minor B (occ u) (site i t)
  calc
    _ = ∏ i, ∑ u : Flags, f i u :=
      prod_congr rfl fun i _ => cauchy_binet A B (site i s) (site i t)
    _ = ∑ g : ι → Flags, ∏ i, f i (g i) := Fintype.prod_sum f
    _ = _ := by
      symm
      apply Fintype.sum_equiv (flags ι)
      intro u
      rw [block, block, ← prod_mul_distrib]
      rfl

abbrev Vector (ι : Type) := Config ι → ℂ

def act (A : Mat ℂ) (u : Vector ι) : Vector ι := fun s =>
  ∑ t, block A s t * u t

def dot (u v : Vector ι) : ℂ := ∑ s, conj (u s) * v s

def adj (A : Mat ℂ) : Mat ℂ := fun i j => conj (A j i)

lemma act_mul (A B : Mat ℂ) (u : Vector ι) :
    act (mm A B) u = act A (act B u) := by
  funext s
  simp only [act, block_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma act_smul (A : Mat ℂ) (z : ℂ) (u : Vector ι) :
    act A (z • u) = z • act A u := by
  funext s
  simp [act, mul_sum, mul_left_comm]

omit [LinearOrder ι] in
lemma dot_smul_left (z : ℂ) (u v : Vector ι) :
    dot (z • u) v = conj z * dot u v := by
  simp [dot, mul_sum, mul_assoc]

omit [LinearOrder ι] in
lemma dot_smul_right (z : ℂ) (u v : Vector ι) :
    dot u (z • v) = z * dot u v := by
  simp [dot, mul_sum, mul_left_comm]

omit [LinearOrder ι] in
lemma dot_flip (u v : Vector ι) : conj (dot u v) = dot v u := by
  simp [dot, mul_comm]

lemma minor_adj (A : Mat ℂ) (s t : Occup) :
    minor (adj A) s t = conj (minor A t s) := by
  cases s <;> cases t <;> simp [minor, top, pair, first, second, adj] <;> ring

lemma block_adj (A : Mat ℂ) (s t : Config ι) :
    block (adj A) s t = conj (block A t s) := by
  simp only [block, map_prod, minor_adj]

lemma dot_adjoint (A : Mat ℂ) (u v : Vector ι) :
    dot u (act (adj A) v) = dot (act A u) v := by
  simp only [dot, act, block_adj, mul_sum, map_sum, sum_mul, map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma dot_adjoint' (A : Mat ℂ) (u v : Vector ι) :
    dot u (act A v) = dot (act (adj A) u) v := by
  simpa [show adj (adj A) = A from by funext i j; simp [adj]] using dot_adjoint (adj A) u v

lemma dot_tensor (x y z a b c : State ι) :
    dot (amp x y z) (amp a b c) = innerC x a * innerC y b * innerC z c := by
  simp only [dot, Fintype.sum_prod_type, amp, map_mul, conj_shuffle, innerC, sum_mul]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  calc
    _ = (shuffle s t u * shuffle s t u) *
        (conj (x s) * a s * (conj (y t) * b t) * (conj (z u) * c u)) := by ring
    _ = _ := by rw [shuffle_sq, one_mul]

def evaluate (A : Mat ℂ) := atMat (RingHom.id ℂ) A

lemma evaluate_orbit (A : Mat ℂ) (x y z : State ι) :
    evaluate A (orbit x y z) = dot (amp x y z) (act A (amp x y z)) := by
  simp only [evaluate, at_orbit, entry, RingHom.id_apply, dot, act, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end B26.Color
