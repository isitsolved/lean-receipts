import B26.Scalar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
For two orthonormal three-forms, take the natural orbitals of the difference
of their one-body matrices. Let x be the difference of their occupations,
and w the difference of their pair occupations, with both orders counted.
The identity below bounds the Hilbert-Schmidt norm of the two-body difference
from below, using only its diagonal. This step does not assume pairing.
-/
namespace B26.Three
noncomputable section
open Finset
variable {ι : Type*} [Fintype ι]


def one (x : ι → ℝ) := ∑ i, x i ^ 2

def two (w : ι → ι → ℝ) := ∑ i, ∑ j, w i j ^ 2

theorem contraction_bound (x : ι → ℝ) (w : ι → ι → ℝ)
    (hd : 2 < Fintype.card ι) (ht : ∑ i, x i = 0)
    (hs : ∀ i j, w i j = w j i) (hz : ∀ i, w i i = 0)
    (hr : ∀ i, ∑ j, w i j = 2*x i) :
    8 * one x ≤ ((Fintype.card ι:ℝ) - 2) * two w := by
  classical
  let d : ℝ := Fintype.card ι
  have h : 0 < d-2 := sub_pos.mpr (by unfold d; exact_mod_cast hd)
  have hc : ∀ j, ∑ i, w i j = 2*x j := fun j =>
    (sum_congr rfl fun i _ => hs i j).trans (hr j)
  have sq : ∑ i, ∑ j, ((d-2)*w i j - 2*(x i+x j))^2 =
      (d-2)^2 * two w - 16*(d-2)*one x + 8*d*one x := by
    have e : ∀ i j, ((d-2)*w i j - 2*(x i+x j))^2 =
        (d-2)^2 * (w i j)^2 - 4*(d-2)*(x i*w i j + x j*w i j) +
        4*((x i)^2 + (x j)^2) + 8*(x i*x j) := by intros; ring
    have m : ∑ i, ∑ j, x j*w i j = 2*one x := by
      rw [sum_comm]
      simp_rw [← mul_sum, hc]
      unfold one
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have m' : ∑ i, ∑ j, x i*w i j = 2*one x := by
      simp_rw [← mul_sum, hr]
      unfold one
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have f : ∑ i : ι, ∑ _j : ι, (x i)^2 = d*one x := by
      unfold one d
      simp [← mul_sum]
    have g : ∑ _i : ι, ∑ j : ι, (x j)^2 = d*one x := by
      unfold one d
      simp
    simp only [e, sum_add_distrib, sum_sub_distrib]
    simp only [← mul_sum]
    simp only [sum_add_distrib, ← mul_sum, hr, ht, mul_zero, sum_const_zero]
    simp only [← mul_sum, hr] at m'
    unfold two
    rw [m,m',f,g]
    ring
  have lower : 16 * one x ≤ ∑ i, ∑ j, ((d-2)*w i j - 2*(x i+x j))^2 := by
    unfold one
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ = ((d-2)*w i i - 2*(x i+x i))^2 := by rw [hz]; ring
      _ ≤ _ := single_le_sum (f := fun j => ((d-2)*w i j - 2*(x i+x j))^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [sq] at lower
  change 8 * one x ≤ (d-2) * two w
  apply le_of_mul_le_mul_left _ h
  linarith

/-- The scalar last step for the three-versus-three cut. The input E denotes
the squared Hilbert-Schmidt distance of the two pair matrices. It is at
least the sum of the squared differences of the diagonal entries. -/
theorem gap_bound (x : ι → ℝ) (w : ι → ι → ℝ)
    (hd : 6 ≤ Fintype.card ι) (ht : ∑ i, x i = 0)
    (hs : ∀ i j, w i j = w j i) (hz : ∀ i, w i i = 0)
    (hr : ∀ i, ∑ j, w i j = 2*x i)
    (E : ℝ) (hE : two w ≤ 2*E) (hX : one x ≤ 2) :
    1 + (one x-E)/2 ≤ 2 - 4/((Fintype.card ι:ℝ)-2) := by
  have hd' : (6:ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have h := contraction_bound x w (by omega) ht hs hz hr
  have hpos : (0:ℝ) < Fintype.card ι - 2 := by linarith
  rw [le_sub_comm, div_le_iff₀ hpos]
  linarith [mul_le_mul_of_nonneg_left hE hpos.le,
    mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hd')]

end
end B26.Three
