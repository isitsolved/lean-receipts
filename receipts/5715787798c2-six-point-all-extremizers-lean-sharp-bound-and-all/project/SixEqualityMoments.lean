import SixEqualityCoordinates

namespace SixEquality

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

private theorem fin3 : ((2 : Fin 5).succ : V) = 3 := rfl
private theorem fin4 : ((2 : Fin 4).succ.succ : V) = 4 := rfl
private theorem fin5 : ((2 : Fin 3).succ.succ.succ : V) = 5 := rfl

private theorem last_coordinate (x : V → ℝ) (hz : ∑ v, x v=0) :
    x 5 = -(x 0+x 1+x 2+x 3+x 4) := by
  norm_num [Fin.sum_univ_succ] at hz
  simp only [fin3,fin4,fin5] at hz
  linarith

theorem projected_squares (x : V → ℝ) (hz : ∑ v, x v = 0) :
    sqSum (projection x) = 3*sqSum x := by
  have hf := last_coordinate x hz
  norm_num [sqSum,projection,sign,Fin.sum_univ_succ]
  simp only [fin3,fin4,fin5]
  rw [hf]
  ring

private def squareGaps (x : V → ℝ) : ℝ :=
      ((x 0)^2-(x 1)^2)^2 +
      ((x 0)^2-(x 2)^2)^2 +
      ((x 0)^2-(x 3)^2)^2 +
      ((x 0)^2-(x 4)^2)^2 +
      ((x 0)^2-(x 5)^2)^2 +
      ((x 1)^2-(x 2)^2)^2 +
      ((x 1)^2-(x 3)^2)^2 +
      ((x 1)^2-(x 4)^2)^2 +
      ((x 1)^2-(x 5)^2)^2 +
      ((x 2)^2-(x 3)^2)^2 +
      ((x 2)^2-(x 4)^2)^2 +
      ((x 2)^2-(x 5)^2)^2 +
      ((x 3)^2-(x 4)^2)^2 +
      ((x 3)^2-(x 5)^2)^2 +
      ((x 4)^2-(x 5)^2)^2

theorem projected_fourth_bound (x : V → ℝ) (hz : ∑ v, x v = 0) :
    18 * fourth (projection x) ≤ 5*(sqSum (projection x))^2 := by
  have hf := last_coordinate x hz
  have he : 5*(sqSum (projection x))^2-18*fourth (projection x) = 9*squareGaps x := by
    rw [projected_squares x hz]
    norm_num [fourth,projection,sqSum,sign,Fin.sum_univ_succ,squareGaps]
    simp only [fin3,fin4,fin5]
    rw [hf]
    ring
  have hp : 0 ≤ squareGaps x := by unfold squareGaps; positivity
  linarith

theorem sign_squares (i : H) : sqSum (sign i) = 6 := by
  fin_cases i <;> norm_num [sqSum, sign, Fin.sum_univ_succ]

/-- Squared distance from the line spanned by the sign vector of the partition. -/
theorem projection_residual (x : V → ℝ) (i : H) :
    3 * sqSum (fun v => x v - (projection x i)/3 * sign i v) =
    3*sqSum x - 2*(projection x i)^2 := by
  let P := projection x i
  have hi := sign_squares i
  change ∑ v, (sign i v)^2 = 6 at hi
  have hp : ∑ v, sign i v*x v = 2*P := by dsimp [P,projection]; ring
  have point (v : V) : (x v - P/3 * sign i v)^2 =
      (x v)^2 - (2*P/3)*(sign i v*x v) + (P/3)^2*(sign i v)^2 := by ring
  change 3 * (∑ v, (x v-P/3*sign i v)^2) = 3 * (∑ v, (x v)^2) - 2*P^2
  simp only [point, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hi]
  ring

theorem projection_bound (x : V → ℝ) (hz : ∑ v, x v = 0) (i : H) :
    2*(projection x i)^2 ≤ sqSum (projection x) := by
  rw [projected_squares x hz]
  have hpos := sq_nonnegative (fun v => x v-projection x i/3*sign i v)
  linarith [projection_residual x i]

theorem coordinates_on_partition (x : V → ℝ) (hz : ∑ v, x v = 0) (i : H)
    (hi : 2*(projection x i)^2 = sqSum (projection x)) :
    ∀ v, x v = (projection x i)/3 * sign i v := by
  rw [projected_squares x hz] at hi
  intro v
  have h := single_sq_le (fun k => x k-projection x i/3*sign i k) v
  have hr := projection_residual x i
  nlinarith only [hr,h,hi,sq_nonneg (x v-projection x i/3*sign i v)]

end SixEquality
