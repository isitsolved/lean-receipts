import E19.Bessel

/-!
# Two-column bound on the negative part

The squared weights of the antisymmetric directions have row sums at
most one and column sums at most one. The two columns can occupy at most
the two largest squared Schmidt products.
-/
noncomputable section
namespace E19.Test
open Matrix Frames Factors RankOne
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

private theorem squares {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : p+q+r ≤ 1) (a b c : ℝ) :
    (a*p+b*q+c*r)^2 ≤ a^2*p+b^2*q+c^2*r := by
  have hz := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ a^2*p+b^2*q+c^2*r by positivity)
  linarith only [hz, mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a-b)),
    mul_nonneg (mul_nonneg hq hr) (sq_nonneg (b-c)),
    mul_nonneg (mul_nonneg hp hr) (sq_nonneg (a-c))]

private theorem packing {p q r A B C L : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (h : p+q+r ≤ 2) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hab : A+B ≤ L) (hac : A+C ≤ L) (hbc : B+C ≤ L) :
    A*p+B*q+C*r ≤ L := by
  let z := min (min A B) C
  have hz : 0 ≤ z := le_min (le_min ha hb) hc
  have za : z ≤ A := (min_le_left _ _).trans (min_le_left _ _)
  have zb : z ≤ B := (min_le_left _ _).trans (min_le_right _ _)
  have zc : z ≤ C := min_le_right _ _
  have hl : A+B+C-z ≤ L := by
    unfold z
    simp only [min_def]
    split_ifs <;> linarith
  linarith only [hl, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr za),
    mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr zb),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr zc), mul_le_mul_of_nonneg_left h hz]

def loss (d : Three → ℝ) (x : Sites → ℂ) : ℝ :=
  d 0*d 1*minus x 0 1 + d 0*d 2*minus x 0 2 + d 1*d 2*minus x 1 2

theorem combined {x y : Sites → ℂ} (h : OrthoPair x y) (d : Three → ℝ) :
    loss d x ^ 2 + loss d y ^ 2 ≤ mass d ^ 2 / 4 := by
  have htot : (minus x 0 1 + minus y 0 1) + (minus x 0 2 + minus y 0 2) +
      (minus x 1 2 + minus y 1 2) ≤ 2 := by
    linarith only [total h.left, total h.right]
  have hp := packing (pair_bound h 0 1 (by decide)) (pair_bound h 0 2 (by decide))
    (pair_bound h 1 2 (by decide)) htot (sq_nonneg (d 0*d 1)) (sq_nonneg (d 0*d 2))
    (sq_nonneg (d 1*d 2)) (L := mass d ^ 2 / 4)
    (by unfold mass; linarith only [sq_nonneg (d 0^2 - d 1^2 - d 2^2)])
    (by unfold mass; linarith only [sq_nonneg (d 1^2 - d 0^2 - d 2^2)])
    (by unfold mass; linarith only [sq_nonneg (d 2^2 - d 0^2 - d 1^2)])
  have hs (v : Sites → ℂ) (hv : star v ⬝ᵥ v = 1) :=
    squares (nonnegative v 0 1) (nonnegative v 0 2) (nonnegative v 1 2)
      (total hv) (d 0*d 1) (d 0*d 2) (d 1*d 2)
  unfold loss
  linarith only [hp, hs x h.left, hs y h.right]

theorem lower {d : Three → ℝ} (hd : ∀ i, 0 ≤ d i) (x : Sites → ℂ) :
    -loss d x ≤ value d x := by
  have hp (i j : Three) : 0 ≤ plus x i j := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  have hn (i : Three) := mul_nonneg (sq_nonneg (d i)) (Complex.normSq_nonneg (x (i,i)))
  have hv (i j : Three) := mul_nonneg (mul_nonneg (hd i) (hd j)) (hp i j)
  unfold loss value
  linarith only [hn 0, hn 1, hn 2, hv 0 1, hv 0 2, hv 1 2]

theorem diagonal_nonneg {x y : Sites → ℂ} (h : OrthoPair x y) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : s^2+t^2 ≤ 4)
    {d : Three → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ star (ket d) ⬝ᵥ (pt (1 + spikes x y s t) *ᵥ ket d) := by
  have hn : 0 ≤ mass d := by unfold mass; positivity
  have hcs : (s*loss d x + t*loss d y)^2 ≤ mass d ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left (combined h d) (show 0 ≤ s^2+t^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hr (show 0 ≤ mass d^2/4 by positivity)
    linarith only [h₁,h₂,sq_nonneg (s*loss d y - t*loss d x)]
  have hle : s*loss d x + t*loss d y ≤ mass d := le_of_sq_le_sq hcs hn
  rw [test_form, Complex.zero_le_real]
  linarith only [hle, mul_le_mul_of_nonneg_left (lower hd x) hs,
    mul_le_mul_of_nonneg_left (lower hd y) ht]

end E19.Test
