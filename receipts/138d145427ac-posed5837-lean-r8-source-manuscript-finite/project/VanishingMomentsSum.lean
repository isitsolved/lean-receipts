import VanishingMoments
/-! Bilateral summation in §9, Lemma 1. -/
noncomputable section
namespace Trinomial.VanishingMoments
open Finset
variable {m : ℕ} {n A B K E C D : ℝ} {h : ℤ → ℝ}

def weight (j : ℤ) := (1:ℝ)/(1+|(j:ℝ)|)^2

lemma weight_summable : Summable weight := by
  have hs : Summable (fun i : ℕ => (1:ℝ)/(1+i)^2) := by
    let f (i : ℕ) := (2:ℝ)/(1+i)
    apply summable_of_sum_range_le (c:=2) (fun _ => by positivity)
    intro k
    have hh (i : ℕ) (_ : i ∈ range k) : (1:ℝ)/(1+i)^2 ≤ f i - f (i+1) := by
      unfold f
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    refine (sum_le_sum (s:=range k) hh).trans ?_
    rw [sum_range_sub']
    have hk : 0 ≤ f k := by unfold f; positivity
    have h0 : f 0 = 2 := by norm_num [f]
    linarith
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [weight] using hs

def moments (h : ℤ → ℝ) (m : ℕ) :=
  ∀ i ≤ m, HasSum (fun j : ℤ => h j * (j:ℝ)^i) 0

lemma annihilate (hm : moments h m) (A B n : ℝ) :
    HasSum (fun j : ℤ => h j * truncation m A B n j) 0 := by
  have ha : HasSum (fun j : ℤ => h j * A) 0 := by
    simpa [mul_comm] using (hm 0 (Nat.zero_le m)).mul_left A
  have hg (i) (hi : i ∈ range m) :
      HasSum (fun j : ℤ => h j * (- (j:ℝ)/n)^i) 0 := by
    have hfun : (fun j : ℤ => h j * (-(j:ℝ)/n)^i) =
        fun j : ℤ => (-1/n)^i*(h j * (j:ℝ)^i) := by
      funext j
      rw [show -(j:ℝ)/n = -1/n*(j:ℝ) by ring,mul_pow]
      ring
    rw [hfun]
    simpa using (hm i (mem_range.mp hi).le).mul_left ((-1/n)^i)
  have hu := hasSum_sum (f:=fun i (j : ℤ) => h j * (-(j:ℝ)/n)^i)
    (a:=fun _ => (0:ℝ)) (s:=range m) hg
  have hz := ha.add (hu.mul_left (B/n))
  simpa only [sum_const_zero,mul_zero,add_zero,← mul_sum,truncation,mul_add,
    mul_left_comm (B/n) (h _)] using hz

lemma tail_weight (j : ℤ) (hd : |h j| ≤ D/(1+|(j:ℝ)|)^(m+4)) :
    |h j| * (1+|(j:ℝ)|)^(m+2) ≤ D * weight j := by
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
  unfold weight
  rw [show m+4=m+2+2 by omega,pow_add _ (m+2)]
  field_simp

/-- Analytic inputs are the two decay estimates (using two and m+4
derivatives respectively), the zeros of the moments and the two bounds on
the translated samples. -/
theorem convolution_estimate (hm : moments h m) (hn : 2 ≤ n) (hK : 0 ≤ K) (he : 0 ≤ E)
    (h2 : ∀ j : ℤ, |h j| ≤ C/(1+|(j:ℝ)|)^2)
    (hd : ∀ j : ℤ, |h j| ≤ D/(1+|(j:ℝ)|)^(m+4))
    (R : ℤ → ℝ)
    (h20 : ∀ j : ℤ, 2*|(j:ℝ)| ≤ n → |R j-(A+B/(n+j))| ≤ E)
    (h15 : ∀ j : ℤ, |R j| ≤ K*(1+|n+j|)^2) :
    Summable (fun j => h j * R j) ∧
    |∑' j, h j * R j| ≤ (E*C+cost m A B K*(2/n)^m*D)*(∑' j, weight j) := by
  let X := cost m A B K*(2/n)^m
  let f := fun j : ℤ => h j * (R j-truncation m A B n j)
  have hn' : 0 < n := by linarith
  have hx : 0 ≤ X := by unfold X cost; positivity
  have bound (j : ℤ) : ‖f j‖ ≤ (E*C+X*D)*weight j := by
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (pointwise m hn hK he (h20 j) (h15 j))
      (abs_nonneg (h j))).trans ?_
    have h2' : |h j| ≤ C * weight j := by simpa [weight,div_eq_mul_inv] using h2 j
    change |h j| * (E+X*(1+|(j:ℝ)|)^(m+2)) ≤ _
    linarith [mul_le_mul_of_nonneg_left h2' he,
      mul_le_mul_of_nonneg_left (tail_weight j (hd j)) hx]
  have hg := weight_summable.mul_left (E*C+X*D)
  have hs : Summable f := Summable.of_norm_bounded hg bound
  have ht := annihilate hm A B n
  have hu : HasSum (fun j => h j * R j) (∑' j, f j) := by
    simpa [f,mul_sub] using hs.hasSum.add ht
  refine ⟨hu.summable,?_⟩
  rw [hu.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum bound hg).trans_eq ?_)
  exact weight_summable.tsum_mul_left _

#print axioms weight_summable
#print axioms annihilate
#print axioms convolution_estimate
end Trinomial.VanishingMoments
