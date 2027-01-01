import Erdos404.Q2DenseStop
namespace Erdos404.Restart

/-- Solve the high-digit equation above one occupied low residue. -/
theorem high_digit_solution {d N u x a : ℤ}
    (unit : ∃ v w : ℤ, u*v = 1 + N*w) (low : d ∣ x-a) :
    ∃ y : ℤ, d*N ∣ x-(a+d*u*y) := by
  obtain ⟨v,w,h⟩ := unit
  obtain ⟨q,hq⟩ := low
  refine ⟨v*q,-q*w,?_⟩
  linear_combination hq - d*q*h

/-- Two distinct lifts of one low residue suffice against any one missing
suffix class. The conclusion holds at the full precision d*N. -/
theorem two_lifts_cover {d m N u x a b c : ℤ} {T : ℤ → Prop}
    (unit : ∃ v w : ℤ, u*v = 1 + N*w)
    (depth : m ∣ N)
    (seed : ∀ y : ℤ, ¬ m ∣ y-c → T y)
    (lowA : d ∣ x-a) (lowB : d ∣ x-b)
    (distinct : ¬ d*m ∣ a-b) :
    ∃ y : ℤ, T y ∧ (d*N ∣ x-(a+d*u*y) ∨ d*N ∣ x-(b+d*u*y)) := by
  obtain ⟨r,hr⟩ := high_digit_solution unit lowA
  obtain ⟨s,hs⟩ := high_digit_solution unit lowB
  by_cases ar : m ∣ r-c
  · by_cases bs : m ∣ s-c
    · exfalso
      apply distinct
      have weak : d*m ∣ d*N := mul_dvd_mul_left d depth
      have sub := dvd_sub (dvd_trans weak hs) (dvd_trans weak hr)
      have diff : m ∣ r-s := by
        simpa only [sub_sub_sub_cancel_right] using dvd_sub ar bs
      have corr : d*m ∣ d*u*(r-s) := by
        rw [mul_assoc]
        exact mul_dvd_mul_left d (dvd_mul_of_dvd_right diff u)
      have e : (x-(b+d*u*s)) - (x-(a+d*u*r)) - d*u*(r-s) = a-b := by ring
      rw [← e]
      exact dvd_sub sub corr
    · exact ⟨s,seed _ bs,Or.inr hs⟩
  · exact ⟨r,seed _ ar,Or.inl hr⟩

end Erdos404.Restart

namespace Erdos404.Restart
open Erdos404.Foundations Finset

/-- Integer derivative of the rising product, evaluated by the product rule. -/
def jumpSlope (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => jumpSlope x i * (x + ((i+1:ℕ):ℤ)) + risingProd x i

theorem affine_product (x d m j : ℤ) (depth : m ∣ d) (i : ℕ) :
    d*m ∣ risingProd (x+d*j) i - (risingProd x i + d*j*jumpSlope x i) := by
  induction i with
  | zero => simp [risingProd_zero,jumpSlope]
  | succ i ih =>
    rw [risingProd_succ, risingProd_succ, jumpSlope]
    obtain ⟨q,hq⟩ := ih
    obtain ⟨k,hk⟩ := depth
    refine ⟨q * (x+d*j+((i+1:ℕ):ℤ)) + k*j*j*jumpSlope x i,?_⟩
    linear_combination (x+d*j+((i+1:ℕ):ℤ))*hq + d*j*j*jumpSlope x i*hk

theorem affine_subset (x d m j : ℤ) (depth : m ∣ d) (S : Finset ℕ) :
    d*m ∣ (∑ i ∈ S, risingProd (x+d*j) i) -
      ((∑ i ∈ S, risingProd x i) + d*j*(∑ i ∈ S, jumpSlope x i)) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact dvd_sum fun i _ => affine_product x d m j depth i

end Erdos404.Restart
