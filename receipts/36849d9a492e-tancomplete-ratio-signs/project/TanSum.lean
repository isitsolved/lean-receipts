import TanCoeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Order
namespace TanTail
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem shift_of_hasSum (r : ℕ → ℝ) (z u v : ℝ)
    (hu : HasSum (fun k => r k * z^k) u) (hv : HasSum (fun k => r (k+1)*z^k) v) :
    u = r 0 + z*v := by
  have h : HasSum (fun k => r (k+1)*z^(k+1)) (z*v) := by
    apply (hv.mul_left z).congr_fun
    intro k
    ring
  have he := (hasSum_nat_add_iff (f:=fun k => r k * z^k) 1).mp h
  simpa [add_comm] using hu.unique he

theorem mul_series {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n => ∑ k ∈ range (n+1), f k * g (n-k)) (a*b) := by
  have hfn : Summable (fun i => ‖f i‖) := by simpa only [Real.norm_eq_abs] using hf.summable.abs
  have hgn : Summable (fun i => ‖g i‖) := by simpa only [Real.norm_eq_abs] using hg.summable.abs
  rw [←hf.tsum_eq,←hg.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    hfn hgn]
  exact (summable_norm_sum_mul_range_of_summable_norm hfn hgn).of_norm.hasSum

variable (A B : ℝ) (c : ℕ → ℝ)
local notation "rinv" => coeffInv A B c

theorem coeff_product {z u v w T : ℝ} (hA : 0<A)
    (hu : HasSum (fun k => rinv k * z^k) u) (hv : HasSum (fun k => rinv (k+1)*z^k) v)
    (hw : HasSum (fun k => rinv (k+2)*z^k) w)
    (ht : HasSum (fun k => c k * z^(k+2)) T) :
    (A-B*z+T)*u = 1 := by
  have eq : A*z^2*w = B*z^2*v - T*u := by
    apply (hw.mul_left (A*z^2)).unique
    apply ((hv.mul_left (B*z^2)).sub (mul_series ht hu)).congr_fun
    intro n
    have hsum : (∑ i ∈ range (n+1), c i*z^(i+2)*(rinv (n-i)*z^(n-i))) =
        (∑ i ∈ range (n+1), c i * rinv (n-i)) * z^(n+2) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show c i*z^(i+2)*(rinv (n-i)*z^(n-i)) = c i*rinv (n-i)*(z^(i+2)*z^(n-i)) by ring,
          ←pow_add,show i+2+(n-i)=n+2 by omega]
    have hr : rinv (n+2) = (B*rinv (n+1) - ∑ i ∈ range (n+1), c i * rinv (n-i))/A := by
      rw [coeffInv,Nat.add_sub_cancel]
    rw [hsum,hr]
    field_simp
    ring
  have e1 := shift_of_hasSum _ _ _ _ hu hv
  have e2 := shift_of_hasSum (fun k => rinv (k+1)) _ _ _ hv hw
  change v = rinv 1 + z*w at e2
  rw [coeffInv] at e1
  rw [coeff_start] at e2
  have e0 : A * (1/A) = 1 := by field_simp
  have e3 : A * (B/A/A) = B * (1/A) := by field_simp
  linear_combination (A-B*z)*e1 + (A*z)*e2 + eq + e0 + z*e3

end
end TanTail


