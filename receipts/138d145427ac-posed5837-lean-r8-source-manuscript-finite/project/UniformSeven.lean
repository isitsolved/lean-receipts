import FourierData

/-! §4. An explicit growth consequence of the trace estimate in (7). -/
noncomputable section
open Real
namespace Trinomial.Uniform

theorem seven_growth_bound {b t : ℕ} (ht0 : t ≠ 0) {M N L E : ℝ} (hm : 100000000 ≤ M) (hn : M^(t+42+4*b) < N)
    (hl : 1 ≤ L) (he : 1 ≤ E) (hN : N=L*E)
    (h : 1/(4*L) ≤ M^21 * √N / E) : M^b ≤ L := by
  have hm0 : 0 < M := by linarith
  have hm1 : 1 ≤ M := by linarith
  have hl0 : 0 < L := by linarith
  have he0 : 0 < E := by linarith
  have hn0 : 0 < N := lt_trans (by positivity) hn
  have hs : 0 < √N := Real.sqrt_pos.mpr hn0
  have hh : E ≤ M^21 * √N * (4*L) := by
    simpa using (div_le_div_iff₀ (by positivity : 0 < 4*L) he0).mp h
  have ht : √N ≤ 4*M^21*L^2 := by
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = L*E := (Real.mul_self_sqrt hn0.le).trans hN
      _ ≤ L*(M^21 * √N * (4*L)) := mul_le_mul_of_nonneg_left hh hl0.le
      _ = _ := by ring
  have hu : N ≤ 16*M^42*L^4 := by
    calc
      _ = (√N)^2 := (Real.sq_sqrt hn0.le).symm
      _ ≤ (4*M^21*L^2)^2 := by gcongr
      _ = _ := by ring
  by_contra! hlt
  have hh' : 16 ≤ M^t := by
    have h16 : 16 ≤ M := by linarith
    exact h16.trans (le_self_pow₀ hm1 ht0)
  apply hn.not_ge
  calc
    _ ≤ 16*M^42*L^4 := hu
    _ ≤ M^t*M^42*(M^b)^4 := by gcongr
    _ = _ := by rw [pow_add,pow_add, Nat.mul_comm 4 b,pow_mul]

theorem seven_growth {M N L E : ℝ} (hm : 100000000 ≤ M) (hn : M^604 < N)
    (hl : 1 ≤ L) (he : 1 ≤ E) (hN : N=L*E)
    (h : 1/(4*L) ≤ M^21 * √N / E) : M^100 ≤ L := by
  exact seven_growth_bound (t:=162) (by decide) hm hn hl he hN h

theorem seven_growth_full {M N L E : ℝ} (hm : 100000000 ≤ M) (hn : M^1000 < N)
    (hl : 1 ≤ L) (he : 1 ≤ E) (hN : N=L*E)
    (h : 1/(4*L) ≤ M^21 * √N / E) : M^200 ≤ L := by
  exact seven_growth_bound (t:=158) (by decide) hm hn hl he hN h

#print axioms seven_growth_full
#print axioms seven_growth
end Trinomial.Uniform
