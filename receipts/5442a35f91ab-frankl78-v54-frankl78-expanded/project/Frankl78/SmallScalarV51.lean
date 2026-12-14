import Frankl78.LowScalarV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2400000

theorem small_scalar_v51 {j t p s m r : ℕ} (hc : Low51.Scalar j t p s m r)
    (ht : 2≤t) (ht' : t≤9) (hj : 3≤j) (hjt : j+t≤13) (hj9 : j≤9) :
    (j+t≤12 → p≤t+20) ∧ p≤t+21 ∧ (j+t≤11 → p≤2*j+3*t-6) := by
  obtain ⟨hs,hw,hp,h2,h3,h4,h5⟩ := hc
  have hs9 : s≤9 := by omega
  by_cases hs4 : s=4
  · have hr := h4 hs4
    rw [hs4] at hw hp
    norm_num [Nat.choose] at hp
    interval_cases t <;> omega
  have bound : 2*p≤j*t+max (2*t) (3*t-6) := by
    by_cases h : s≤2
    · have := Nat.mul_le_mul_right t h
      omega
    by_cases h' : s=3
    · have := h3 h'
      rw [h'] at hw
      omega
    have hphys := h5 (by omega)
    have hr : 9*s≤2*r+18 := by
      have : 5≤s := by omega
      interval_cases s <;> norm_num [Nat.choose] at hphys <;> omega
    have hs2 : 2≤s := by omega
    have := Nat.mul_le_mul_left (s-2) ht'
    rw [Nat.sub_mul,Nat.sub_mul] at this
    omega
  clear hs hw hp h2 h3 h4 h5 hs9 hs4
  interval_cases t <;> omega

#print axioms small_scalar_v51
end Frankl78
