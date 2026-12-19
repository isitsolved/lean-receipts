import Frankl78.TenTangentsV53
namespace Frankl78.D10V53
set_option maxHeartbeats 30000000
set_option maxRecDepth 4000

theorem triple_reduction (m a p l r e c : ℕ) (hm : 6≤m ∧ m≤10) (ha : a≤14)
    (hp : 83≤p+7*m) (hq : 3*m+c≤p+25)
    (hlo : 7≤c) (hl : 14*l+7*r≤2*c) (he : e+c≤16+p+5*l)
    (ht : m≤9 → 50*p≤120*a+630) (ht' : m=10 → 70*p≤120*a+1000)
    (hr : m=10 → 2≤r)
    (hc : ∀ i : ℕ,6*(43*a+5*(2*i+1)*3*a) ≤ 6*(10*l*a+5*m*(i*(i+1)))+
      min (16*a) (max (16*r) (3*(a+6)))*e) :
    m=10 ∧ l=0 ∧ ((r=2 ∧ a≤2) ∨ (r=3 ∧ a≤3)) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  clear hc
  by_cases h : 8≤r
  · generalize hq' : min (16*a) (max (16*r) (3*(a+6)))*e=v at h0 h1 h2 h3
    have hv : v≤16*a*e := by rw [←hq']; exact Nat.mul_le_mul_right _ (min_le_left _ _)
    clear hq'
    interval_cases a <;> norm_num at h0 h1 h2 h3 hv <;> omega
  obtain ⟨hm6,hm10⟩ := hm
  have : r≤7 := by omega
  interval_cases r <;> interval_cases a <;> norm_num at h0 h1 h2 h3 <;> first | omega | interval_cases m <;> omega

#print axioms triple_reduction
end Frankl78.D10V53
