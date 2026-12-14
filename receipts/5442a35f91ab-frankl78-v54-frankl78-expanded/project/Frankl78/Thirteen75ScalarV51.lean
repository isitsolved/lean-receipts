import Frankl78.ThirteenSharedV51
namespace Frankl78
set_option maxHeartbeats 7000000

theorem thirteen_75_numeric_v51 (a b N E S : ℕ)
    (hs : a+b+N=60) (he : E+4*S≤a+72) (hle : N≤E) (hcap : E≤7*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : ∀ i : ℕ, 12*(43*a+5*(2*i+1)*3*a) ≤
      12*(5*13*(i*(i+1)))+2*(min (16*a) (max 32 (3*(a+6)))*(E-N)))
    (hv : 4*((132-2*37)*a) ≤
      2*((a+3)*(E-N)+12*(a*a-a)+shortTripleCostV51 a*(a*S)))
    (hq : ∀ i : ℕ, 1*(4*b+2*(2*i+1)*4*b) ≤
      1*((0+5*a)*b+2*13*(i*(i+1)))+30*(E-N))
    (hq' : ∀ M : ℕ, 14≤M → 3*b+5≤4*M → 40+24*S≤3*M →
      ∀ i : ℕ, 1*(4*b+2*(2*i+1)*4*b) ≤
      1*((0+5*a)*b+2*13*(i*(i+1)))+M*(E-N)) :
    a=0 ∧ 2*b+(E-N)≤44 ∧ E-N≤22 ∧
    ((S=0 ∧ b≤10) ∨ (S=1 ∧ b≤12) ∨ (S=2 ∧ b≤13) ∨ (S=3 ∧ b≤10)) := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤20 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h10 : a≤10 := by
    by_cases h : a≤10
    · exact h
    rw [max_eq_right (by omega),min_eq_right (by omega)] at hc3
    have h2 := Nat.mul_le_mul_left (3*(a+6)) (show E-N≤78 by omega)
    omega
  have h2 := hq 2
  have h3 := hq 3
  have h4 := hq 4
  have h5 := hq 5
  have h7 := hq 7
  have h9 := hq 9
  clear hc hq
  have hmain : (a=0 ∧ ((S=0 ∧ b≤18) ∨ (S=1 ∧ b≤16) ∨ (S=2 ∧ b≤13) ∨
      (S=3 ∧ b≤10))) ∨ (a=1 ∧ S≤1 ∧ b≤21) ∨ (a=4 ∧ S=0 ∧ b≤27) := by
    interval_cases a <;> norm_num [shortTripleCostV51] at hc0 hc1 hc2 hc3 hv h2 h3 h4 h5 h7 h9 <;> omega
  by_cases hS : S≤1
  · have h22 := hq' 22 (by omega) (by omega) (by omega)
    have h22a := h22 3
    have h22b := h22 5
    have h22c := h22 7
    have hmid : (a=0 ∧ ((S=0 ∧ b≤14) ∨ (S=1 ∧ b≤12))) ∨ (a=1 ∧ S=0 ∧ b≤16) := by
      have h : a=0 ∨ a=1 ∨ a=4 := by omega
      rcases h with h|h|h <;> subst a <;>
        norm_num [shortTripleCostV51] at hc0 hc1 hc2 hc3 hv h22a h22b h22c <;> omega
    by_cases hs0 : S=0
    · have h14 := hq' 14 (by omega) (by omega) (by omega)
      have h14a := h14 3
      have h14b := h14 5
      have h : a=0 ∨ a=1 := by omega
      rcases h with h|h <;> subst a <;>
        norm_num [shortTripleCostV51] at hv h14a h14b <;> omega
    omega
  omega

#print axioms thirteen_75_numeric_v51
end Frankl78
