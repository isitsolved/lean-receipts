import Frankl78.HighCostV51
namespace Frankl78
set_option maxHeartbeats 10000000

def highQCoefV51 (n b : ℕ) := max (if n=13 then 54 else 50) (3*b+5)

theorem high_quad_scalar_v51 (n a b D N : ℕ)
    (hn : n=13 ∨ n=14) (hs : a+b+N≤56)
    (hd : D≤2*a+b+(if n=13 then 6 else 19))
    (hcharge : (if n=13 then 150 else 210)*a ≤ max 10 (a+3)*D)
    (hq : ∀ i : ℕ, (n-9)*((12*n+8*(2*i+1))*b) ≤
        (n-9)*((144+5*a)*b+2*n*(i*(i+1))) + highQCoefV51 n b*D) :
    a≤1 ∧ b≤7 := by
  have hh : 150*a≤max 10 (a+3)*D := by split at hcharge <;> omega
  have hD : D≤a+75 := by split at hd <;> omega
  have ha : a≤7 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have hv := hh.trans (Nat.mul_le_mul_left _ (show D≤131 by omega))
    have ha' : a≤20 := by omega
    have := hh.trans (Nat.mul_le_mul_left _ (show D≤95 by omega))
    omega
  rw [max_eq_left (by omega)] at hh hcharge
  have ha' : a≤5 := by omega
  have h6 := hq 6
  have h2 := hq 2
  have h4 := hq 4
  have hS := Nat.mul_le_mul_right b (show 144+5*a≤169 by omega)
  have hb : b≤40 := by
    by_contra! h
    unfold highQCoefV51 at h6
    rw [max_eq_right (by split <;> omega)] at h6
    have hx := Nat.mul_le_mul_left (3*b+5) (show D≤80 by omega)
    rcases hn with rfl|rfl <;> norm_num at h6 <;> omega
  have ha'' : a≤3 := by rcases hn with rfl|rfl <;> norm_num at hd hcharge <;> omega
  have hS' := Nat.mul_le_mul_right b (show 144+5*a≤159 by omega)
  have hb' : b≤22 := by
    by_contra! h
    unfold highQCoefV51 at h6
    rw [max_eq_right (by split <;> omega)] at h6
    rcases hn with rfl|rfl <;> norm_num at h6 hd hcharge
    · have hx := Nat.mul_le_mul_left (3*b+5) (show D≤52 by omega)
      omega
    · have hx := Nat.mul_le_mul_left (3*b+5) (show D≤65 by omega)
      omega
  have hb'' : b≤14 := by
    have hx := Nat.mul_le_mul_right D (show highQCoefV51 n b≤71 by unfold highQCoefV51; split <;> omega)
    rcases hn with rfl|rfl <;> norm_num at hx h4 hd hcharge <;> omega
  rcases hn with rfl|rfl <;> norm_num [highQCoefV51] at hd h2 hcharge
  · rw [max_eq_left (by omega)] at h2
    interval_cases a <;> norm_num at h2 <;> omega
  · rw [max_eq_left (by omega)] at h2
    interval_cases a <;> norm_num at h2 <;> omega

theorem high_pent_scalar_v51 (n a b c D N : ℕ)
    (hn : n=13 ∨ n=14) (hs : 68≤a+b+N+n+1) (hs' : a+b+N≤56)
    (hd : D≤2*a+b+(if n=13 then 6 else 19))
    (hc : c≤N) (hc' : N≤D+c) (ha : a≤1) (hb : b≤7)
    (hp : ∀ i : ℕ, (n-11)*((16*n+10*(2*i+1))*c) ≤
        (n-11)*((248+4*(a+b))*c+2*n*(i*(i+1))) + 230*(D+c-N)) : False := by
  have hS := Nat.mul_le_mul_right c (show 248+4*(a+b)≤280 by omega)
  have h7 := hp 7
  have h9 := hp 9
  have h12 := hp 12
  have h15 := hp 15
  rcases hn with rfl|rfl <;> norm_num at h7 h9 h12 h15 hd <;> omega

#print axioms high_quad_scalar_v51
#print axioms high_pent_scalar_v51
end Frankl78
