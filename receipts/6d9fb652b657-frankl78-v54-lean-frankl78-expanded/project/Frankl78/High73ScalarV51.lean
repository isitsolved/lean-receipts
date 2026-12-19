import Frankl78.HighRootsV51
namespace Frankl78
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000

theorem high_73_scalar_v51 (n a b c D N : ℕ) (hn : n=14 ∨ n=15)
    (hs : a+b+N+n+1=72)
    (hd : D≤2*a+b+(if n=14 then 23 else 35))
    (hc : c≤N) (hc' : N≤D+c)
    (hcharge : (if n=14 then 204 else 273)*a≤max 10 (a+3)*D)
    (hq : ∀ i : ℕ, (n-10)*((12*n+8*(2*i+1))*b) ≤
        (n-10)*((148+5*a)*b+2*n*(i*(i+1))) + max 54 (3*b+5)*(D+c-N))
    (hp : ∀ i : ℕ, (n-11)*((16*n+10*(2*i+1))*c) ≤
        (n-11)*((255+4*(a+b))*c+2*n*(i*(i+1))) + 240*(D+c-N)) : False := by
  have hD : D≤a+92 := by rcases hn with rfl|rfl <;> norm_num at hd <;> omega
  have hh : 204*a≤max 10 (a+3)*D := by split at hcharge <;> omega
  have ha : a≤7 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have hv := hh.trans (Nat.mul_le_mul_left _ (show D≤149 by omega))
    have ha' : a≤8 := by omega
    have := hh.trans (Nat.mul_le_mul_left _ (show D≤100 by omega))
    omega
  rw [max_eq_left (by omega)] at hh hcharge
  have ha' : a≤4 := by omega
  set E := D+c-N with he
  have hE : E≤D := by omega
  have hb : b≤25 := by
    by_contra! h
    have h6 := hq 6
    rw [max_eq_right (by omega)] at h6
    have hA := Nat.mul_le_mul_right b (show 148+5*a≤168 by omega)
    have hB := Nat.mul_le_mul_left (3*b+5) (show E≤b+(if n=14 then 31 else 43) by
      rcases hn with rfl|rfl <;> norm_num at hd ⊢ <;> omega)
    have hC : b*b+26*57≤83*b := by
      have lo : (26:ℤ)≤b := by omega
      have hi : (b:ℤ)≤57 := by omega
      have zz := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
      zify
      nlinarith only [zz]
    rcases hn with rfl|rfl <;> norm_num at hB h6 <;> nlinarith only [h,h6,hA,hB,hC]
  have ha'' : a≤2 := by rcases hn with rfl|rfl <;> norm_num at hd hcharge <;> omega
  have hb' : b≤16 := by
    by_contra! h
    have h4 := hq 4
    rw [max_eq_right (by omega)] at h4
    have hA := Nat.mul_le_mul_right b (show 148+5*a≤158 by omega)
    have hB := Nat.mul_le_mul_left (3*b+5) (show E≤b+(if n=14 then 27 else 39) by
      rcases hn with rfl|rfl <;> norm_num at hd ⊢ <;> omega)
    have hC : b*b+17*25≤42*b := by
      have lo : (17:ℤ)≤b := by omega
      have hi : (b:ℤ)≤25 := by omega
      have zz := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
      zify
      nlinarith only [zz]
    rcases hn with rfl|rfl <;> norm_num at hB h4 <;> nlinarith only [h,h4,hA,hB,hC]
  have hq1 := hq 1
  have hq3 := hq 3
  have hq4 := hq 4
  rw [max_eq_left (by omega)] at hq1 hq3 hq4
  have hp5 := hp 5
  have hp9 := hp 9
  have hp13 := hp 13
  clear hq hp
  rcases hn with rfl|rfl <;> norm_num at hd hcharge hq1 hq3 hq4 hp5 hp9 hp13 <;>
    interval_cases a <;> norm_num at hq1 hq3 hq4 <;> interval_cases b <;>
      first | omega | (norm_num at hp5 hp9 hp13 <;> omega)

#print axioms high_73_scalar_v51
end Frankl78
