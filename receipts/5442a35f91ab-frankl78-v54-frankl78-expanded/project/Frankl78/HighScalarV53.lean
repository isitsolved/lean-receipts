import Frankl78.HighTangentV53
namespace Frankl78
set_option maxHeartbeats 6000000

theorem high_coarse_v53 (n a b D E Q : ℕ)
    (hn : n=14 ∨ n=15 ∨ n=16)
    (hs : a+b+n≤75)
    (hd : D≤2*a+b+(if n=14 then 31 else if n=15 then 45 else 57))
    (he : (n-7)*E≤(n-8)*D)
    (ht : (n-8)*(5*n-38)*a≤max 10 (a+3)*D)
    (ht2 : 2≤a → 2*(5*n-38)≤E+4)
    (hq : ∀ i : ℕ, (12*n+8*(2*i+1))*b≤(156+5*a)*b+2*n*(i*(i+1))+Q)
    (hq' : (n-10)*Q≤max (if n=16 then min 54 (10*b) else 54) (3*b+5)*E) :
    a≤1 ∧ b≤16 := by
  have ha : a≤7 := by
    by_contra! h
    rw [max_eq_right (by omega)] at ht
    have hv := ht.trans (Nat.mul_le_mul_left _ (show D≤(if n=14 then 153 else if n=15 then 165 else 175) by
      rcases hn with rfl|rfl|rfl <;> norm_num at hd ⊢ <;> omega))
    have ha' : a≤12 := by rcases hn with rfl|rfl|rfl <;> norm_num at hv <;> omega
    have ht' := ht.trans (Nat.mul_le_mul_left _ (show D≤128 by
      rcases hn with rfl|rfl|rfl <;> norm_num at hd <;> omega))
    rcases hn with rfl|rfl|rfl <;> norm_num at ht' <;> omega
  rw [max_eq_left (by omega)] at ht
  have ha5 : a≤5 := by rcases hn with rfl|rfl|rfl <;> norm_num at ht hd <;> omega
  have hb : b≤26 := by
    by_contra! h
    rw [max_eq_right (by split <;> omega)] at hq'
    have hA := Nat.mul_le_mul_right b (show 156+5*a≤181 by omega)
    have h7 := hq 7
    have hD : (n-7)*E≤(n-8)*(b+(if n=14 then 41 else if n=15 then 55 else 67)) := by
      rcases hn with rfl|rfl|rfl <;> norm_num at he hd ⊢ <;> omega
    have hB := Nat.mul_le_mul_left (3*b+5) hD
    have hC : b*b+27*61≤88*b := by
      have lo : (27:ℤ)≤b := by omega
      have hi : (b:ℤ)≤61 := by omega
      have zz := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
      zify
      nlinarith only [zz]
    rcases hn with rfl|rfl|rfl <;> norm_num at hB h7 hq' <;> nlinarith only [h,h7,hA,hB,hC,hq']
  have ha' : a≤1 := by
    by_contra! h
    specialize ht2 h
    rcases hn with rfl|rfl|rfl <;> norm_num at he ht ht2 hd <;> omega
  refine ⟨ha',?_⟩
  by_contra! h
  rw [max_eq_right (by split <;> omega)] at hq'
  have hA := Nat.mul_le_mul_right b (show 156+5*a≤161 by omega)
  have h5 := hq 5
  have hD : (n-7)*E≤(n-8)*(b+(if n=14 then 33 else if n=15 then 47 else 59)) := by
    rcases hn with rfl|rfl|rfl <;> norm_num at he hd ⊢ <;> omega
  have hB := Nat.mul_le_mul_left (3*b+5) hD
  have hC : b*b+17*26≤43*b := by
    have lo : (17:ℤ)≤b := by omega
    have hi : (b:ℤ)≤26 := by omega
    have zz := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    zify
    nlinarith only [zz]
  rcases hn with rfl|rfl|rfl <;> norm_num at hB h5 hq' <;> nlinarith only [h,h5,hA,hB,hC,hq']
#print axioms high_coarse_v53
end Frankl78
