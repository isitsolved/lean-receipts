import Frankl78.NinePay77V54
namespace Frankl78.Nine51
set_option maxHeartbeats 4000000

theorem large77 {m y z n : ℕ} (hp : Paid77 m y z n) (hz : 39≤z) (hy : 5≤y ∧ y≤7) :
    2*y+m+12≤n := by
  unfold Paid77 at hp
  omega

theorem bonus77 {m y z n : ℕ} (hp : Paid77 m y z n) (hz : 32≤z) (hy : y≤7) :
    4*y+m≤n+4 ∧ (2≤y → 4*y+m≤n+3) ∧
    (3≤y → (y≤6 ∨ 35≤z) → 4*y+m≤n+2) := by
  unfold Paid77 at hp
  omega

theorem sum_two77 {m u v z b c : ℕ} (hz : 32≤z) (hu : u≤7) (hv : v≤7) (hs : 5≤u+v)
    (hl : u+z≥39 ∧ v+z≥39) (hp : Paid77 m u z b) (hq : Paid77 m v z c) :
    4*(u+v)+2*m≤b+c+6 ∧ (2≤u → 2≤v → u≤6 → v≤6 → 4*(u+v)+2*m≤b+c+5) := by
  have hu' := bonus77 hp hz hu
  have hv' := bonus77 hq hz hv
  have := hp.1
  have := hq.1
  omega

theorem three77 {m h z t g u v a b c : ℕ}
    (hh : 26≤h ∧ h≤29) (h5 : 5≤g)
    (ht : 2≤t) (hg : g+t+h≤37) (hx : u≤t+1) (hy : v≤t+1)
    (hc : g+u+v+z+h=77) (hs : 5≤u+v)
    (ha : Paid77 m g z a) (hb : Paid77 m u z b) (hd : Paid77 m v z c) :
    4*(g+u+v)+3*m+h-36+(if 37≤z then 0 else 1)≤a+b+c := by
  have hz : 32≤z := by omega
  obtain ⟨hpair,hpair'⟩ := sum_two77 hz (by omega) (by omega) hs (by omega) hb hd
  have hx1:=hb.1
  have hy1:=hd.1
  unfold Paid77 at ha
  split <;> omega

theorem many77 {m h z g n : ℕ} (hh : 26≤h ∧ h≤29) (h5 : 5≤g)
    (hg : g+h≤35) (hz : 2*h+2*g≤z+34)
    (ha : Paid77 m g z n) :
    4*g + m + h + (h+5-z) + (if 37≤z then 0 else if 31≤z then 1 else 2) ≤ n+33 := by
  unfold Paid77 at ha
  split_ifs <;> omega

theorem capacity77 {m h z a d : ℕ} (hh : 26≤h ∧ h≤29) (hm : 6≤m ∧ m≤9)
    (hl : a+d+3*(h-10)≤m*29+(9-m)*(h-10)+7+(h+5-z))
    (hd : (m=9 → 4*z≤d+2 ∧ (31≤z → 4*z≤d+1) ∧ (37≤z → 4*z≤d)) ∧
      (m≠9 → 4*z≤d+(if m=8 then (if 38≤z then 2 else 4) else 16-m))) :
    a+4*z+4*(9-m)+10≤4*(77-h)+h+(h+5-z)+(if 37≤z then 0 else if 31≤z then 1 else 2) := by
  obtain ⟨hm1,hm2⟩:=hm
  interval_cases m <;> norm_num at hd hl ⊢ <;> split_ifs at * <;> omega
#print axioms three77
#print axioms many77
#print axioms capacity77
end Frankl78.Nine51
