import Frankl78.NineFibre75V53
namespace Frankl78.Nine51
set_option maxHeartbeats 2000000

theorem three75 {h z t g u v a b c d : ℕ}
    (hh : 26≤h ∧ h≤28) (h5 : 5≤g)
    (ht : 2≤t) (hg : g+t+h≤36) (hx : u≤t+1) (hy : v≤t+1)
    (hc : g+u+v+z+h=75)
    (hcZ : 4*z≤d+2 ∧ (31≤z → 4*z≤d+1) ∧ (37≤z → 4*z≤d))
    (hr : a+b+c+d+3*(h-10)≤259+(h+5-z))
    (ha : Paid75 g z a) (hb : Paid75 u z b) (hd : Paid75 v z c) : False := by
  have hz : 32≤z := by omega
  have hv : v=1 ∨ 4*v+6≤c := by unfold Paid75 at hd;omega
  have hu : u=1 ∨ 4*u+6≤b := by unfold Paid75 at hb;omega
  have hbu := hb.2.1
  have hcv := hd.2.1
  clear hb hd
  have ha' : z≤36 → 4*g+5+h≤a+26 := by
    intro h0
    have hga : h+g+1≤z := by omega
    have := ha.2.2
    omega
  have ha'' : 37≤z → 4*g+5+h≤a+26 := by
    intro h0
    have := ha.2.2
    omega
  have ha3 : 39≤z → 4*g+5+h≤a+25 := by
    intro h0
    have := ha.2.2
    omega
  have hv' := hcZ.2.1 (by omega)
  by_cases h39 : 39≤z
  · have := ha3 h39
    have := hcZ.2.2 (by omega)
    omega
  have h37 : 37≤z → 4*u+4*v+11≤b+c := by omega
  have h36 : z≤36 → 4*u+4*v+12≤b+c := by omega
  by_cases hz' : 37≤z
  · have := ha'' hz'
    have := hcZ.2.2 hz'
    have := h37 hz'
    omega
  have := ha' (by omega)
  have := h36 (by omega)
  omega

theorem two75 {h z g u a b d : ℕ}
    (hh : 26≤h ∧ h≤28) (h5 : 5≤g)
    (hx : 5≤u) (h11 : h+g+u≤37) (hc : g+u+z+h=75)
    (hcZ : 37≤z → 4*z≤d) (hr : a+b+d+3*(h-10)≤259+(h+5-z))
    (ha : Paid75 g z a) (hb : Paid75 u z b) : False := by
  unfold Paid75 at ha hb
  omega

#print axioms three75
#print axioms two75
end Frankl78.Nine51
