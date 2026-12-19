import Frankl78.TenFinishV53

namespace Frankl78.D10V53
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000


theorem large77 (m a p l r e c : ℕ) (hm : 6≤m ∧ m≤10) (ha : 6≤a ∧ a≤15)
    (hp : 80≤p+7*m) (hq : 3*m+c≤p+27)
    (hl : 14*l+7*r≤2*c) (he : e+c≤15+p+5*l)
    (ht : m=10 → 7*p≤12*a+104) (ht' : m≤9 → 7*p+14*m≤12*a+237)
    (hc : ∀ i : ℕ,6*(41*a+5*(2*i+1)*3*a) ≤ 6*(10*l*a+5*m*(i*(i+1)))+
      min (16*a) (max (16*r) (3*(a+6)))*e)
    : False := by
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  clear hc
  obtain ⟨ha6,ha15⟩ := ha
  generalize heq : min (16*a) (max (16*r) (3*(a+6)))*e=v at h1 h2 h3 h4
  have h0 : v≤16*a*e := heq ▸ Nat.mul_le_mul_right e (min_le_left _ _)
  have h5 : r≤5 → v≤80*e := fun h => by rw [←heq];exact Nat.mul_le_mul_right _ (by omega)
  have h6 : r≤4 → v≤64*e := fun h => by rw [←heq];exact Nat.mul_le_mul_right _ (by omega)
  have h7 : r≤3 → v≤max 48 (3*(a+6))*e := fun h => by rw [←heq];exact Nat.mul_le_mul_right _ (by omega)
  have h8 : r≤2 → v≤max 32 (3*(a+6))*e := fun h => by rw [←heq];exact Nat.mul_le_mul_right _ (by omega)
  clear heq
  obtain ⟨hm6,hm10⟩ := hm
  interval_cases a <;> norm_num at h0 h1 h2 h3 h4 h7 h8 <;> first | omega | (interval_cases m <;> omega)

theorem little77 (m a p l r e c : ℕ) (hm : 6≤m ∧ m≤10) (ha : 2≤a ∧ a≤5)
    (hp : 80≤p+7*m) (hq : 3*m+c≤p+27) (_hh : 1≤l → 11≤c)
    (hlo : 7≤c) (hl : 14*l+7*r≤2*c) (he : e+c≤15+p+5*l)
    (ht : m=10 → 7*p≤12*a+104) (ht' : m≤9 → 7*p+14*m≤12*a+237)
    (ht3 : a≤3 → p≤20) (ht4 : a≤4 → 9≤m)
    (hc : ∀ i : ℕ,6*(41*a+5*(2*i+1)*3*a) ≤ 6*(10*l*a+5*m*(i*(i+1)))+
      min (16*a) (max (16*r) (3*(a+6)))*e)
    (h0 : r=0 → a≤7 → ∀ i : ℕ,41*a+5*(2*i+1)*3*a≤10*l*a+5*m*(i*(i+1))+4*e)
    (hpr : 2≤a → ∃ w u : ℕ,56≤10*l+5*w+4*u ∧ u≤2*r ∧ 8*w+3*u≤2*e ∧ (r≤1→4*w+3*u≤e))
    : False := by
  obtain ⟨ha2,ha5⟩ := ha
  obtain ⟨w,u,hw,hu,hwu,hur⟩ := hpr ha2
  have h1 := hc 1
  have h2 := hc 2
  have h3 : r=0 → 41*a+5*(2*1+1)*3*a≤10*l*a+5*m*(1*(1+1))+4*e := fun hr=>h0 hr (by omega) 1
  clear hc h0 hpr
  have hrr : r≤7 := by omega
  interval_cases r <;> interval_cases a <;> norm_num at h1 h2 h3 <;> omega

theorem scalar77 (m a b p l r e c y z : ℕ) (hm : 6≤m ∧ m≤10) (ha : a≤15)
    (hy : 35≤y ∧ y≤40 ∧ z≤y ∧ z≤39 ∧ (y≤39 → z≤38))
    (hp : 45+y≤p+7*m) (hq : 3*m+c≤p+27)
    (hlo : 7≤c) (hl : 14*l+7*r≤2*c) (he : e+c≤15+p+5*l+(36-y))
    (hh : 1≤l → 11≤c) (ht : 70*p+(if m=10 then 370 else 140*m-960)≤120*a+20*z+630)
    (hb : p+m≤2*a+b+5)
    (hc : ∀ i : ℕ,6*(41*a+5*(2*i+1)*3*a) ≤ 6*(10*l*a+5*m*(i*(i+1)))+
      min (16*a) (max (16*r) (3*(a+6)))*e)
    (h0 : r=0 → a≤7 → ∀ i : ℕ,41*a+5*(2*i+1)*3*a≤10*l*a+5*m*(i*(i+1))+4*e)
    (hpr : 2≤a → ∃ w u : ℕ,56≤10*l+5*w+4*u ∧ u≤2*r ∧ 8*w+3*u≤2*e ∧ (r≤1→4*w+3*u≤e))
    (hw : ∀ i : ℕ,3*(2*(2*i+1)*4*b) ≤ 3*((12*l+5*a)*b+2*m*(i*(i+1)))+
      max (12*r) (3*b+25)*e) : False := by

  have hlim : m=10 ∧ a≤1 ∧ l≤1 ∧ r≤3 := by
    by_cases h : a≤1
    · split_ifs at ht <;> omega
    let q := p + (36-y)
    have ht1 : m=10 → 7*q≤12*a+104 := by intro h;unfold q;split_ifs at ht; omega
    have ht2 : m≤9 → 7*q+14*m≤12*a+237 := by clear hpr;intro hm;unfold q;split_ifs at ht <;> omega
    have ht4 : a≤4 → 9≤m := by intro h;split_ifs at ht <;> omega
    have ht3 : a≤3 → q≤20 := by
      intro h
      clear hpr
      unfold q
      split_ifs at ht <;> by_cases hyy : y≤35 <;> omega
    have hp' : 80≤q+7*m := by unfold q;omega
    have hq' : 3*m+c≤q+27 := by unfold q;omega
    have he' : e+c≤15+q+5*l := by unfold q;omega
    by_cases hh' : 6≤a
    · exact (large77 m a q l r e c hm ⟨hh',ha⟩ hp' hq' hl he' ht1 ht2 hc).elim
    exact (little77 m a q l r e c hm (by omega) hp' hq' hh hlo hl he' ht1 ht2 ht3 ht4 hc h0 hpr).elim
  clear hpr hc h0
  obtain ⟨h10,ha1,hl1,hr3⟩ := hlim
  subst m
  rw [if_pos rfl] at ht
  have hb13 : 13≤b := by omega
  have hw5 := hw 5
  have hw6 := hw 6
  rw [max_eq_right (by omega)] at hw5 hw6
  have he25 : e≤25 := by omega
  by_cases hb20 : b≤20
  · interval_cases b <;> norm_num at hw5 hw6 <;> omega
  have hx := Nat.mul_le_mul_left (3*b+25) he25
  have hz := Nat.mul_le_mul_right b (show 12*l+5*a≤17 by omega)
  nlinarith only [hw6,hx,hz,hb20]

#print axioms scalar77
end Frankl78.D10V53
