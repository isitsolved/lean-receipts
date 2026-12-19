import Frankl78.HighPolyV53
namespace Frankl78
set_option maxHeartbeats 12000000

theorem high_tail_14_0_v53 (b c E Q : ℕ) (hb : b≤16)
    (he : E+30≤c+3*0+2*b)
    (he' : (14-7)*E≤(14-8)*(2*0+b+31))
    (hq : ∀ i : ℕ, (12*14+8*(2*i+1))*b≤(156+5*0)*b+2*14*(i*(i+1))+Q)
    (hq' : (14-10)*Q≤max (if 14=16 then min 54 (10*b) else 54) (3*b+5)*E)
    (hj : 1≤0 → (14-10)*(5*14-38)≤4*E ∧
          ((3*b+5)*(14-11)≤40*(14-10) → 4*(14-11)*Q+
             (40*(14-10)-(3*b+5)*(14-11))*(5*14-38)≤160*E))
    (h16 : 14=16 → 0=0 → b=0 → 10≤E ∨ 12≤c)
    (hp : (14-11)*(16*14*14*c+50*c*c) ≤ (14-11)*((269+4*(0+b))*14*c)+14*max 81 (4*c+5)*E) : False := by
  interval_cases b
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 0 c E 30 30 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 1 c E 30 30 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 2 c E 30 29 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 3 c E 30 29 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 4 c E 30 29 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 5 c E 30 30 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 6 c E 30 30 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 7 c E 30 31 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 8 c E 30 33 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 9 c E 30 35 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 10 c E 30 37 (by omega) he (by decide) hp
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 11 c E 30 39 (by omega) he (by decide) hp
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    exact poly_both_v53 14 0 12 c E 30 42 (by omega) he (by decide) hp
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 4
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 4
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 4
    norm_num at hq0 he' hq' 
    omega
#print axioms high_tail_14_0_v53

theorem high_tail_14_1_v53 (b c E Q : ℕ) (hb : b≤16)
    (he : E+30≤c+3*1+2*b)
    (he' : (14-7)*E≤(14-8)*(2*1+b+31))
    (hq : ∀ i : ℕ, (12*14+8*(2*i+1))*b≤(156+5*1)*b+2*14*(i*(i+1))+Q)
    (hq' : (14-10)*Q≤max (if 14=16 then min 54 (10*b) else 54) (3*b+5)*E)
    (hj : 1≤1 → (14-10)*(5*14-38)≤4*E ∧
          ((3*b+5)*(14-11)≤40*(14-10) → 4*(14-11)*Q+
             (40*(14-10)-(3*b+5)*(14-11))*(5*14-38)≤160*E))
    (h16 : 14=16 → 1=0 → b=0 → 10≤E ∨ 12≤c)
    (hp : (14-11)*(16*14*14*c+50*c*c) ≤ (14-11)*((269+4*(1+b))*14*c)+14*max 81 (4*c+5)*E) : False := by
  interval_cases b
  · have hq0 := hq 0
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 0
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 0
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 0
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 1
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 1
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 5 c E 30 49 (by omega) he (by decide) hp
  · have hq0 := hq 1
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 6 c E 30 47 (by omega) he (by decide) hp
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 7 c E 30 45 (by omega) he (by decide) hp
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 8 c E 30 43 (by omega) he (by decide) hp
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 9 c E 30 41 (by omega) he (by decide) hp
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 10 c E 30 41 (by omega) he (by decide) hp
  · have hq0 := hq 3
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    exact poly_both_v53 14 1 11 c E 30 41 (by omega) he (by decide) hp
  · have hq0 := hq 3
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 3
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 4
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 4
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 4
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
#print axioms high_tail_14_1_v53
end Frankl78
