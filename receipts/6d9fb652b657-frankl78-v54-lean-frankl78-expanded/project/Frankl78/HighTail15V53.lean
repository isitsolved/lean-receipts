import Frankl78.HighPolyV53
namespace Frankl78
set_option maxHeartbeats 12000000

theorem high_tail_15_0_v53 (b c E Q : ℕ) (hb : b≤16)
    (he : E+15≤c+3*0+2*b)
    (he' : (15-7)*E≤(15-8)*(2*0+b+45))
    (hq : ∀ i : ℕ, (12*15+8*(2*i+1))*b≤(156+5*0)*b+2*15*(i*(i+1))+Q)
    (hq' : (15-10)*Q≤max (if 15=16 then min 54 (10*b) else 54) (3*b+5)*E)
    (hj : 1≤0 → (15-10)*(5*15-38)≤4*E ∧
          ((3*b+5)*(15-11)≤40*(15-10) → 4*(15-11)*Q+
             (40*(15-10)-(3*b+5)*(15-11))*(5*15-38)≤160*E))
    (h16 : 15=16 → 0=0 → b=0 → 10≤E ∨ 12≤c)
    (hp : (15-11)*(16*15*15*c+50*c*c) ≤ (15-11)*((269+4*(0+b))*15*c)+15*max 81 (4*c+5)*E) : False := by
  interval_cases b
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 0 c E 15 15 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 1 c E 15 16 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 2 c E 15 17 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 3 c E 15 18 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 4 c E 15 20 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 5 c E 15 22 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 6 c E 15 25 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 7 c E 15 27 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 8 c E 15 30 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 9 c E 15 34 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 10 c E 15 38 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 15 0 11 c E 15 42 (by omega) he (by decide) hp
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 4
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 4
    norm_num at hq0 he' hq' 
    omega
#print axioms high_tail_15_0_v53

theorem high_tail_15_1_v53 (b c E Q : ℕ) (hb : b≤16)
    (he : E+15≤c+3*1+2*b)
    (he' : (15-7)*E≤(15-8)*(2*1+b+45))
    (hq : ∀ i : ℕ, (12*15+8*(2*i+1))*b≤(156+5*1)*b+2*15*(i*(i+1))+Q)
    (hq' : (15-10)*Q≤max (if 15=16 then min 54 (10*b) else 54) (3*b+5)*E)
    (hj : 1≤1 → (15-10)*(5*15-38)≤4*E ∧
          ((3*b+5)*(15-11)≤40*(15-10) → 4*(15-11)*Q+
             (40*(15-10)-(3*b+5)*(15-11))*(5*15-38)≤160*E))
    (h16 : 15=16 → 1=0 → b=0 → 10≤E ∨ 12≤c)
    (hp : (15-11)*(16*15*15*c+50*c*c) ≤ (15-11)*((269+4*(1+b))*15*c)+15*max 81 (4*c+5)*E) : False := by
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
    exact poly_both_v53 15 1 7 c E 15 45 (by omega) he (by decide) hp
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
  · have hq0 := hq 2
    obtain ⟨hT,hJ⟩ := hj (by decide)
    specialize hJ (by decide)
    norm_num at hq0 he' hq' hT hJ
    omega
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
    clear hJ
    norm_num at hq0 he' hq' hT
    omega
#print axioms high_tail_15_1_v53
end Frankl78
