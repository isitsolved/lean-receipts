import Frankl78.HighPolyV53
namespace Frankl78
set_option maxHeartbeats 12000000

theorem high_tail_16_0_v53 (b c E Q : ℕ) (hb : b≤16)
    (he : E+2≤c+3*0+2*b)
    (he' : (16-7)*E≤(16-8)*(2*0+b+57))
    (hq : ∀ i : ℕ, (12*16+8*(2*i+1))*b≤(156+5*0)*b+2*16*(i*(i+1))+Q)
    (hq' : (16-10)*Q≤max (if 16=16 then min 54 (10*b) else 54) (3*b+5)*E)
    (hj : 1≤0 → (16-10)*(5*16-38)≤4*E ∧
          ((3*b+5)*(16-11)≤40*(16-10) → 4*(16-11)*Q+
             (40*(16-10)-(3*b+5)*(16-11))*(5*16-38)≤160*E))
    (h16 : 16=16 → 0=0 → b=0 → 10≤E ∨ 12≤c)
    (hp : (16-11)*(16*16*16*c+50*c*c) ≤ (16-11)*((269+4*(0+b))*16*c)+16*max 81 (4*c+5)*E) : False := by
  interval_cases b
  · have hq0 := hq 0
    specialize h16 rfl rfl rfl
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 0 c E 2 12 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 1 c E 2 27 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 2 c E 2 25 (by omega) he (by decide) hp
  · have hq0 := hq 0
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 3 c E 2 23 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 4 c E 2 21 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 5 c E 2 21 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 6 c E 2 23 (by omega) he (by decide) hp
  · have hq0 := hq 1
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 7 c E 2 28 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 8 c E 2 33 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    exact poly_both_v53 16 0 9 c E 2 39 (by omega) he (by decide) hp
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 2
    norm_num at hq0 he' hq' 
    omega
  · have hq0 := hq 3
    norm_num at hq0 he' hq' 
    omega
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
#print axioms high_tail_16_0_v53

theorem high_tail_16_1_v53 (b c E Q : ℕ) (hb : b≤16)
    (he : E+2≤c+3*1+2*b)
    (he' : (16-7)*E≤(16-8)*(2*1+b+57))
    (hq : ∀ i : ℕ, (12*16+8*(2*i+1))*b≤(156+5*1)*b+2*16*(i*(i+1))+Q)
    (hq' : (16-10)*Q≤max (if 16=16 then min 54 (10*b) else 54) (3*b+5)*E)
    (hj : 1≤1 → (16-10)*(5*16-38)≤4*E ∧
          ((3*b+5)*(16-11)≤40*(16-10) → 4*(16-11)*Q+
             (40*(16-10)-(3*b+5)*(16-11))*(5*16-38)≤160*E))
    (h16 : 16=16 → 1=0 → b=0 → 10≤E ∨ 12≤c)
    (hp : (16-11)*(16*16*16*c+50*c*c) ≤ (16-11)*((269+4*(1+b))*16*c)+16*max 81 (4*c+5)*E) : False := by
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
  · have hq0 := hq 3
    obtain ⟨hT,hJ⟩ := hj (by decide)
    clear hJ
    norm_num at hq0 he' hq' hT
    omega
  · have hq0 := hq 4
    obtain ⟨hT,hJ⟩ := hj (by decide)
    clear hJ
    norm_num at hq0 he' hq' hT
    omega
#print axioms high_tail_16_1_v53
end Frankl78
