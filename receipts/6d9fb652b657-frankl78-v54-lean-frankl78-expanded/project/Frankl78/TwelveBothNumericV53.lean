import Frankl78.MainV50

/-! Linear certificates for the twelve-point rank budget.
The only nonlinear products use upper bounds on the numbers of triples,
four-sets, and deleted ten-sets. Each branch applies one or two integral
tangents. All inequalities and case splits are checked in Lean. -/
namespace Frankl78
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

private theorem pq12_cell_21_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 16≤a ∧ a≤24)
    (hb : 0≤b ∧ b≤72)
    (hr : 9≤r ∧ r≤12)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤18
  · by_cases h4 : b≤38
    · have c3 := hc 18 12 3 72 (by omega) (by omega) (by decide)
      omega
    · by_cases h6 : b≤48
      · by_cases h8 : r≤9
        · have c3 := hc 18 9 3 54 (by omega) (by omega) (by decide)
          omega
        · by_cases h10 : r≤10
          · have c3 := hc 18 10 3 60 (by omega) (by omega) (by decide)
            have q20 := hq 18 48 10 (r+2*t) 20 250 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have c4 := hc 18 12 4 72 (by omega) (by omega) (by decide)
            have q20 := hq 18 48 12 (r+2*t) 20 292 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
      · have q21 := hq 18 72 12 (r+2*t) 21 292 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
  · have c4 := hc 24 12 4 72 (by omega) (by omega) (by decide)
    omega

private theorem pq12_cell_20_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 16≤a ∧ a≤24)
    (hb : 0≤b ∧ b≤72)
    (hr : 7≤r ∧ r≤8)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤18
  · by_cases h4 : b≤41
    · have c3 := hc 18 8 3 48 (by omega) (by omega) (by decide)
      omega
    · by_cases h6 : b≤52
      · by_cases h8 : a≤16
        · have c3 := hc 16 8 3 48 (by omega) (by omega) (by decide)
          omega
        · have c4 := hc 18 8 4 48 (by omega) (by omega) (by decide)
          omega
      · have q21 := hq 18 72 8 (r+2*t) 21 208 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
  · have c4 := hc 24 8 4 48 (by omega) (by omega) (by decide)
    omega

private theorem pq12_cell_19_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 12≤a ∧ a≤15)
    (hb : 0≤b ∧ b≤72)
    (hr : 9≤r ∧ r≤12)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤37
  · have c2 := hc 15 12 2 72 (by omega) (by omega) (by decide)
    omega
  · by_cases h4 : b≤46
    · by_cases h6 : r≤9
      · have c3 := hc 15 9 3 54 (by omega) (by omega) (by decide)
        have q19 := hq 15 46 9 (r+2*t) 19 229 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have c3 := hc 15 12 3 72 (by omega) (by omega) (by decide)
        have q18 := hq 15 46 12 (r+2*t) 18 292 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
    · by_cases h6 : r≤9
      · have c3 := hc 15 9 3 54 (by omega) (by omega) (by decide)
        have q19 := hq 15 72 9 (r+2*t) 19 229 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have q19 := hq 15 72 12 (r+2*t) 19 292 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega

private theorem pq12_cell_18_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 13≤a ∧ a≤15)
    (hb : 38≤b ∧ b≤47)
    (hr : 7≤r ∧ r≤8)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤13
  · by_cases h4 : r≤7
    · have c3 := hc 13 7 3 42 (by omega) (by omega) (by decide)
      have q16 := hq 13 47 7 (r+2*t) 16 187 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c3 := hc 13 8 3 48 (by omega) (by omega) (by decide)
      have q16 := hq 13 47 8 (r+2*t) 16 208 (by omega) (by omega) (by omega) (by omega) (by decide)
      have q17 := hq 13 47 8 (r+2*t) 17 208 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : r≤7
    · have c3 := hc 15 7 3 42 (by omega) (by omega) (by decide)
      have q18 := hq 15 47 7 (r+2*t) 18 187 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c3 := hc 15 8 3 48 (by omega) (by omega) (by decide)
      have q18 := hq 15 47 8 (r+2*t) 18 208 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_17_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 12≤a ∧ a≤15)
    (hb : 0≤b ∧ b≤72)
    (hr : 7≤r ∧ r≤8)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤37
  · have c2 := hc 15 8 2 48 (by omega) (by omega) (by decide)
    omega
  · by_cases h4 : b≤47
    · by_cases h6 : a≤12
      · have c3 := hc 12 8 3 48 (by omega) (by omega) (by decide)
        have q16 := hq 12 47 8 (r+2*t) 16 208 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · exact pq12_cell_18_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · by_cases h6 : b≤54
      · by_cases h8 : a≤13
        · have q18 := hq 13 54 8 (r+2*t) 18 208 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · by_cases h10 : r≤7
          · have c3 := hc 15 7 3 42 (by omega) (by omega) (by decide)
            have q18 := hq 15 54 7 (r+2*t) 18 187 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have c3 := hc 15 8 3 48 (by omega) (by omega) (by decide)
            have q19 := hq 15 54 8 (r+2*t) 19 208 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
      · have q20 := hq 15 72 8 (r+2*t) 20 208 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega

private theorem pq12_cell_16_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 13≤a ∧ a≤15)
    (hb : 41≤b ∧ b≤50)
    (hr : 5≤r ∧ r≤6)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤13
  · by_cases h4 : r≤5
    · have c3 := hc 13 5 3 30 (by omega) (by omega) (by decide)
      have q17 := hq 13 50 5 (r+2*t) 17 145 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c3 := hc 13 6 3 36 (by omega) (by omega) (by decide)
      have q17 := hq 13 50 6 (r+2*t) 17 166 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : r≤5
    · have c3 := hc 15 5 3 30 (by omega) (by omega) (by decide)
      have q18 := hq 15 50 5 (r+2*t) 18 145 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c3 := hc 15 6 3 36 (by omega) (by omega) (by decide)
      have q18 := hq 15 50 6 (r+2*t) 18 166 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_15_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 12≤a ∧ a≤15)
    (hb : 41≤b ∧ b≤72)
    (hr : 4≤r ∧ r≤6)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤50
  · by_cases h4 : r≤4
    · have c2 := hc 15 4 2 24 (by omega) (by omega) (by decide)
      have q17 := hq 15 50 4 (r+2*t) 17 124 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · by_cases h6 : a≤12
      · by_cases h8 : r≤5
        · have c2 := hc 12 5 2 30 (by omega) (by omega) (by decide)
          have q16 := hq 12 50 5 (r+2*t) 16 145 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c2 := hc 12 6 2 36 (by omega) (by omega) (by decide)
          have q16 := hq 12 50 6 (r+2*t) 16 166 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
      · exact pq12_cell_16_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
  · by_cases h4 : b≤56
    · by_cases h6 : r≤4
      · have c2 := hc 15 4 2 24 (by omega) (by omega) (by decide)
        have q18 := hq 15 56 4 (r+2*t) 18 124 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have q19 := hq 15 56 6 (r+2*t) 19 166 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
    · have q20 := hq 15 72 6 (r+2*t) 20 166 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_14_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 12≤a ∧ a≤24)
    (hb : 0≤b ∧ b≤72)
    (hr : 4≤r ∧ r≤12)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : r≤6
  · by_cases h4 : a≤15
    · by_cases h6 : b≤40
      · by_cases h8 : r≤4
        · have c2 := hc 15 4 2 24 (by omega) (by omega) (by decide)
          omega
        · by_cases h10 : a≤12
          · have c2 := hc 12 6 2 36 (by omega) (by omega) (by decide)
            omega
          · have c3 := hc 15 6 3 36 (by omega) (by omega) (by decide)
            omega
      · exact pq12_cell_15_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · have c3 := hc 24 6 3 36 (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : a≤15
    · by_cases h6 : r≤8
      · exact pq12_cell_17_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_19_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · by_cases h6 : r≤8
      · exact pq12_cell_20_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_21_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)

private theorem pq12_cell_13_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 7≤a ∧ a≤11)
    (hb : 31≤b ∧ b≤41)
    (hr : 4≤r ∧ r≤6)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤8
  · by_cases h4 : r≤4
    · have c1 := hc 8 4 1 24 (by omega) (by omega) (by decide)
      have q11 := hq 8 41 4 (r+2*t) 11 124 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have q12 := hq 8 41 6 (r+2*t) 12 166 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : r≤4
    · have c2 := hc 11 4 2 24 (by omega) (by omega) (by decide)
      have q14 := hq 11 41 4 (r+2*t) 14 124 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · by_cases h6 : a≤9
      · have c2 := hc 9 6 2 36 (by omega) (by omega) (by decide)
        have q13 := hq 9 41 6 (r+2*t) 13 166 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · by_cases h8 : r≤5
        · have c2 := hc 11 5 2 30 (by omega) (by omega) (by decide)
          have q14 := hq 11 41 5 (r+2*t) 14 145 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c2 := hc 11 6 2 36 (by omega) (by omega) (by decide)
          have q14 := hq 11 41 6 (r+2*t) 14 166 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega

private theorem pq12_cell_12_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 7≤a ∧ a≤11)
    (hb : 0≤b ∧ b≤72)
    (hr : 4≤r ∧ r≤12)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : r≤6
  · by_cases h4 : b≤30
    · by_cases h6 : a≤8
      · by_cases h8 : r≤4
        · have c1 := hc 8 4 1 24 (by omega) (by omega) (by decide)
          have q11 := hq 8 30 4 (r+2*t) 11 124 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c1 := hc 8 6 1 36 (by omega) (by omega) (by decide)
          have q12 := hq 8 30 6 (r+2*t) 12 166 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
      · by_cases h8 : r≤4
        · have c2 := hc 11 4 2 24 (by omega) (by omega) (by decide)
          omega
        · have c2 := hc 11 6 2 36 (by omega) (by omega) (by decide)
          omega
    · by_cases h6 : b≤41
      · exact pq12_cell_13_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · by_cases h8 : b≤49
        · by_cases h10 : r≤4
          · have c2 := hc 11 4 2 24 (by omega) (by omega) (by decide)
            have q15 := hq 11 49 4 (r+2*t) 15 124 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have q16 := hq 11 49 6 (r+2*t) 16 166 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
        · have q18 := hq 11 72 6 (r+2*t) 18 166 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
  · by_cases h4 : r≤8
    · have c2 := hc 11 8 2 48 (by omega) (by omega) (by decide)
      have q15 := hq 11 72 8 (r+2*t) 15 208 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c2 := hc 11 12 2 72 (by omega) (by omega) (by decide)
      have q15 := hq 11 72 12 (r+2*t) 15 292 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_11_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 12≤a ∧ a≤24)
    (hb : 0≤b ∧ b≤72)
    (hr : 0≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤15
  · by_cases h4 : r≤0
    · by_cases h6 : b≤40
      · have c2 := hc 15 0 2 21 (by omega) (by omega) (by decide)
        omega
      · by_cases h8 : b≤51
        · by_cases h10 : a≤12
          · have c2 := hc 12 0 2 18 (by omega) (by omega) (by decide)
            have q15 := hq 12 51 0 (r+2*t) 15 70 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have c3 := hc 15 0 3 21 (by omega) (by omega) (by decide)
            have q17 := hq 15 51 0 (r+2*t) 17 70 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
        · have q17 := hq 15 72 0 (r+2*t) 17 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
    · by_cases h6 : b≤42
      · have c2 := hc 15 3 2 21 (by omega) (by omega) (by decide)
        omega
      · by_cases h8 : b≤53
        · by_cases h10 : r≤1
          · have c2 := hc 15 1 2 21 (by omega) (by omega) (by decide)
            have q16 := hq 15 53 1 (r+2*t) 16 70 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have c2 := hc 15 3 2 21 (by omega) (by omega) (by decide)
            have q18 := hq 15 53 3 (r+2*t) 18 103 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
        · have q19 := hq 15 72 3 (r+2*t) 19 103 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
  · by_cases h4 : a≤18
    · have c3 := hc 18 3 3 24 (by omega) (by omega) (by decide)
      have q21 := hq 18 72 3 (r+2*t) 21 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c4 := hc 24 3 4 30 (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_10_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 7≤a ∧ a≤11)
    (hb : 42≤b ∧ b≤49)
    (hr : 0≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : r≤0
  · have c2 := hc 11 0 2 17 (by omega) (by omega) (by decide)
    have q14 := hq 11 49 0 (r+2*t) 14 70 (by omega) (by omega) (by omega) (by omega) (by decide)
    omega
  · by_cases h4 : a≤8
    · have q14 := hq 8 49 3 (r+2*t) 14 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      have v14 := hq 8 49 3 1 14 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · by_cases h6 : r≤1
      · have c2 := hc 11 1 2 17 (by omega) (by omega) (by decide)
        have q14 := hq 11 49 1 (r+2*t) 14 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have c2 := hc 11 3 2 18 (by omega) (by omega) (by decide)
        have q15 := hq 11 49 3 (r+2*t) 15 103 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega

private theorem pq12_cell_9_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 7≤a ∧ a≤11)
    (hb : 31≤b ∧ b≤41)
    (hr : 1≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤8
  · by_cases h4 : r≤1
    · have c1 := hc 8 1 1 14 (by omega) (by omega) (by decide)
      have q11 := hq 8 41 1 (r+2*t) 11 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c1 := hc 8 3 1 18 (by omega) (by omega) (by decide)
      have q12 := hq 8 41 3 (r+2*t) 12 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : r≤1
    · have c2 := hc 11 1 2 17 (by omega) (by omega) (by decide)
      have q13 := hq 11 41 1 (r+2*t) 13 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c2 := hc 11 3 2 18 (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_8_v53 (a b r t d : ℕ)
    (_hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 7≤a ∧ a≤11)
    (hb : 31≤b ∧ b≤41)
    (hr : 0≤r ∧ r≤0)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤8
  · by_cases h4 : b≤35
    · by_cases h6 : a≤7
      · have c1 := hc 7 0 1 13 (by omega) (by omega) (by decide)
        have q11 := hq 7 35 0 (r+2*t) 11 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have c1 := hc 8 0 1 14 (by omega) (by omega) (by decide)
        have q12 := hq 8 35 0 (r+2*t) 12 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
    · have c1 := hc 8 0 1 14 (by omega) (by omega) (by decide)
      have q12 := hq 8 41 0 (r+2*t) 12 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : a≤9
    · have c2 := hc 9 0 2 15 (by omega) (by omega) (by decide)
      have q13 := hq 9 41 0 (r+2*t) 13 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c2 := hc 11 0 2 17 (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_7_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 7≤a ∧ a≤11)
    (hb : 0≤b ∧ b≤72)
    (hr : 0≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤30
  · by_cases h4 : r≤0
    · by_cases h6 : a≤8
      · have c1 := hc 8 0 1 14 (by omega) (by omega) (by decide)
        omega
      · have c2 := hc 11 0 2 17 (by omega) (by omega) (by decide)
        omega
    · by_cases h6 : a≤8
      · by_cases h8 : r≤1
        · have c1 := hc 8 1 1 14 (by omega) (by omega) (by decide)
          omega
        · have c1 := hc 8 3 1 18 (by omega) (by omega) (by decide)
          omega
      · have c2 := hc 11 3 2 18 (by omega) (by omega) (by decide)
        omega
  · by_cases h4 : b≤41
    · by_cases h6 : r≤0
      · exact pq12_cell_8_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_9_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · by_cases h6 : b≤49
      · exact pq12_cell_10_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · by_cases h8 : r≤0
        · have c2 := hc 11 0 2 17 (by omega) (by omega) (by decide)
          have q15 := hq 11 72 0 (r+2*t) 15 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c2 := hc 11 3 2 18 (by omega) (by omega) (by decide)
          have q17 := hq 11 72 3 (r+2*t) 17 103 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega

private theorem pq12_cell_6_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 2≤a ∧ a≤6)
    (hb : 22≤b ∧ b≤34)
    (hr : 1≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤3
  · by_cases h4 : r≤1
    · have c0 := hc 3 1 0 9 (by omega) (by omega) (by decide)
      have q7 := hq 3 34 1 (r+2*t) 7 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have q7 := hq 3 34 3 (r+2*t) 7 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      have q8 := hq 3 34 3 (r+2*t) 8 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : r≤1
    · by_cases h6 : b≤26
      · by_cases h8 : a≤4
        · have c0 := hc 4 1 0 10 (by omega) (by omega) (by decide)
          have q8 := hq 4 26 1 (r+2*t) 8 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c1 := hc 6 1 1 12 (by omega) (by omega) (by decide)
          omega
      · have c1 := hc 6 1 1 12 (by omega) (by omega) (by decide)
        have q9 := hq 6 34 1 (r+2*t) 9 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
    · by_cases h6 : b≤25
      · by_cases h8 : a≤4
        · have c0 := hc 4 3 0 18 (by omega) (by omega) (by decide)
          have c1 := hc 4 3 1 18 (by omega) (by omega) (by decide)
          have q8 := hq 4 25 3 (r+2*t) 8 103 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c1 := hc 6 3 1 18 (by omega) (by omega) (by decide)
          omega
      · by_cases h8 : a≤4
        · have q9 := hq 4 34 3 (r+2*t) 9 103 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · by_cases h10 : r≤2
          · have c1 := hc 6 2 1 12 (by omega) (by omega) (by decide)
            have q9 := hq 6 34 2 (r+2*t) 9 82 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have c1 := hc 6 3 1 18 (by omega) (by omega) (by decide)
            have q9 := hq 6 34 3 (r+2*t) 9 103 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega

private theorem pq12_cell_5_v53 (a b r t d : ℕ)
    (_hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 5≤a ∧ a≤6)
    (hb : 26≤b ∧ b≤34)
    (hr : 0≤r ∧ r≤0)
    (_ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤29
  · by_cases h4 : a≤5
    · have c1 := hc 5 0 1 11 (by omega) (by omega) (by decide)
      have q9 := hq 5 29 0 (r+2*t) 9 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c1 := hc 6 0 1 12 (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : a≤5
    · have c1 := hc 5 0 1 11 (by omega) (by omega) (by decide)
      have q9 := hq 5 34 0 (r+2*t) 9 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      have q10 := hq 5 34 0 (r+2*t) 10 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c1 := hc 6 0 1 12 (by omega) (by omega) (by decide)
      have q10 := hq 6 34 0 (r+2*t) 10 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_4_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 2≤a ∧ a≤6)
    (hb : 22≤b ∧ b≤34)
    (hr : 0≤r ∧ r≤0)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤3
  · by_cases h4 : b≤25
    · have c0 := hc 3 0 0 9 (by omega) (by omega) (by decide)
      have q7 := hq 3 25 0 (r+2*t) 7 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      have v7 := hq 3 25 0 1 7 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c0 := hc 3 0 0 9 (by omega) (by omega) (by decide)
      have q8 := hq 3 34 0 (r+2*t) 8 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : b≤25
    · by_cases h6 : a≤4
      · have c0 := hc 4 0 0 10 (by omega) (by omega) (by decide)
        have q8 := hq 4 25 0 (r+2*t) 8 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have c1 := hc 6 0 1 12 (by omega) (by omega) (by decide)
        omega
    · by_cases h6 : a≤4
      · have c1 := hc 4 0 1 10 (by omega) (by omega) (by decide)
        have q9 := hq 4 34 0 (r+2*t) 9 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · exact pq12_cell_5_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)

private theorem pq12_cell_3_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 0≤a ∧ a≤6)
    (hb : 22≤b ∧ b≤72)
    (hr : 0≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤34
  · by_cases h4 : a≤1
    · have q7 := hq 1 34 3 (r+2*t) 7 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · by_cases h6 : r≤0
      · exact pq12_cell_4_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_6_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
  · by_cases h4 : b≤44
    · by_cases h6 : r≤0
      · have c1 := hc 6 0 1 12 (by omega) (by omega) (by decide)
        have q11 := hq 6 44 0 (r+2*t) 11 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have q12 := hq 6 44 3 (r+2*t) 12 103 (by omega) (by omega) (by omega) (by omega) (by decide)
        have v12 := hq 6 44 3 1 12 103 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
    · have q14 := hq 6 72 3 (r+2*t) 14 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_2_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 0≤a ∧ a≤1)
    (hb : 9≤b ∧ b≤21)
    (hr : 0≤r ∧ r≤0)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : b≤12
  · by_cases h4 : a≤0
    · have c0 := hc 0 0 0 6 (by omega) (by omega) (by decide)
      have v3 := hq 0 12 0 1 3 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
    · have c0 := hc 1 0 0 7 (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : b≤15
    · by_cases h6 : b≤13
      · have c0 := hc 1 0 0 7 (by omega) (by omega) (by decide)
        have v4 := hq 1 13 0 1 4 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · have c0 := hc 1 0 0 7 (by omega) (by omega) (by decide)
        have q5 := hq 1 15 0 (r+2*t) 5 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        have v5 := hq 1 15 0 1 5 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
    · have c0 := hc 1 0 0 7 (by omega) (by omega) (by decide)
      have q5 := hq 1 21 0 (r+2*t) 5 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      have v5 := hq 1 21 0 1 5 70 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega

private theorem pq12_cell_1_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 0≤a ∧ a≤6)
    (hb : 0≤b ∧ b≤21)
    (hr : 0≤r ∧ r≤3)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤1
  · by_cases h4 : r≤0
    · by_cases h6 : b≤8
      · have c0 := hc 1 0 0 7 (by omega) (by omega) (by decide)
        have v3 := hq 1 8 0 1 3 70 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
      · exact pq12_cell_2_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · have c0 := hc 1 3 0 18 (by omega) (by omega) (by decide)
      have q4 := hq 1 21 3 (r+2*t) 4 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      have v4 := hq 1 21 3 1 4 103 (by omega) (by omega) (by omega) (by omega) (by decide)
      omega
  · by_cases h4 : r≤0
    · by_cases h6 : a≤3
      · by_cases h8 : a≤2
        · have c0 := hc 2 0 0 8 (by omega) (by omega) (by decide)
          have q6 := hq 2 21 0 (r+2*t) 6 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          have v6 := hq 2 21 0 1 6 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c0 := hc 3 0 0 9 (by omega) (by omega) (by decide)
          omega
      · by_cases h8 : a≤4
        · have c0 := hc 4 0 0 10 (by omega) (by omega) (by decide)
          omega
        · have c1 := hc 6 0 1 12 (by omega) (by omega) (by decide)
          omega
    · by_cases h6 : a≤3
      · by_cases h8 : r≤1
        · have c0 := hc 3 1 0 9 (by omega) (by omega) (by decide)
          have q6 := hq 3 21 1 (r+2*t) 6 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          have v6 := hq 3 21 1 1 6 70 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
        · have c0 := hc 3 3 0 18 (by omega) (by omega) (by decide)
          have q7 := hq 3 21 3 (r+2*t) 7 103 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
      · by_cases h8 : r≤1
        · have c0 := hc 6 1 0 12 (by omega) (by omega) (by decide)
          omega
        · have c0 := hc 6 3 0 18 (by omega) (by omega) (by decide)
          omega

private theorem pq12_cell_0_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d))
    (hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d)
    (ha : 0≤a ∧ a≤24)
    (hb : 0≤b ∧ b≤72)
    (hr : 0≤r ∧ r≤12)
    (ht : 0≤t ∧ t≤9) : False := by
  by_cases h2 : a≤6
  · by_cases h4 : r≤3
    · by_cases h6 : b≤21
      · exact pq12_cell_1_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_3_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · by_cases h6 : r≤6
      · by_cases h8 : b≤30
        · by_cases h10 : r≤4
          · have c1 := hc 6 4 1 24 (by omega) (by omega) (by decide)
            have q8 := hq 6 30 4 (r+2*t) 8 124 (by omega) (by omega) (by omega) (by omega) (by decide)
            have q9 := hq 6 30 4 (r+2*t) 9 124 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
          · have c1 := hc 6 6 1 36 (by omega) (by omega) (by decide)
            have q10 := hq 6 30 6 (r+2*t) 10 166 (by omega) (by omega) (by omega) (by omega) (by decide)
            omega
        · have q12 := hq 6 72 6 (r+2*t) 12 166 (by omega) (by omega) (by omega) (by omega) (by decide)
          omega
      · have q11 := hq 6 72 12 (r+2*t) 11 292 (by omega) (by omega) (by omega) (by omega) (by decide)
        have q12 := hq 6 72 12 (r+2*t) 12 292 (by omega) (by omega) (by omega) (by omega) (by decide)
        omega
  · by_cases h4 : r≤3
    · by_cases h6 : a≤11
      · exact pq12_cell_7_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_11_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
    · by_cases h6 : a≤11
      · exact pq12_cell_12_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
      · exact pq12_cell_14_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)

theorem trim12_both_numeric_v53 (a b r t d : ℕ)
    (hs : a+b≤63+t) (hd : d+3+4*r+11*t≤2*a+b) (he : d+7+4*r+4*t≤2*a+b)
    (ha : a≤24) (hb : b≤72) (hr : r≤12) (ht : t≤9)
    (hc0 : ∀ i : ℕ,3*(31*a+5*(2*i+1)*3*a) ≤
      3*(60*(i*(i+1))+10*t*a)+2*(max (6*r) (a+6)*d))
    (hq0 : ∀ i : ℕ,2*(2*(2*i+1)*4*b+(20*i-40)*max 1 (r+2*t)) ≤
      2*((12+12*t+5*a)*b+24*(i*(i+1)))+max 70 (40+21*r)*d) : False := by
  have hc : ∀ A R i K : ℕ,a≤A → r≤R → max (6*R) (A+6)≤K → 3*(31*a+5*(2*i+1)*3*a) ≤
      180*(i*(i+1))+30*A*t+2*(K*d) := by
    intro A R i K hA hR hK
    have h := hc0 i
    have h1 := Nat.mul_le_mul_right d (show max (6*r) (a+6)≤K by omega)
    have h2 := Nat.mul_le_mul_right t hA
    rw [Nat.mul_assoc 10,Nat.mul_comm t a] at h
    rw [Nat.mul_assoc 30]
    omega
  have hq : ∀ A B R s i K : ℕ,a≤A → b≤B → r≤R → s≤max 1 (r+2*t) → max 70 (40+21*R)≤K →
      2*(2*(2*i+1)*4*b+(20*i-40)*s) ≤
        24*b+24*B*t+10*A*b+48*(i*(i+1))+K*d := by
    intro A B R s i K hA hB hR hS hK
    have h := hq0 i
    have h1 := Nat.mul_le_mul_right d (show max 70 (40+21*r)≤K by omega)
    have h2 := Nat.mul_le_mul_right t hB
    have h3 := Nat.mul_le_mul_right b hA
    have h4 := Nat.mul_le_mul_left (20*i-40) hS
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 12,Nat.mul_assoc 5,Nat.mul_comm t b] at h
    rw [Nat.mul_assoc 24,Nat.mul_assoc 10]
    omega
  exact pq12_cell_0_v53 a b r t d hs hd he hc hq (by omega) (by omega) (by omega) (by omega)
#print axioms trim12_both_numeric_v53
end Frankl78
