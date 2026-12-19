import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-! V48. Four-coordinate trace arithmetic. Group contributions by the
source singleton or pair. For two active singletons, use the sharper
pair bound on the edge joining the two inactive singletons. -/
namespace Frankl78

private theorem singleton_charge_v48 (x p q r i j k : ℕ)
    (h : x + p + q + r + i + j + k ≤ 3) :
    x + min x p + min x q + min x r ≤ (if x=0 then 0 else 3) := by
  by_cases hx : x=0
  · simp [hx]
  · rw [if_neg hx]
    have hp := min_le_right x p
    have hq := min_le_right x q
    have hr := min_le_right x r
    omega

private theorem pair_charge_v48 (x i j : ℕ) :
    min x (1+i) + min x (1+j) ≤ 2*x ∧ min x (1+i) + min x (1+j) ≤ 2+i+j := by
  have hx := min_le_left x (1+i)
  have hx' := min_le_left x (1+j)
  have hi := min_le_right x (1+i)
  have hj := min_le_right x (1+j)
  omega

set_option maxHeartbeats 2300000 in
theorem four_trace_arithmetic_v16
    (a b c d ab ac ad bc bd cd abc abd acd bcd : ℕ)
    (hbud_a : a + ab + ac + ad + abc + abd + acd ≤ 3)
    (hbud_b : b + ab + bc + bd + abc + abd + bcd ≤ 3)
    (hbud_c : c + ac + bc + cd + abc + acd + bcd ≤ 3)
    (hbud_d : d + ad + bd + cd + abd + acd + bcd ≤ 3)
    (hedge_a : 4 ≤ a + min b ab + min c ac + min d ad + min bc (1+abc) + min bd (1+abd) + min cd (1+acd) + bcd)
    (hedge_b : 4 ≤ b + min a ab + min c bc + min d bd + min ac (1+abc) + min ad (1+abd) + min cd (1+bcd) + acd)
    (hedge_c : 4 ≤ c + min a ac + min b bc + min d cd + min ab (1+abc) + min ad (1+acd) + min bd (1+bcd) + abd)
    (hedge_d : 4 ≤ d + min a ad + min b bd + min c cd + min ab (1+abd) + min ac (1+acd) + min bc (1+bcd) + abc)
    (hcl_ab : 0<a → 0<b → 0<ab)
    (hcl_ac : 0<a → 0<c → 0<ac)
    (hcl_ad : 0<a → 0<d → 0<ad)
    (hcl_bc : 0<b → 0<c → 0<bc)
    (hcl_bd : 0<b → 0<d → 0<bd)
    (hcl_cd : 0<c → 0<d → 0<cd) : False := by
  have hs_a := singleton_charge_v48 a ab ac ad abc abd acd hbud_a
  have hs_b := singleton_charge_v48 b ab bc bd abc abd bcd hbud_b
  have hs_c := singleton_charge_v48 c ac bc cd abc acd bcd hbud_c
  have hs_d := singleton_charge_v48 d ad bd cd abd acd bcd hbud_d
  have hp_ab := pair_charge_v48 ab abc abd
  have hp_ac := pair_charge_v48 ac abc acd
  have hp_ad := pair_charge_v48 ad abd acd
  have hp_bc := pair_charge_v48 bc abc bcd
  have hp_bd := pair_charge_v48 bd abd bcd
  have hp_cd := pair_charge_v48 cd acd bcd
  have htotal : 16 ≤ (a + min a ab + min a ac + min a ad) + (b + min b ab + min b bc + min b bd) + (c + min c ac + min c bc + min c cd) + (d + min d ad + min d bd + min d cd) + (min ab (1+abc) + min ab (1+abd)) + (min ac (1+abc) + min ac (1+acd)) + (min ad (1+abd) + min ad (1+acd)) + (min bc (1+abc) + min bc (1+bcd)) + (min bd (1+abd) + min bd (1+bcd)) + (min cd (1+acd) + min cd (1+bcd)) + abc + abd + acd + bcd := by
    linarith only [hedge_a,hedge_b,hedge_c,hedge_d]
  clear hedge_a hedge_b hedge_c hedge_d
  have hbound : 16 ≤ (if a=0 then 0 else 3) + (if b=0 then 0 else 3) + (if c=0 then 0 else 3) + (if d=0 then 0 else 3) + (min ab (1+abc) + min ab (1+abd)) + (min ac (1+abc) + min ac (1+acd)) + (min ad (1+abd) + min ad (1+acd)) + (min bc (1+abc) + min bc (1+bcd)) + (min bd (1+abd) + min bd (1+bcd)) + (min cd (1+acd) + min cd (1+bcd)) + abc + abd + acd + bcd := by
    linarith only [htotal,hs_a,hs_b,hs_c,hs_d]
  clear htotal hs_a hs_b hs_c hs_d
  generalize h_ab : min ab (1+abc) + min ab (1+abd) = v_ab at hbound hp_ab
  clear h_ab
  generalize h_ac : min ac (1+abc) + min ac (1+acd) = v_ac at hbound hp_ac
  clear h_ac
  generalize h_ad : min ad (1+abd) + min ad (1+acd) = v_ad at hbound hp_ad
  clear h_ad
  generalize h_bc : min bc (1+abc) + min bc (1+bcd) = v_bc at hbound hp_bc
  clear h_bc
  generalize h_bd : min bd (1+abd) + min bd (1+bcd) = v_bd at hbound hp_bd
  clear h_bd
  generalize h_cd : min cd (1+acd) + min cd (1+bcd) = v_cd at hbound hp_cd
  clear h_cd
  have hsum : 16 ≤ (if a=0 then 0 else 3) + (if b=0 then 0 else 3) + (if c=0 then 0 else 3) + (if d=0 then 0 else 3) + 2*ab + 2*ac + 2*ad + 2*bc + 2*bd + 2*cd + abc + abd + acd + bcd := by
    linarith only [hbound,hp_ab.1,hp_ac.1,hp_ad.1,hp_bc.1,hp_bd.1,hp_cd.1]
  by_cases hz_a : a=0
  · by_cases hz_b : b=0
    · by_cases hz_c : c=0
      · by_cases hz_d : d=0
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
      · by_cases hz_d : d=0
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
        · have hother := hp_ab.2
          clear hsum
          have hac := hp_ac.1
          have had := hp_ad.1
          have hbc := hp_bc.1
          have hbd := hp_bd.1
          have hcd := hp_cd.1
          clear hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_cd := hcl_cd (Nat.pos_of_ne_zero hz_c) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hbound
          omega
    · by_cases hz_c : c=0
      · by_cases hz_d : d=0
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
        · have hother := hp_ac.2
          clear hsum
          have hab := hp_ab.1
          have had := hp_ad.1
          have hbc := hp_bc.1
          have hbd := hp_bd.1
          have hcd := hp_cd.1
          clear hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_bd := hcl_bd (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hbound
          omega
      · by_cases hz_d : d=0
        · have hother := hp_ad.2
          clear hsum
          have hab := hp_ab.1
          have hac := hp_ac.1
          have hbc := hp_bc.1
          have hbd := hp_bd.1
          have hcd := hp_cd.1
          clear hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_bc := hcl_bc (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_c)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hbound
          omega
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_bc := hcl_bc (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_c)
          have hc_bd := hcl_bd (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_d)
          have hc_cd := hcl_cd (Nat.pos_of_ne_zero hz_c) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
  · by_cases hz_b : b=0
    · by_cases hz_c : c=0
      · by_cases hz_d : d=0
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
        · have hother := hp_bc.2
          clear hsum
          have hab := hp_ab.1
          have hac := hp_ac.1
          have had := hp_ad.1
          have hbd := hp_bd.1
          have hcd := hp_cd.1
          clear hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ad := hcl_ad (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hbound
          omega
      · by_cases hz_d : d=0
        · have hother := hp_bd.2
          clear hsum
          have hab := hp_ab.1
          have hac := hp_ac.1
          have had := hp_ad.1
          have hbc := hp_bc.1
          have hcd := hp_cd.1
          clear hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ac := hcl_ac (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_c)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hbound
          omega
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ac := hcl_ac (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_c)
          have hc_ad := hcl_ad (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_d)
          have hc_cd := hcl_cd (Nat.pos_of_ne_zero hz_c) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
    · by_cases hz_c : c=0
      · by_cases hz_d : d=0
        · have hother := hp_cd.2
          clear hsum
          have hab := hp_ab.1
          have hac := hp_ac.1
          have had := hp_ad.1
          have hbc := hp_bc.1
          have hbd := hp_bd.1
          clear hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ab := hcl_ab (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_b)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hbound
          omega
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ab := hcl_ab (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_b)
          have hc_ad := hcl_ad (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_d)
          have hc_bd := hcl_bd (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
      · by_cases hz_d : d=0
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ab := hcl_ab (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_b)
          have hc_ac := hcl_ac (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_c)
          have hc_bc := hcl_bc (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_c)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega
        · clear hbound hp_ab hp_ac hp_ad hp_bc hp_bd hp_cd
          have hc_ab := hcl_ab (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_b)
          have hc_ac := hcl_ac (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_c)
          have hc_ad := hcl_ad (Nat.pos_of_ne_zero hz_a) (Nat.pos_of_ne_zero hz_d)
          have hc_bc := hcl_bc (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_c)
          have hc_bd := hcl_bd (Nat.pos_of_ne_zero hz_b) (Nat.pos_of_ne_zero hz_d)
          have hc_cd := hcl_cd (Nat.pos_of_ne_zero hz_c) (Nat.pos_of_ne_zero hz_d)
          clear hcl_ab hcl_ac hcl_ad hcl_bc hcl_bd hcl_cd
          simp only [hz_a,hz_b,hz_c,hz_d, if_false, if_true] at hsum
          omega

#print axioms four_trace_arithmetic_v16
end Frankl78
