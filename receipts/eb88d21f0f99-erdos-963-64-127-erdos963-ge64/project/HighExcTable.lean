import HighPairCore
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def highBlock : ℕ → List Profile
  | 0 => block0
  | 20 => block20
  | 40 => block40
  | 60 => block60
  | 80 => block80
  | 100 => block100
  | 120 => block120
  | 140 => block140
  | 160 => block160
  | 180 => block180
  | 200 => block200
  | 220 => block220
  | 240 => block240
  | 260 => block260
  | 280 => block280
  | 300 => block300
  | 320 => block320
  | 340 => block340
  | 360 => block360
  | 380 => block380
  | 400 => block400
  | 420 => block420
  | 440 => block440
  | 460 => block460
  | 480 => block480
  | 500 => block500
  | 520 => block520
  | 540 => block540
  | 560 => block560
  | 580 => block580
  | 600 => block600
  | 620 => block620
  | _ => []

theorem highBlockOK (b : ℕ) : AllSolved (highBlock b) := by
  unfold highBlock
  split
  · exact block0OK
  · exact block20OK
  · exact block40OK
  · exact block60OK
  · exact block80OK
  · exact block100OK
  · exact block120OK
  · exact block140OK
  · exact block160OK
  · exact block180OK
  · exact block200OK
  · exact block220OK
  · exact block240OK
  · exact block260OK
  · exact block280OK
  · exact block300OK
  · exact block320OK
  · exact block340OK
  · exact block360OK
  · exact block380OK
  · exact block400OK
  · exact block420OK
  · exact block440OK
  · exact block460OK
  · exact block480OK
  · exact block500OK
  · exact block520OK
  · exact block540OK
  · exact block560OK
  · exact block580OK
  · exact block600OK
  · exact block620OK
  · exact nilSolved

lemma all_in_blocks (supp bads : List Class) (bs : List ℕ)
    (h : ((chooseK (17 - supp.length) bads).filter (fun L => L.contains 0)).all
      (fun L => bs.any (fun b => (highBlock b).contains (makePairProfile supp L))) = true) :
    ∀ L ∈ chooseK (17 - supp.length) bads, L.contains 0 = true → Solved (makePairProfile supp L) := by
  intro L hL h0
  have hmem : L ∈ (chooseK (17 - supp.length) bads).filter (fun L => L.contains 0) :=
    List.mem_filter.mpr ⟨hL, h0⟩
  have hall := List.all_eq_true.mp h L hmem
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hall
  exact highBlockOK b _ (by simpa [List.contains_eq_mem] using hb)

def excSupp0 : List Class := [0,1,2,13,14,15,16,17,18,29,30,31]
theorem excOK0 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp0.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp0 [0,1,14,15,16,17,30,31] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp0 [0,1,14,15,16,17,30,31] [520,540]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp1 : List Class := [0,1,2,13,14,15,16,17,18,29,31]
theorem excOK1 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp1.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp1 [0,1,14,15,16,17,31] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp1 [0,1,14,15,16,17,31] [320]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp2 : List Class := [0,1,2,13,14,15,16,17,18,30,31]
theorem excOK2 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp2.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp2 [0,1,14,15,16,17,30,31] [(2,0,1,13,30),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp2 [0,1,14,15,16,17,30,31] [320,340]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp3 : List Class := [0,1,2,13,14,15,16,17,18,31]
theorem excOK3 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp3.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp3 [0,1,14,15,16,17,31] [(2,0,1,13,31),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp3 [0,1,14,15,16,17,31] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp4 : List Class := [0,1,2,13,14,15,16,17,29,30,31]
theorem excOK4 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp4.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp4 [0,1,14,15,16,17,30,31] [(2,0,1,13,29),(13,0,2,14,31),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp4 [0,1,14,15,16,17,30,31] [340,360]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp5 : List Class := [0,1,2,13,14,15,16,17,29,31]
theorem excOK5 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp5.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp5 [0,1,14,15,16,17,31] [(2,0,1,13,29),(13,0,2,14,31),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp5 [0,1,14,15,16,17,31] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp6 : List Class := [0,1,2,13,14,15,16,17,30,31]
theorem excOK6 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp6.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp6 [0,1,14,15,16,17,30,31] [(2,0,1,13,30),(13,0,2,14,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp6 [0,1,14,15,16,17,30,31] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp7 : List Class := [0,1,2,13,14,15,16,18,29,30,31]
theorem excOK7 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp7.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp7 [0,1,14,15,16,30,31] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp7 [0,1,14,15,16,30,31] [360]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp8 : List Class := [0,1,2,13,14,15,16,18,30,31]
theorem excOK8 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp8.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp8 [0,1,14,15,16,30,31] [(2,0,1,13,30),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp8 [0,1,14,15,16,30,31] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp9 : List Class := [0,1,2,13,14,15,16,29,30,31]
theorem excOK9 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp9.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp9 [0,1,14,15,16,30,31] [(2,0,1,13,29),(13,0,2,14,31),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp9 [0,1,14,15,16,30,31] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp10 : List Class := [0,1,2,13,14,15,17,18,29,30,31]
theorem excOK10 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp10.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp10 [0,1,14,15,17,30,31] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp10 [0,1,14,15,17,30,31] [360]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp11 : List Class := [0,1,2,13,14,15,17,18,30,31]
theorem excOK11 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp11.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp11 [0,1,14,15,17,30,31] [(2,0,1,13,30),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp11 [0,1,14,15,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp12 : List Class := [0,1,2,13,14,15,17,29,30,31]
theorem excOK12 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp12.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp12 [0,1,14,15,17,30,31] [(2,0,1,13,29),(13,0,2,14,31),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp12 [0,1,14,15,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp13 : List Class := [0,1,2,13,15,16,17,18,29,30,31]
theorem excOK13 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp13.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp13 [0,1,15,16,17,30,31] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp13 [0,1,15,16,17,30,31] [380]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp14 : List Class := [0,1,2,13,15,16,17,18,30,31]
theorem excOK14 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp14.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp14 [0,1,15,16,17,30,31] [(2,0,1,13,30),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp14 [0,1,15,16,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp15 : List Class := [0,1,2,13,15,16,17,29,30,31]
theorem excOK15 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp15.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp15 [0,1,15,16,17,30,31] [(2,0,1,13,29),(13,0,15,16,17),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp15 [0,1,15,16,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp16 : List Class := [0,1,2,14,15,16,17,18,29,30,31]
theorem excOK16 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp16.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp16 [0,1,14,15,16,17,30,31] [(2,0,1,14,29),(18,0,2,17,31),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp16 [0,1,14,15,16,17,30,31] [380,400]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp17 : List Class := [0,1,2,14,15,16,17,18,29,31]
theorem excOK17 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp17.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp17 [0,1,14,15,16,17,31] [(2,0,1,14,29),(18,0,2,17,31),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp17 [0,1,14,15,16,17,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp18 : List Class := [0,1,2,14,15,16,17,18,30,31]
theorem excOK18 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp18.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp18 [0,1,14,15,16,17,30,31] [(2,0,1,14,30),(18,0,2,17,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp18 [0,1,14,15,16,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp19 : List Class := [0,1,2,14,15,16,17,29,30,31]
theorem excOK19 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp19.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp19 [0,1,14,15,16,17,30,31] [(2,0,1,14,29),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp19 [0,1,14,15,16,17,30,31] [160,180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp20 : List Class := [0,1,2,14,15,16,17,30,31]
theorem excOK20 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp20.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp20 [0,1,14,15,16,17,30,31] [(2,0,1,14,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp20 [0,1,14,15,16,17,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp21 : List Class := [0,1,2,14,15,16,18,29,30,31]
theorem excOK21 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp21.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp21 [0,1,14,15,16,30,31] [(2,0,1,14,29),(18,0,14,15,16),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp21 [0,1,14,15,16,30,31] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp22 : List Class := [0,1,2,14,15,17,18,29,30,31]
theorem excOK22 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp22.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp22 [0,1,14,15,17,30,31] [(2,0,1,14,29),(18,0,2,17,31),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp22 [0,1,14,15,17,30,31] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp23 : List Class := [0,1,2,15,16,17,18,29,30,31]
theorem excOK23 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp23.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp23 [0,1,15,16,17,30,31] [(2,0,1,15,29),(18,0,2,17,31),(29,0,1,2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp23 [0,1,15,16,17,30,31] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp24 : List Class := [0,1,13,14,15,16,17,18,29,30,31]
theorem excOK24 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp24.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp24 [0,1,14,15,16,17,30,31] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp24 [0,1,14,15,16,17,30,31] [280,300]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp25 : List Class := [0,1,13,14,15,16,17,18,29,31]
theorem excOK25 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp25.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp25 [0,1,14,15,16,17,31] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp25 [0,1,14,15,16,17,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp26 : List Class := [0,1,13,14,15,16,17,18,30,31]
theorem excOK26 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp26.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp26 [0,1,14,15,16,17,30,31] [(13,0,14,15,17),(18,0,13,14,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp26 [0,1,14,15,16,17,30,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp27 : List Class := [0,1,13,14,15,16,17,29,30,31]
theorem excOK27 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp27.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp27 [0,1,14,15,16,17,30,31] [(13,0,14,15,17),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp27 [0,1,14,15,16,17,30,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp28 : List Class := [0,1,13,14,15,16,17,30,31]
theorem excOK28 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp28.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp28 [0,1,14,15,16,17,30,31] [(13,0,14,15,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp28 [0,1,14,15,16,17,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp29 : List Class := [0,1,13,14,15,16,18,29,30,31]
theorem excOK29 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp29.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp29 [0,1,14,15,16,30,31] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp29 [0,1,14,15,16,30,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp30 : List Class := [0,1,13,14,15,17,18,29,30,31]
theorem excOK30 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp30.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp30 [0,1,14,15,17,30,31] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp30 [0,1,14,15,17,30,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp31 : List Class := [0,1,13,15,16,17,18,29,30,31]
theorem excOK31 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp31.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp31 [0,1,15,16,17,30,31] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp31 [0,1,15,16,17,30,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp32 : List Class := [0,1,14,15,16,17,18,29,30,31]
theorem excOK32 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp32.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp32 [0,1,14,15,16,17,30,31] [(18,0,14,15,16),(29,0,14,17,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp32 [0,1,14,15,16,17,30,31] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp33 : List Class := [0,1,14,15,16,17,18,30,31]
theorem excOK33 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp33.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp33 [0,1,14,15,16,17,30,31] [(18,0,14,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp33 [0,1,14,15,16,17,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp34 : List Class := [0,1,14,15,16,17,29,30,31]
theorem excOK34 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp34.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp34 [0,1,14,15,16,17,30,31] [(29,0,14,17,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp34 [0,1,14,15,16,17,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp35 : List Class := [0,1,2,13,14,16,17,18,29,30,31]
theorem excOK35 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp35.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp35 [0,1,14,16,17,30,31] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp35 [0,1,14,16,17,30,31] [380]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp36 : List Class := [0,1,2,13,14,16,17,18,30,31]
theorem excOK36 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp36.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp36 [0,1,14,16,17,30,31] [(2,0,1,13,30),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp36 [0,1,14,16,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp37 : List Class := [0,1,2,13,14,16,17,29,30,31]
theorem excOK37 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp37.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp37 [0,1,14,16,17,30,31] [(2,0,1,13,29),(13,0,2,14,31),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp37 [0,1,14,16,17,30,31] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp38 : List Class := [0,1,2,14,16,17,18,29,30,31]
theorem excOK38 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp38.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp38 [0,1,14,16,17,30,31] [(2,0,1,14,29),(18,0,2,17,31),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp38 [0,1,14,16,17,30,31] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp39 : List Class := [0,1,13,14,16,17,18,29,30,31]
theorem excOK39 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp39.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp39 [0,1,14,16,17,30,31] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp39 [0,1,14,16,17,30,31] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp40 : List Class := [0,1,10,11,12,20,21,22,30,31]
theorem excOK40 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp40.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp40 [0,10,11,20,21,22,31] [(1,10,11,12,30),(12,0,1,22,31),(30,0,10,11,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp40 [0,10,11,20,21,22,31] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp41 : List Class := [0,1,9,10,11,19,20,21,30,31]
theorem excOK41 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp41.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp41 [0,9,10,11,20,21,31] [(1,9,10,11,30),(19,0,9,20,21),(30,0,9,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp41 [0,9,10,11,20,21,31] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp42 : List Class := [0,1,9,10,11,20,21,22,30,31]
theorem excOK42 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp42.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp42 [0,9,10,11,20,21,22,31] [(1,9,10,11,30),(30,0,9,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp42 [0,9,10,11,20,21,22,31] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp43 : List Class := [0,1,9,10,11,20,21,22,31]
theorem excOK43 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp43.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp43 [0,9,10,11,20,21,22,31] [(1,9,20,21,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp43 [0,9,10,11,20,21,22,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp44 : List Class := [0,1,2,3,4,26,27,29,30,31]
theorem excOK44 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp44.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp44 [0,1,2,3,29,30,31] [(4,0,2,3,26),(26,0,1,2,31),(27,0,2,3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp44 [0,1,2,3,29,30,31] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp45 : List Class := [0,1,2,3,4,27,28,29,30,31]
theorem excOK45 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp45.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp45 [0,1,2,3,28,29,30,31] [(4,0,2,3,27),(27,0,2,3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp45 [0,1,2,3,28,29,30,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp46 : List Class := [0,1,2,3,4,28,29,30,31]
theorem excOK46 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp46.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp46 [0,1,2,3,28,29,30,31] [(4,0,2,3,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp46 [0,1,2,3,28,29,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp47 : List Class := [0,1,2,3,5,26,28,29,30,31]
theorem excOK47 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp47.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp47 [0,1,2,3,28,29,30,31] [(5,0,1,2,26),(26,0,1,2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp47 [0,1,2,3,28,29,30,31] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp48 : List Class := [0,1,2,3,5,28,29,30,31]
theorem excOK48 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp48.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp48 [0,1,2,3,28,29,30,31] [(5,0,1,2,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp48 [0,1,2,3,28,29,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp49 : List Class := [0,1,2,3,26,28,29,30,31]
theorem excOK49 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp49.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp49 [0,1,2,3,28,29,30,31] [(26,0,1,2,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp49 [0,1,2,3,28,29,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp50 : List Class := [0,1,2,3,27,28,29,30,31]
theorem excOK50 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp50.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp50 [0,1,2,3,28,29,30,31] [(27,0,28,29,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp50 [0,1,2,3,28,29,30,31] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp51 : List Class := [0,1,2,4,5,27,28,29,30,31]
theorem excOK51 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp51.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp51 [0,1,2,28,29,30,31] [(4,0,2,5,27),(5,0,1,2,27),(27,0,2,4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp51 [0,1,2,28,29,30,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp52 : List Class := [0,1,2,3,19,20,21,22,23,24]
theorem excOK52 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp52.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp52 [0,1,19,20,21,22,23] [(2,3,19,21,23),(3,0,19,20,21),(24,0,2,3,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp52 [0,1,19,20,21,22,23] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp53 : List Class := [0,1,2,3,4,5,6,7,8,9]
theorem excOK53 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp53.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp53 [0,1,2,3,4,5,6] [(7,0,4,8,9),(8,0,4,6,7),(9,0,2,3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp53 [0,1,2,3,4,5,6] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp54 : List Class := [0,1,2,3,4,5,6,7,9,10]
theorem excOK54 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp54.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp54 [0,1,2,3,4,5,6] [(7,0,5,6,10),(9,0,2,3,4),(10,0,1,2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp54 [0,1,2,3,4,5,6] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp55 : List Class := [0,1,2,3,4,5,6,7,9]
theorem excOK55 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp55.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp55 [0,1,2,3,4,5,6,7] [(9,0,2,3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp55 [0,1,2,3,4,5,6,7] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp56 : List Class := [0,1,2,3,4,5,6,7,8,11]
theorem excOK56 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp56.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp56 [0,1,2,3,4,6,7] [(5,1,3,8,11),(8,0,4,6,7),(11,0,1,2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp56 [0,1,2,3,4,6,7] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp57 : List Class := [0,1,2,3,4,5,6,7,8]
theorem excOK57 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp57.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp57 [0,1,2,3,4,5,6,7] [(8,0,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp57 [0,1,2,3,4,5,6,7] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp58 : List Class := [0,1,2,3,4,5,6,7,11]
theorem excOK58 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp58.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp58 [0,1,2,3,4,5,6,7] [(11,0,1,2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp58 [0,1,2,3,4,5,6,7] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp59 : List Class := [0,1,2,13,14,15,16,17,18,29,30]
theorem excOK59 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp59.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp59 [0,1,14,15,16,17,30] [(2,0,1,13,29),(13,0,1,2,18),(18,0,1,2,13),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp59 [0,1,14,15,16,17,30] [300]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp60 : List Class := [0,1,2,13,14,15,16,17,18,30]
theorem excOK60 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp60.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp60 [0,1,14,15,16,17,30] [(2,0,1,13,30),(13,0,1,2,18),(18,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp60 [0,1,14,15,16,17,30] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp61 : List Class := [0,1,2,14,15,16,17,18,29,30]
theorem excOK61 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp61.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp61 [0,1,14,15,16,17,30] [(2,0,1,14,29),(18,0,14,15,16),(29,0,1,2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp61 [0,1,14,15,16,17,30] [160]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp62 : List Class := [0,1,13,14,15,16,17,18,29,30]
theorem excOK62 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp62.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp62 [0,1,14,15,16,17,30] [(13,0,1,18,29),(18,0,1,13,29),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp62 [0,1,14,15,16,17,30] [120]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp63 : List Class := [0,1,2,13,14,15,16,17,29,30]
theorem excOK63 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp63.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp63 [0,1,14,15,16,17,30] [(2,0,1,13,29),(13,0,14,15,17),(29,0,1,2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp63 [0,1,14,15,16,17,30] [140]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp64 : List Class := [0,1,8,9,10,17,18,26,27,28]
theorem excOK64 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp64.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp64 [0,8,9,17,18,26,27] [(1,8,9,10,26),(10,0,8,9,26),(28,1,17,26,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp64 [0,8,9,17,18,26,27] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp65 : List Class := [0,1,10,11,12,13,14,24,25,26]
theorem excOK65 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp65.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp65 [0,1,11,12,13,25,26] [(10,0,1,13,26),(14,0,10,12,13),(24,10,12,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp65 [0,1,11,12,13,25,26] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp66 : List Class := [0,1,10,11,12,13,24,25,26]
theorem excOK66 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp66.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp66 [0,1,11,12,13,24,25,26] [(10,0,1,13,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp66 [0,1,11,12,13,24,25,26] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp67 : List Class := [0,1,11,12,13,23,24,25,26,27]
theorem excOK67 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp67.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp67 [0,11,12,13,24,25,26] [(1,11,23,24,25),(23,0,11,24,25),(27,0,11,12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp67 [0,11,12,13,24,25,26] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp68 : List Class := [0,1,11,12,13,14,24,25,26,27]
theorem excOK68 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp68.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp68 [0,11,12,13,24,25,26] [(1,14,25,26,27),(14,0,12,13,24),(27,0,11,12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp68 [0,11,12,13,24,25,26] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp69 : List Class := [0,1,11,12,13,14,24,25,26]
theorem excOK69 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp69.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp69 [0,1,11,12,13,24,25,26] [(14,0,12,13,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp69 [0,1,11,12,13,24,25,26] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp70 : List Class := [0,1,11,12,13,24,25,26,27]
theorem excOK70 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp70.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp70 [0,1,11,12,13,24,25,26] [(27,0,11,12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp70 [0,1,11,12,13,24,25,26] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp71 : List Class := [0,1,2,17,18,19,20,21,22,23]
theorem excOK71 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp71.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp71 [0,1,2,20,21,22,23] [(17,0,1,2,22),(18,0,2,17,23),(19,0,17,18,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp71 [0,1,2,20,21,22,23] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp72 : List Class := [0,1,2,17,19,20,21,22,23]
theorem excOK72 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp72.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp72 [0,1,2,19,20,21,22,23] [(17,0,1,2,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp72 [0,1,2,19,20,21,22,23] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp73 : List Class := [0,1,2,18,19,20,21,22,23,24]
theorem excOK73 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp73.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp73 [0,1,19,20,21,22,23] [(2,1,18,21,24),(18,0,19,20,22),(24,0,2,18,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp73 [0,1,19,20,21,22,23] [180]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp74 : List Class := [0,1,2,18,19,20,21,22,23]
theorem excOK74 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp74.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp74 [0,1,2,19,20,21,22,23] [(18,0,19,20,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp74 [0,1,2,19,20,21,22,23] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp75 : List Class := [0,1,2,19,20,21,22,23,24]
theorem excOK75 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp75.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp75 [0,1,2,19,20,21,22,23] [(24,0,2,19,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp75 [0,1,2,19,20,21,22,23] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp76 : List Class := [0,4,8,9,13,18,22,23,27,31]
theorem excOK76 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp76.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp76 [0,4,9,13,18,22,27,31] [(8,0,4,9,23),(23,0,4,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp76 [0,4,9,13,18,22,27,31] [240,260]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp77 : List Class := [0,4,8,9,13,18,22,27,31]
theorem excOK77 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp77.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp77 [0,4,9,13,18,22,27,31] [(8,0,4,9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp77 [0,4,9,13,18,22,27,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp78 : List Class := [0,4,9,13,18,22,23,27,31]
theorem excOK78 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp78.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp78 [0,4,9,13,18,22,27,31] [(23,0,4,22,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp78 [0,4,9,13,18,22,27,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp79 : List Class := [0,4,9,13,14,17,18,22,27,31]
theorem excOK79 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp79.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp79 [0,4,9,13,18,22,27,31] [(14,0,4,13,22),(17,0,4,9,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp79 [0,4,9,13,18,22,27,31] [260]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp80 : List Class := [0,4,9,13,14,18,22,27,31]
theorem excOK80 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp80.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp80 [0,4,9,13,18,22,27,31] [(14,0,4,13,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp80 [0,4,9,13,18,22,27,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp81 : List Class := [0,4,9,13,17,18,22,27,31]
theorem excOK81 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp81.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp81 [0,4,9,13,18,22,27,31] [(17,0,4,9,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp81 [0,4,9,13,18,22,27,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp82 : List Class := [0,4,5,10,11,15,16,20,21,26,27,31]
theorem excOK82 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp82.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp82 [0,5,10,15,16,21,26,31] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp82 [0,5,10,15,16,21,26,31] [580,600]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp83 : List Class := [0,4,5,10,11,15,16,20,21,26,31]
theorem excOK83 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp83.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp83 [0,5,10,15,16,21,26,31] [(4,0,5,11,31),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp83 [0,5,10,15,16,21,26,31] [420,440]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp84 : List Class := [0,4,5,10,11,15,16,20,21,27,31]
theorem excOK84 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp84.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp84 [0,5,10,15,16,21,31] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp84 [0,5,10,15,16,21,31] [440]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp85 : List Class := [0,4,5,10,11,15,16,20,21,31]
theorem excOK85 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp85.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp85 [0,5,10,15,16,21,31] [(4,0,5,11,31),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp85 [0,5,10,15,16,21,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp86 : List Class := [0,4,5,10,11,15,16,20,26,27,31]
theorem excOK86 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp86.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp86 [0,5,10,15,16,26,31] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp86 [0,5,10,15,16,26,31] [440]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp87 : List Class := [0,4,5,10,11,15,16,20,26,31]
theorem excOK87 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp87.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp87 [0,5,10,15,16,26,31] [(4,0,5,11,31),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp87 [0,5,10,15,16,26,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp88 : List Class := [0,4,5,10,11,15,16,21,26,27,31]
theorem excOK88 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp88.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp88 [0,5,10,15,16,21,26,31] [(4,0,5,11,27),(11,0,4,5,26),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp88 [0,5,10,15,16,21,26,31] [440,460]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp89 : List Class := [0,4,5,10,11,15,16,21,26,31]
theorem excOK89 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp89.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp89 [0,5,10,15,16,21,26,31] [(4,0,5,11,31),(11,0,4,5,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp89 [0,5,10,15,16,21,26,31] [200,220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp90 : List Class := [0,4,5,10,11,15,16,21,27,31]
theorem excOK90 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp90.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp90 [0,5,10,15,16,21,31] [(4,0,5,11,27),(11,0,4,10,31),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp90 [0,5,10,15,16,21,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp91 : List Class := [0,4,5,10,11,15,16,26,27,31]
theorem excOK91 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp91.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp91 [0,5,10,15,16,26,31] [(4,0,5,11,27),(11,0,4,5,26),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp91 [0,5,10,15,16,26,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp92 : List Class := [0,4,5,10,11,15,20,21,26,27,31]
theorem excOK92 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp92.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp92 [0,5,10,15,21,26,31] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp92 [0,5,10,15,21,26,31] [460,480]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp93 : List Class := [0,4,5,10,11,15,20,21,26,31]
theorem excOK93 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp93.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp93 [0,5,10,15,21,26,31] [(4,0,5,11,31),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp93 [0,5,10,15,21,26,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp94 : List Class := [0,4,5,10,11,15,21,26,27,31]
theorem excOK94 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp94.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp94 [0,5,10,15,21,26,31] [(4,0,5,11,27),(11,0,4,5,26),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp94 [0,5,10,15,21,26,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp95 : List Class := [0,4,5,10,11,16,20,21,26,27,31]
theorem excOK95 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp95.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp95 [0,5,10,16,21,26,31] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp95 [0,5,10,16,21,26,31] [480]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp96 : List Class := [0,4,5,10,11,16,20,21,26,31]
theorem excOK96 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp96.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp96 [0,5,10,16,21,26,31] [(4,0,5,11,31),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp96 [0,5,10,16,21,26,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp97 : List Class := [0,4,5,10,11,16,21,26,27,31]
theorem excOK97 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp97.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp97 [0,5,10,16,21,26,31] [(4,0,5,11,27),(11,0,4,5,26),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp97 [0,5,10,16,21,26,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp98 : List Class := [0,4,5,10,15,16,20,21,26,27,31]
theorem excOK98 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp98.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp98 [0,5,10,15,16,21,26,31] [(4,0,5,15,26),(20,0,4,10,21),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp98 [0,5,10,15,16,21,26,31] [480,500]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp99 : List Class := [0,4,5,10,15,16,20,21,26,31]
theorem excOK99 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp99.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp99 [0,5,10,15,16,21,26,31] [(4,0,5,15,26),(20,0,4,10,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp99 [0,5,10,15,16,21,26,31] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp100 : List Class := [0,4,5,10,15,16,20,21,27,31]
theorem excOK100 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp100.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp100 [0,5,10,15,16,21,31] [(4,0,5,15,27),(20,0,4,10,21),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp100 [0,5,10,15,16,21,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp101 : List Class := [0,4,5,10,15,16,20,26,27,31]
theorem excOK101 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp101.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp101 [0,5,10,15,16,26,31] [(4,0,5,15,26),(20,0,10,15,16),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp101 [0,5,10,15,16,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp102 : List Class := [0,4,5,10,15,16,21,26,27,31]
theorem excOK102 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp102.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp102 [0,5,10,15,16,21,26,31] [(4,0,5,15,26),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp102 [0,5,10,15,16,21,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp103 : List Class := [0,4,5,10,15,16,21,26,31]
theorem excOK103 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp103.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp103 [0,5,10,15,16,21,26,31] [(4,0,5,15,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp103 [0,5,10,15,16,21,26,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp104 : List Class := [0,4,5,10,15,20,21,26,27,31]
theorem excOK104 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp104.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp104 [0,5,10,15,21,26,31] [(4,0,5,15,26),(20,0,4,10,21),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp104 [0,5,10,15,21,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp105 : List Class := [0,4,5,10,16,20,21,26,27,31]
theorem excOK105 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp105.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp105 [0,5,10,16,21,26,31] [(4,0,5,16,27),(20,0,4,10,21),(27,0,4,5,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp105 [0,5,10,16,21,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp106 : List Class := [0,4,5,11,15,16,20,21,26,27,31]
theorem excOK106 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp106.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp106 [0,5,15,16,21,26,31] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp106 [0,5,15,16,21,26,31] [500]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp107 : List Class := [0,4,5,11,15,16,20,21,26,31]
theorem excOK107 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp107.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp107 [0,5,15,16,21,26,31] [(4,0,5,11,31),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp107 [0,5,15,16,21,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp108 : List Class := [0,4,5,11,15,16,21,26,27,31]
theorem excOK108 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp108.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp108 [0,5,15,16,21,26,31] [(4,0,5,11,27),(11,0,4,5,26),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp108 [0,5,15,16,21,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp109 : List Class := [0,4,5,15,16,20,21,26,27,31]
theorem excOK109 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp109.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp109 [0,5,15,16,21,26,31] [(4,0,5,15,26),(20,0,4,21,31),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp109 [0,5,15,16,21,26,31] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp110 : List Class := [0,4,10,11,15,16,20,21,26,27,31]
theorem excOK110 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp110.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp110 [0,10,15,16,21,26,31] [(4,0,10,11,27),(11,0,4,10,20),(20,0,4,10,11),(27,0,4,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp110 [0,10,15,16,21,26,31] [500,520]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp111 : List Class := [0,4,10,11,15,16,20,21,26,31]
theorem excOK111 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp111.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp111 [0,10,15,16,21,26,31] [(4,0,15,16,26),(11,0,4,10,20),(20,0,4,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp111 [0,10,15,16,21,26,31] [260]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp112 : List Class := [0,4,10,11,15,16,21,26,27,31]
theorem excOK112 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp112.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp112 [0,10,15,16,21,26,31] [(4,0,10,11,27),(11,0,4,10,31),(27,0,4,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp112 [0,10,15,16,21,26,31] [260]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp113 : List Class := [0,4,10,15,16,20,21,26,27,31]
theorem excOK113 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp113.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp113 [0,10,15,16,21,26,31] [(4,0,10,20,27),(20,0,4,10,21),(27,0,4,10,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp113 [0,10,15,16,21,26,31] [260]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp114 : List Class := [0,4,8,9,13,14,18,22,23,27]
theorem excOK114 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp114.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp114 [0,4,9,13,18,22,27] [(8,0,4,9,23),(14,0,4,13,22),(23,0,4,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp114 [0,4,9,13,18,22,27] [240]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp115 : List Class := [0,4,5,9,10,14,15,19,24,29]
theorem excOK115 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp115.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp115 [0,4,9,14,19,24,29] [(5,9,10,15,29),(10,0,5,9,29),(15,0,4,5,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp115 [0,4,9,14,19,24,29] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp116 : List Class := [0,4,5,9,10,14,19,24,25,29]
theorem excOK116 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp116.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp116 [0,5,9,14,19,24,29] [(4,10,14,24,25),(10,0,5,9,29),(25,0,4,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp116 [0,5,9,14,19,24,29] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp117 : List Class := [0,4,5,9,10,14,19,24,29]
theorem excOK117 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp117.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp117 [0,4,5,9,14,19,24,29] [(10,0,5,9,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp117 [0,4,5,9,14,19,24,29] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp118 : List Class := [0,4,5,9,14,15,19,20,24,29]
theorem excOK118 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp118.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp118 [0,4,9,14,19,24,29] [(5,0,4,20,29),(15,0,4,5,24),(20,0,4,5,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp118 [0,4,9,14,19,24,29] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp119 : List Class := [0,4,5,9,14,15,19,24,29]
theorem excOK119 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp119.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp119 [0,4,5,9,14,19,24,29] [(15,0,4,5,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp119 [0,4,5,9,14,19,24,29] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp120 : List Class := [0,4,5,9,14,19,24,25,29]
theorem excOK120 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp120.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp120 [0,4,5,9,14,19,24,29] [(25,0,4,9,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp120 [0,4,5,9,14,19,24,29] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp121 : List Class := [0,4,8,12,17,21,25,29,30]
theorem excOK121 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp121.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp121 [0,4,8,12,17,21,25,29] [(30,0,17,25,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp121 [0,4,8,12,17,21,25,29] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp122 : List Class := [0,3,4,8,12,16,17,21,25,29]
theorem excOK122 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp122.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp122 [0,4,8,12,17,21,25] [(3,0,4,12,21),(16,0,3,8,17),(29,3,4,16,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp122 [0,4,8,12,17,21,25] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp123 : List Class := [0,3,4,8,12,17,21,25,29]
theorem excOK123 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp123.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp123 [0,4,8,12,17,21,25,29] [(3,0,4,12,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp123 [0,4,8,12,17,21,25,29] [20]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp124 : List Class := [0,4,8,12,16,17,21,25,29]
theorem excOK124 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp124.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp124 [0,4,8,12,17,21,25,29] [(16,0,8,12,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp124 [0,4,8,12,17,21,25,29] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp125 : List Class := [0,4,5,10,11,15,16,20,21,26,27]
theorem excOK125 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp125.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp125 [0,5,10,15,16,21,26] [(4,0,5,11,27),(11,0,4,5,20),(20,0,4,5,11),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp125 [0,5,10,15,16,21,26] [400,420]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp126 : List Class := [0,4,5,10,11,15,16,20,21,26]
theorem excOK126 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp126.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp126 [0,5,10,15,16,21,26] [(4,0,5,15,26),(11,0,4,5,20),(20,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp126 [0,5,10,15,16,21,26] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp127 : List Class := [0,4,5,10,11,15,16,21,26,27]
theorem excOK127 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp127.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp127 [0,5,10,15,16,21,26] [(4,0,5,11,27),(11,0,4,5,26),(27,0,4,5,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp127 [0,5,10,15,16,21,26] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp128 : List Class := [0,4,5,10,15,16,20,21,26,27]
theorem excOK128 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp128.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp128 [0,5,10,15,16,21,26] [(4,0,5,15,26),(20,0,4,10,21),(27,0,4,5,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp128 [0,5,10,15,16,21,26] [220]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp129 : List Class := [0,2,13,14,15,16,17,18,29,30,31]
theorem excOK129 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp129.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp129 [0,14,15,16,17,30,31] [(2,0,13,14,29),(13,0,2,14,18),(18,0,2,13,14),(29,0,2,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp129 [0,14,15,16,17,30,31] [400]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp130 : List Class := [0,2,13,14,15,16,17,18,30,31]
theorem excOK130 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp130.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp130 [0,14,15,16,17,30,31] [(2,0,15,16,30),(13,0,2,14,18),(18,0,2,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp130 [0,14,15,16,17,30,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp131 : List Class := [0,2,14,15,16,17,18,29,30,31]
theorem excOK131 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp131.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp131 [0,14,15,16,17,30,31] [(2,0,14,18,29),(18,0,2,17,31),(29,0,2,14,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp131 [0,14,15,16,17,30,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp132 : List Class := [0,13,14,15,16,17,18,29,30,31]
theorem excOK132 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp132.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp132 [0,14,15,16,17,30,31] [(13,0,14,15,17),(18,0,13,14,15),(29,0,13,14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp132 [0,14,15,16,17,30,31] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp133 : List Class := [0,2,13,14,15,16,17,29,30,31]
theorem excOK133 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp133.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp133 [0,14,15,16,17,30,31] [(2,0,13,14,29),(13,0,2,14,31),(29,0,2,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp133 [0,14,15,16,17,30,31] [200]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp134 : List Class := [0,5,10,11,15,16,20,21,26,27,31]
theorem excOK134 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp134.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp134 [0,5,10,15,16,21,26,31] [(11,0,5,10,20),(20,0,5,10,11),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp134 [0,5,10,15,16,21,26,31] [260,280]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp135 : List Class := [0,5,10,11,15,16,20,21,26,31]
theorem excOK135 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp135.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp135 [0,5,10,15,16,21,26,31] [(11,0,5,10,20),(20,0,5,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp135 [0,5,10,15,16,21,26,31] [60]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp136 : List Class := [0,5,10,11,15,16,20,21,27,31]
theorem excOK136 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp136.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp136 [0,5,10,15,16,21,31] [(11,0,5,10,20),(20,0,5,10,11),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp136 [0,5,10,15,16,21,31] [60]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp137 : List Class := [0,5,10,11,15,16,20,26,27,31]
theorem excOK137 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp137.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp137 [0,5,10,15,16,26,31] [(11,0,5,10,20),(20,0,5,10,11),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp137 [0,5,10,15,16,26,31] [60]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp138 : List Class := [0,5,10,11,15,16,21,26,27,31]
theorem excOK138 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp138.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp138 [0,5,10,15,16,21,26,31] [(11,0,5,10,26),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp138 [0,5,10,15,16,21,26,31] [60]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp139 : List Class := [0,5,10,11,15,16,21,26,31]
theorem excOK139 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp139.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp139 [0,5,10,15,16,21,26,31] [(11,0,5,10,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp139 [0,5,10,15,16,21,26,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp140 : List Class := [0,5,10,11,16,20,21,26,27,31]
theorem excOK140 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp140.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp140 [0,5,10,16,21,26,31] [(11,0,5,10,20),(20,0,5,10,11),(27,0,5,16,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp140 [0,5,10,16,21,26,31] [60]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp141 : List Class := [0,5,11,15,16,20,21,26,27,31]
theorem excOK141 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp141.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp141 [0,5,15,16,21,26,31] [(11,0,5,20,21),(20,0,5,11,21),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp141 [0,5,15,16,21,26,31] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp142 : List Class := [0,10,11,15,16,20,21,26,27,31]
theorem excOK142 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp142.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp142 [0,10,15,16,21,26,31] [(11,0,10,15,20),(20,0,10,11,15),(27,0,11,26,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp142 [0,10,15,16,21,26,31] [100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp143 : List Class := [0,5,10,15,16,20,21,26,27,31]
theorem excOK143 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp143.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp143 [0,5,10,15,16,21,26,31] [(20,0,5,10,21),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp143 [0,5,10,15,16,21,26,31] [60,80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp144 : List Class := [0,5,10,15,16,20,21,26,31]
theorem excOK144 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp144.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp144 [0,5,10,15,16,21,26,31] [(20,0,5,10,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp144 [0,5,10,15,16,21,26,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp145 : List Class := [0,5,10,15,16,21,26,27,31]
theorem excOK145 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp145.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp145 [0,5,10,15,16,21,26,31] [(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp145 [0,5,10,15,16,21,26,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp146 : List Class := [0,5,10,11,15,20,21,26,27,31]
theorem excOK146 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp146.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp146 [0,5,10,15,21,26,31] [(11,0,5,10,20),(20,0,5,10,11),(27,0,11,26,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp146 [0,5,10,15,21,26,31] [60]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp147 : List Class := [0,5,6,7,12,13,19,25,26,31]
theorem excOK147 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp147.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp147 [0,6,12,13,19,25,31] [(5,0,6,7,26),(7,0,5,6,25),(26,0,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp147 [0,6,12,13,19,25,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp148 : List Class := [0,5,6,12,13,18,19,25,26,31]
theorem excOK148 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp148.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp148 [0,6,12,13,18,19,25,31] [(5,0,6,13,26),(26,0,5,6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp148 [0,6,12,13,18,19,25,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp149 : List Class := [0,5,6,12,13,18,19,25,31]
theorem excOK149 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp149.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp149 [0,6,12,13,18,19,25,31] [(5,0,6,18,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp149 [0,6,12,13,18,19,25,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp150 : List Class := [0,5,6,12,18,19,24,25,26,31]
theorem excOK150 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp150.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp150 [0,6,12,18,19,25,31] [(5,0,6,18,26),(24,0,5,12,25),(26,0,5,6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp150 [0,6,12,18,19,25,31] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp151 : List Class := [0,6,12,13,18,19,25,26,31]
theorem excOK151 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp151.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp151 [0,6,12,13,18,19,25,31] [(26,0,6,13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp151 [0,6,12,13,18,19,25,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp152 : List Class := [0,6,7,12,13,18,19,24,25,31]
theorem excOK152 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp152.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp152 [0,6,12,13,18,19,25,31] [(7,0,6,12,24),(24,0,6,7,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp152 [0,6,12,13,18,19,25,31] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp153 : List Class := [0,6,7,12,13,18,19,25,31]
theorem excOK153 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp153.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp153 [0,6,12,13,18,19,25,31] [(7,0,6,12,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp153 [0,6,12,13,18,19,25,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp154 : List Class := [0,6,12,13,18,19,24,25,31]
theorem excOK154 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp154.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp154 [0,6,12,13,18,19,25,31] [(24,0,6,12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp154 [0,6,12,13,18,19,25,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp155 : List Class := [0,9,10,11,12,19,20,21,22,31]
theorem excOK155 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp155.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp155 [0,9,10,11,20,21,22,31] [(12,0,9,11,19),(19,0,9,11,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp155 [0,9,10,11,20,21,22,31] [80,100]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp156 : List Class := [0,9,10,11,12,20,21,22,31]
theorem excOK156 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp156.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp156 [0,9,10,11,20,21,22,31] [(12,0,9,11,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp156 [0,9,10,11,20,21,22,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp157 : List Class := [0,9,10,11,19,20,21,22,31]
theorem excOK157 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp157.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp157 [0,9,10,11,20,21,22,31] [(19,0,9,20,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp157 [0,9,10,11,20,21,22,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp158 : List Class := [0,9,10,11,20,21,22,30,31]
theorem excOK158 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp158.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp158 [0,9,10,11,20,21,22,31] [(30,0,9,10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp158 [0,9,10,11,20,21,22,31] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp159 : List Class := [0,5,10,11,15,16,20,21,26,27]
theorem excOK159 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp159.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp159 [0,5,10,15,16,21,26] [(11,0,5,10,20),(20,0,5,10,11),(27,0,5,15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp159 [0,5,10,15,16,21,26] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp160 : List Class := [0,8,9,10,17,18,19,26,27,28]
theorem excOK160 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp160.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp160 [0,8,9,17,18,26,27] [(10,0,8,9,26),(19,0,9,17,18),(28,8,10,19,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp160 [0,8,9,17,18,26,27] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp161 : List Class := [0,8,9,10,17,18,26,27,28]
theorem excOK161 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp161.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp161 [0,8,9,17,18,26,27,28] [(10,0,8,9,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp161 [0,8,9,17,18,26,27,28] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp162 : List Class := [0,6,7,13,14,15,20,21,27,28]
theorem excOK162 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp162.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp162 [0,7,13,14,20,21,28] [(6,7,15,21,27),(15,0,6,7,20),(27,0,13,20,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp162 [0,7,13,14,20,21,28] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp163 : List Class := [0,6,7,13,14,20,21,27,28,29]
theorem excOK163 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp163.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp163 [0,6,7,13,14,21,28] [(20,0,27,28,29),(27,0,13,20,28),(29,0,7,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp163 [0,6,7,13,14,21,28] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp164 : List Class := [0,6,7,13,14,20,21,27,28]
theorem excOK164 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp164.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp164 [0,6,7,13,14,20,21,28] [(27,0,13,20,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp164 [0,6,7,13,14,20,21,28] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp165 : List Class := [0,6,7,13,14,15,20,21,28]
theorem excOK165 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp165.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp165 [0,6,7,13,14,20,21,28] [(15,0,6,7,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp165 [0,6,7,13,14,20,21,28] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp166 : List Class := [0,6,7,13,14,20,21,22,28,29]
theorem excOK166 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp166.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp166 [0,6,7,13,14,21,28] [(20,6,13,22,28),(22,0,6,13,14),(29,0,7,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp166 [0,6,7,13,14,21,28] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp167 : List Class := [0,6,7,13,14,20,21,28,29]
theorem excOK167 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp167.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp167 [0,6,7,13,14,20,21,28] [(29,0,7,13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp167 [0,6,7,13,14,20,21,28] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp168 : List Class := [0,5,6,11,17,18,23,28,29]
theorem excOK168 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp168.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp168 [0,5,6,11,17,23,28,29] [(18,0,5,6,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp168 [0,5,6,11,17,23,28,29] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp169 : List Class := [0,5,6,11,12,16,17,23,28,29]
theorem excOK169 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp169.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp169 [0,5,11,17,23,28,29] [(6,0,16,17,28),(12,0,5,11,28),(16,0,6,12,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp169 [0,5,11,17,23,28,29] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp170 : List Class := [0,5,6,11,12,17,22,23,28,29]
theorem excOK170 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp170.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp170 [0,5,11,17,23,28,29] [(6,12,17,22,29),(12,0,5,11,28),(22,0,5,11,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp170 [0,5,11,17,23,28,29] [40]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp171 : List Class := [0,5,6,11,12,17,23,28,29]
theorem excOK171 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp171.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp171 [0,5,6,11,17,23,28,29] [(12,0,5,11,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp171 [0,5,6,11,17,23,28,29] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp172 : List Class := [0,5,6,11,17,22,23,28,29]
theorem excOK172 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp172.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp172 [0,5,6,11,17,23,28,29] [(22,0,5,11,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp172 [0,5,6,11,17,23,28,29] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp173 : List Class := [0,7,8,9,17,18,19,26,27,28]
theorem excOK173 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp173.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp173 [0,8,9,18,26,27,28] [(7,0,8,9,19),(17,0,7,18,19),(19,0,7,9,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp173 [0,8,9,18,26,27,28] [80]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp174 : List Class := [0,7,8,9,17,18,26,27,28]
theorem excOK174 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp174.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp174 [0,8,9,17,18,26,27,28] [(7,0,8,9,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp174 [0,8,9,17,18,26,27,28] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def excSupp175 : List Class := [0,8,9,17,18,19,26,27,28]
theorem excOK175 (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = excSupp175.toFinset) :
    Goal A := by
  apply excSupport_sound excSupp175 [0,8,9,17,18,26,27,28] [(19,0,9,17,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply all_in_blocks excSupp175 [0,8,9,17,18,26,27,28] [0]
    decide +kernel
  · exact htot
  · exact h0
  · exact hle2
  · exact hocc

def highExcArray : Array (List Class) := #[excSupp0,excSupp1,excSupp2,excSupp3,excSupp4,excSupp5,excSupp6,excSupp7,excSupp8,excSupp9,excSupp10,excSupp11,excSupp12,excSupp13,excSupp14,excSupp15,excSupp16,excSupp17,excSupp18,excSupp19,excSupp20,excSupp21,excSupp22,excSupp23,excSupp24,excSupp25,excSupp26,excSupp27,excSupp28,excSupp29,excSupp30,excSupp31,excSupp32,excSupp33,excSupp34,excSupp35,excSupp36,excSupp37,excSupp38,excSupp39,excSupp40,excSupp41,excSupp42,excSupp43,excSupp44,excSupp45,excSupp46,excSupp47,excSupp48,excSupp49,excSupp50,excSupp51,excSupp52,excSupp53,excSupp54,excSupp55,excSupp56,excSupp57,excSupp58,excSupp59,excSupp60,excSupp61,excSupp62,excSupp63,excSupp64,excSupp65,excSupp66,excSupp67,excSupp68,excSupp69,excSupp70,excSupp71,excSupp72,excSupp73,excSupp74,excSupp75,excSupp76,excSupp77,excSupp78,excSupp79,excSupp80,excSupp81,excSupp82,excSupp83,excSupp84,excSupp85,excSupp86,excSupp87,excSupp88,excSupp89,excSupp90,excSupp91,excSupp92,excSupp93,excSupp94,excSupp95,excSupp96,excSupp97,excSupp98,excSupp99,excSupp100,excSupp101,excSupp102,excSupp103,excSupp104,excSupp105,excSupp106,excSupp107,excSupp108,excSupp109,excSupp110,excSupp111,excSupp112,excSupp113,excSupp114,excSupp115,excSupp116,excSupp117,excSupp118,excSupp119,excSupp120,excSupp121,excSupp122,excSupp123,excSupp124,excSupp125,excSupp126,excSupp127,excSupp128,excSupp129,excSupp130,excSupp131,excSupp132,excSupp133,excSupp134,excSupp135,excSupp136,excSupp137,excSupp138,excSupp139,excSupp140,excSupp141,excSupp142,excSupp143,excSupp144,excSupp145,excSupp146,excSupp147,excSupp148,excSupp149,excSupp150,excSupp151,excSupp152,excSupp153,excSupp154,excSupp155,excSupp156,excSupp157,excSupp158,excSupp159,excSupp160,excSupp161,excSupp162,excSupp163,excSupp164,excSupp165,excSupp166,excSupp167,excSupp168,excSupp169,excSupp170,excSupp171,excSupp172,excSupp173,excSupp174,excSupp175]

theorem highExcArray_sound (idx : ℕ) (s : List Class) (hs : highExcArray[idx]? = some s)
    (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17) (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2) (hocc : occupied (multiplicity A u) = s.toFinset) : Goal A := by
  have hlt : idx < 176 := by
    by_contra hge
    have : highExcArray[idx]? = none := Array.getElem?_eq_none (by simp [highExcArray]; omega)
    rw [this] at hs; contradiction
  by_cases h_0_176 : idx < 88
  ·
    by_cases h_0_88 : idx < 44
    ·
      by_cases h_0_44 : idx < 22
      ·
        by_cases h_0_22 : idx < 11
        ·
          by_cases h_0_11 : idx < 5
          ·
            by_cases h_0_5 : idx < 2
            ·
              by_cases h_0_2 : idx < 1
              ·
                have hidx : idx = 0 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK0 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 1 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK1 A u htot h0 hle2 hocc
            ·
              by_cases h_2_5 : idx < 3
              ·
                have hidx : idx = 2 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK2 A u htot h0 hle2 hocc
              ·
                by_cases h_3_5 : idx < 4
                ·
                  have hidx : idx = 3 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK3 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 4 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK4 A u htot h0 hle2 hocc
          ·
            by_cases h_5_11 : idx < 8
            ·
              by_cases h_5_8 : idx < 6
              ·
                have hidx : idx = 5 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK5 A u htot h0 hle2 hocc
              ·
                by_cases h_6_8 : idx < 7
                ·
                  have hidx : idx = 6 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK6 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 7 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK7 A u htot h0 hle2 hocc
            ·
              by_cases h_8_11 : idx < 9
              ·
                have hidx : idx = 8 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK8 A u htot h0 hle2 hocc
              ·
                by_cases h_9_11 : idx < 10
                ·
                  have hidx : idx = 9 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK9 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 10 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK10 A u htot h0 hle2 hocc
        ·
          by_cases h_11_22 : idx < 16
          ·
            by_cases h_11_16 : idx < 13
            ·
              by_cases h_11_13 : idx < 12
              ·
                have hidx : idx = 11 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK11 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 12 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK12 A u htot h0 hle2 hocc
            ·
              by_cases h_13_16 : idx < 14
              ·
                have hidx : idx = 13 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK13 A u htot h0 hle2 hocc
              ·
                by_cases h_14_16 : idx < 15
                ·
                  have hidx : idx = 14 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK14 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 15 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK15 A u htot h0 hle2 hocc
          ·
            by_cases h_16_22 : idx < 19
            ·
              by_cases h_16_19 : idx < 17
              ·
                have hidx : idx = 16 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK16 A u htot h0 hle2 hocc
              ·
                by_cases h_17_19 : idx < 18
                ·
                  have hidx : idx = 17 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK17 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 18 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK18 A u htot h0 hle2 hocc
            ·
              by_cases h_19_22 : idx < 20
              ·
                have hidx : idx = 19 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK19 A u htot h0 hle2 hocc
              ·
                by_cases h_20_22 : idx < 21
                ·
                  have hidx : idx = 20 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK20 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 21 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK21 A u htot h0 hle2 hocc
      ·
        by_cases h_22_44 : idx < 33
        ·
          by_cases h_22_33 : idx < 27
          ·
            by_cases h_22_27 : idx < 24
            ·
              by_cases h_22_24 : idx < 23
              ·
                have hidx : idx = 22 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK22 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 23 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK23 A u htot h0 hle2 hocc
            ·
              by_cases h_24_27 : idx < 25
              ·
                have hidx : idx = 24 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK24 A u htot h0 hle2 hocc
              ·
                by_cases h_25_27 : idx < 26
                ·
                  have hidx : idx = 25 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK25 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 26 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK26 A u htot h0 hle2 hocc
          ·
            by_cases h_27_33 : idx < 30
            ·
              by_cases h_27_30 : idx < 28
              ·
                have hidx : idx = 27 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK27 A u htot h0 hle2 hocc
              ·
                by_cases h_28_30 : idx < 29
                ·
                  have hidx : idx = 28 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK28 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 29 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK29 A u htot h0 hle2 hocc
            ·
              by_cases h_30_33 : idx < 31
              ·
                have hidx : idx = 30 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK30 A u htot h0 hle2 hocc
              ·
                by_cases h_31_33 : idx < 32
                ·
                  have hidx : idx = 31 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK31 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 32 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK32 A u htot h0 hle2 hocc
        ·
          by_cases h_33_44 : idx < 38
          ·
            by_cases h_33_38 : idx < 35
            ·
              by_cases h_33_35 : idx < 34
              ·
                have hidx : idx = 33 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK33 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 34 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK34 A u htot h0 hle2 hocc
            ·
              by_cases h_35_38 : idx < 36
              ·
                have hidx : idx = 35 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK35 A u htot h0 hle2 hocc
              ·
                by_cases h_36_38 : idx < 37
                ·
                  have hidx : idx = 36 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK36 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 37 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK37 A u htot h0 hle2 hocc
          ·
            by_cases h_38_44 : idx < 41
            ·
              by_cases h_38_41 : idx < 39
              ·
                have hidx : idx = 38 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK38 A u htot h0 hle2 hocc
              ·
                by_cases h_39_41 : idx < 40
                ·
                  have hidx : idx = 39 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK39 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 40 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK40 A u htot h0 hle2 hocc
            ·
              by_cases h_41_44 : idx < 42
              ·
                have hidx : idx = 41 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK41 A u htot h0 hle2 hocc
              ·
                by_cases h_42_44 : idx < 43
                ·
                  have hidx : idx = 42 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK42 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 43 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK43 A u htot h0 hle2 hocc
    ·
      by_cases h_44_88 : idx < 66
      ·
        by_cases h_44_66 : idx < 55
        ·
          by_cases h_44_55 : idx < 49
          ·
            by_cases h_44_49 : idx < 46
            ·
              by_cases h_44_46 : idx < 45
              ·
                have hidx : idx = 44 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK44 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 45 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK45 A u htot h0 hle2 hocc
            ·
              by_cases h_46_49 : idx < 47
              ·
                have hidx : idx = 46 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK46 A u htot h0 hle2 hocc
              ·
                by_cases h_47_49 : idx < 48
                ·
                  have hidx : idx = 47 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK47 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 48 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK48 A u htot h0 hle2 hocc
          ·
            by_cases h_49_55 : idx < 52
            ·
              by_cases h_49_52 : idx < 50
              ·
                have hidx : idx = 49 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK49 A u htot h0 hle2 hocc
              ·
                by_cases h_50_52 : idx < 51
                ·
                  have hidx : idx = 50 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK50 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 51 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK51 A u htot h0 hle2 hocc
            ·
              by_cases h_52_55 : idx < 53
              ·
                have hidx : idx = 52 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK52 A u htot h0 hle2 hocc
              ·
                by_cases h_53_55 : idx < 54
                ·
                  have hidx : idx = 53 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK53 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 54 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK54 A u htot h0 hle2 hocc
        ·
          by_cases h_55_66 : idx < 60
          ·
            by_cases h_55_60 : idx < 57
            ·
              by_cases h_55_57 : idx < 56
              ·
                have hidx : idx = 55 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK55 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 56 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK56 A u htot h0 hle2 hocc
            ·
              by_cases h_57_60 : idx < 58
              ·
                have hidx : idx = 57 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK57 A u htot h0 hle2 hocc
              ·
                by_cases h_58_60 : idx < 59
                ·
                  have hidx : idx = 58 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK58 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 59 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK59 A u htot h0 hle2 hocc
          ·
            by_cases h_60_66 : idx < 63
            ·
              by_cases h_60_63 : idx < 61
              ·
                have hidx : idx = 60 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK60 A u htot h0 hle2 hocc
              ·
                by_cases h_61_63 : idx < 62
                ·
                  have hidx : idx = 61 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK61 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 62 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK62 A u htot h0 hle2 hocc
            ·
              by_cases h_63_66 : idx < 64
              ·
                have hidx : idx = 63 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK63 A u htot h0 hle2 hocc
              ·
                by_cases h_64_66 : idx < 65
                ·
                  have hidx : idx = 64 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK64 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 65 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK65 A u htot h0 hle2 hocc
      ·
        by_cases h_66_88 : idx < 77
        ·
          by_cases h_66_77 : idx < 71
          ·
            by_cases h_66_71 : idx < 68
            ·
              by_cases h_66_68 : idx < 67
              ·
                have hidx : idx = 66 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK66 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 67 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK67 A u htot h0 hle2 hocc
            ·
              by_cases h_68_71 : idx < 69
              ·
                have hidx : idx = 68 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK68 A u htot h0 hle2 hocc
              ·
                by_cases h_69_71 : idx < 70
                ·
                  have hidx : idx = 69 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK69 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 70 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK70 A u htot h0 hle2 hocc
          ·
            by_cases h_71_77 : idx < 74
            ·
              by_cases h_71_74 : idx < 72
              ·
                have hidx : idx = 71 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK71 A u htot h0 hle2 hocc
              ·
                by_cases h_72_74 : idx < 73
                ·
                  have hidx : idx = 72 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK72 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 73 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK73 A u htot h0 hle2 hocc
            ·
              by_cases h_74_77 : idx < 75
              ·
                have hidx : idx = 74 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK74 A u htot h0 hle2 hocc
              ·
                by_cases h_75_77 : idx < 76
                ·
                  have hidx : idx = 75 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK75 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 76 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK76 A u htot h0 hle2 hocc
        ·
          by_cases h_77_88 : idx < 82
          ·
            by_cases h_77_82 : idx < 79
            ·
              by_cases h_77_79 : idx < 78
              ·
                have hidx : idx = 77 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK77 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 78 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK78 A u htot h0 hle2 hocc
            ·
              by_cases h_79_82 : idx < 80
              ·
                have hidx : idx = 79 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK79 A u htot h0 hle2 hocc
              ·
                by_cases h_80_82 : idx < 81
                ·
                  have hidx : idx = 80 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK80 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 81 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK81 A u htot h0 hle2 hocc
          ·
            by_cases h_82_88 : idx < 85
            ·
              by_cases h_82_85 : idx < 83
              ·
                have hidx : idx = 82 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK82 A u htot h0 hle2 hocc
              ·
                by_cases h_83_85 : idx < 84
                ·
                  have hidx : idx = 83 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK83 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 84 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK84 A u htot h0 hle2 hocc
            ·
              by_cases h_85_88 : idx < 86
              ·
                have hidx : idx = 85 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK85 A u htot h0 hle2 hocc
              ·
                by_cases h_86_88 : idx < 87
                ·
                  have hidx : idx = 86 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK86 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 87 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK87 A u htot h0 hle2 hocc
  ·
    by_cases h_88_176 : idx < 132
    ·
      by_cases h_88_132 : idx < 110
      ·
        by_cases h_88_110 : idx < 99
        ·
          by_cases h_88_99 : idx < 93
          ·
            by_cases h_88_93 : idx < 90
            ·
              by_cases h_88_90 : idx < 89
              ·
                have hidx : idx = 88 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK88 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 89 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK89 A u htot h0 hle2 hocc
            ·
              by_cases h_90_93 : idx < 91
              ·
                have hidx : idx = 90 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK90 A u htot h0 hle2 hocc
              ·
                by_cases h_91_93 : idx < 92
                ·
                  have hidx : idx = 91 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK91 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 92 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK92 A u htot h0 hle2 hocc
          ·
            by_cases h_93_99 : idx < 96
            ·
              by_cases h_93_96 : idx < 94
              ·
                have hidx : idx = 93 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK93 A u htot h0 hle2 hocc
              ·
                by_cases h_94_96 : idx < 95
                ·
                  have hidx : idx = 94 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK94 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 95 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK95 A u htot h0 hle2 hocc
            ·
              by_cases h_96_99 : idx < 97
              ·
                have hidx : idx = 96 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK96 A u htot h0 hle2 hocc
              ·
                by_cases h_97_99 : idx < 98
                ·
                  have hidx : idx = 97 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK97 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 98 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK98 A u htot h0 hle2 hocc
        ·
          by_cases h_99_110 : idx < 104
          ·
            by_cases h_99_104 : idx < 101
            ·
              by_cases h_99_101 : idx < 100
              ·
                have hidx : idx = 99 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK99 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 100 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK100 A u htot h0 hle2 hocc
            ·
              by_cases h_101_104 : idx < 102
              ·
                have hidx : idx = 101 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK101 A u htot h0 hle2 hocc
              ·
                by_cases h_102_104 : idx < 103
                ·
                  have hidx : idx = 102 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK102 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 103 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK103 A u htot h0 hle2 hocc
          ·
            by_cases h_104_110 : idx < 107
            ·
              by_cases h_104_107 : idx < 105
              ·
                have hidx : idx = 104 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK104 A u htot h0 hle2 hocc
              ·
                by_cases h_105_107 : idx < 106
                ·
                  have hidx : idx = 105 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK105 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 106 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK106 A u htot h0 hle2 hocc
            ·
              by_cases h_107_110 : idx < 108
              ·
                have hidx : idx = 107 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK107 A u htot h0 hle2 hocc
              ·
                by_cases h_108_110 : idx < 109
                ·
                  have hidx : idx = 108 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK108 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 109 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK109 A u htot h0 hle2 hocc
      ·
        by_cases h_110_132 : idx < 121
        ·
          by_cases h_110_121 : idx < 115
          ·
            by_cases h_110_115 : idx < 112
            ·
              by_cases h_110_112 : idx < 111
              ·
                have hidx : idx = 110 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK110 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 111 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK111 A u htot h0 hle2 hocc
            ·
              by_cases h_112_115 : idx < 113
              ·
                have hidx : idx = 112 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK112 A u htot h0 hle2 hocc
              ·
                by_cases h_113_115 : idx < 114
                ·
                  have hidx : idx = 113 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK113 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 114 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK114 A u htot h0 hle2 hocc
          ·
            by_cases h_115_121 : idx < 118
            ·
              by_cases h_115_118 : idx < 116
              ·
                have hidx : idx = 115 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK115 A u htot h0 hle2 hocc
              ·
                by_cases h_116_118 : idx < 117
                ·
                  have hidx : idx = 116 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK116 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 117 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK117 A u htot h0 hle2 hocc
            ·
              by_cases h_118_121 : idx < 119
              ·
                have hidx : idx = 118 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK118 A u htot h0 hle2 hocc
              ·
                by_cases h_119_121 : idx < 120
                ·
                  have hidx : idx = 119 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK119 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 120 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK120 A u htot h0 hle2 hocc
        ·
          by_cases h_121_132 : idx < 126
          ·
            by_cases h_121_126 : idx < 123
            ·
              by_cases h_121_123 : idx < 122
              ·
                have hidx : idx = 121 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK121 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 122 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK122 A u htot h0 hle2 hocc
            ·
              by_cases h_123_126 : idx < 124
              ·
                have hidx : idx = 123 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK123 A u htot h0 hle2 hocc
              ·
                by_cases h_124_126 : idx < 125
                ·
                  have hidx : idx = 124 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK124 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 125 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK125 A u htot h0 hle2 hocc
          ·
            by_cases h_126_132 : idx < 129
            ·
              by_cases h_126_129 : idx < 127
              ·
                have hidx : idx = 126 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK126 A u htot h0 hle2 hocc
              ·
                by_cases h_127_129 : idx < 128
                ·
                  have hidx : idx = 127 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK127 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 128 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK128 A u htot h0 hle2 hocc
            ·
              by_cases h_129_132 : idx < 130
              ·
                have hidx : idx = 129 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK129 A u htot h0 hle2 hocc
              ·
                by_cases h_130_132 : idx < 131
                ·
                  have hidx : idx = 130 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK130 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 131 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK131 A u htot h0 hle2 hocc
    ·
      by_cases h_132_176 : idx < 154
      ·
        by_cases h_132_154 : idx < 143
        ·
          by_cases h_132_143 : idx < 137
          ·
            by_cases h_132_137 : idx < 134
            ·
              by_cases h_132_134 : idx < 133
              ·
                have hidx : idx = 132 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK132 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 133 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK133 A u htot h0 hle2 hocc
            ·
              by_cases h_134_137 : idx < 135
              ·
                have hidx : idx = 134 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK134 A u htot h0 hle2 hocc
              ·
                by_cases h_135_137 : idx < 136
                ·
                  have hidx : idx = 135 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK135 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 136 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK136 A u htot h0 hle2 hocc
          ·
            by_cases h_137_143 : idx < 140
            ·
              by_cases h_137_140 : idx < 138
              ·
                have hidx : idx = 137 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK137 A u htot h0 hle2 hocc
              ·
                by_cases h_138_140 : idx < 139
                ·
                  have hidx : idx = 138 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK138 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 139 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK139 A u htot h0 hle2 hocc
            ·
              by_cases h_140_143 : idx < 141
              ·
                have hidx : idx = 140 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK140 A u htot h0 hle2 hocc
              ·
                by_cases h_141_143 : idx < 142
                ·
                  have hidx : idx = 141 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK141 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 142 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK142 A u htot h0 hle2 hocc
        ·
          by_cases h_143_154 : idx < 148
          ·
            by_cases h_143_148 : idx < 145
            ·
              by_cases h_143_145 : idx < 144
              ·
                have hidx : idx = 143 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK143 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 144 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK144 A u htot h0 hle2 hocc
            ·
              by_cases h_145_148 : idx < 146
              ·
                have hidx : idx = 145 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK145 A u htot h0 hle2 hocc
              ·
                by_cases h_146_148 : idx < 147
                ·
                  have hidx : idx = 146 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK146 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 147 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK147 A u htot h0 hle2 hocc
          ·
            by_cases h_148_154 : idx < 151
            ·
              by_cases h_148_151 : idx < 149
              ·
                have hidx : idx = 148 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK148 A u htot h0 hle2 hocc
              ·
                by_cases h_149_151 : idx < 150
                ·
                  have hidx : idx = 149 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK149 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 150 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK150 A u htot h0 hle2 hocc
            ·
              by_cases h_151_154 : idx < 152
              ·
                have hidx : idx = 151 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK151 A u htot h0 hle2 hocc
              ·
                by_cases h_152_154 : idx < 153
                ·
                  have hidx : idx = 152 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK152 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 153 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK153 A u htot h0 hle2 hocc
      ·
        by_cases h_154_176 : idx < 165
        ·
          by_cases h_154_165 : idx < 159
          ·
            by_cases h_154_159 : idx < 156
            ·
              by_cases h_154_156 : idx < 155
              ·
                have hidx : idx = 154 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK154 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 155 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK155 A u htot h0 hle2 hocc
            ·
              by_cases h_156_159 : idx < 157
              ·
                have hidx : idx = 156 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK156 A u htot h0 hle2 hocc
              ·
                by_cases h_157_159 : idx < 158
                ·
                  have hidx : idx = 157 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK157 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 158 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK158 A u htot h0 hle2 hocc
          ·
            by_cases h_159_165 : idx < 162
            ·
              by_cases h_159_162 : idx < 160
              ·
                have hidx : idx = 159 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK159 A u htot h0 hle2 hocc
              ·
                by_cases h_160_162 : idx < 161
                ·
                  have hidx : idx = 160 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK160 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 161 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK161 A u htot h0 hle2 hocc
            ·
              by_cases h_162_165 : idx < 163
              ·
                have hidx : idx = 162 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK162 A u htot h0 hle2 hocc
              ·
                by_cases h_163_165 : idx < 164
                ·
                  have hidx : idx = 163 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK163 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 164 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK164 A u htot h0 hle2 hocc
        ·
          by_cases h_165_176 : idx < 170
          ·
            by_cases h_165_170 : idx < 167
            ·
              by_cases h_165_167 : idx < 166
              ·
                have hidx : idx = 165 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK165 A u htot h0 hle2 hocc
              ·
                have hidx : idx = 166 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK166 A u htot h0 hle2 hocc
            ·
              by_cases h_167_170 : idx < 168
              ·
                have hidx : idx = 167 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK167 A u htot h0 hle2 hocc
              ·
                by_cases h_168_170 : idx < 169
                ·
                  have hidx : idx = 168 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK168 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 169 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK169 A u htot h0 hle2 hocc
          ·
            by_cases h_170_176 : idx < 173
            ·
              by_cases h_170_173 : idx < 171
              ·
                have hidx : idx = 170 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK170 A u htot h0 hle2 hocc
              ·
                by_cases h_171_173 : idx < 172
                ·
                  have hidx : idx = 171 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK171 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 172 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK172 A u htot h0 hle2 hocc
            ·
              by_cases h_173_176 : idx < 174
              ·
                have hidx : idx = 173 := by omega
                subst hidx
                simp [highExcArray] at hs; subst hs
                exact excOK173 A u htot h0 hle2 hocc
              ·
                by_cases h_174_176 : idx < 175
                ·
                  have hidx : idx = 174 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK174 A u htot h0 hle2 hocc
                ·
                  have hidx : idx = 175 := by omega
                  subst hidx
                  simp [highExcArray] at hs; subst hs
                  exact excOK175 A u htot h0 hle2 hocc

#print axioms highExcArray_sound
end H17Proof
