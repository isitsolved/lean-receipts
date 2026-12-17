import MidCore
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def midLowBlock : ℕ → List Profile
  | 1580 => lowBlock1580
  | 1600 => lowBlock1600
  | 1620 => lowBlock1620
  | 1640 => lowBlock1640
  | 1660 => lowBlock1660
  | 1680 => lowBlock1680
  | 1700 => lowBlock1700
  | 1720 => lowBlock1720
  | 1740 => lowBlock1740
  | 1760 => lowBlock1760
  | 1780 => lowBlock1780
  | 1800 => lowBlock1800
  | 1820 => lowBlock1820
  | 1840 => lowBlock1840
  | 1860 => lowBlock1860
  | 1880 => lowBlock1880
  | 1900 => lowBlock1900
  | 1920 => lowBlock1920
  | 1940 => lowBlock1940
  | 1960 => lowBlock1960
  | 1980 => lowBlock1980
  | 2000 => lowBlock2000
  | 2020 => lowBlock2020
  | 2040 => lowBlock2040
  | 2060 => lowBlock2060
  | 2080 => lowBlock2080
  | 2100 => lowBlock2100
  | 2120 => lowBlock2120
  | 2140 => lowBlock2140
  | 2160 => lowBlock2160
  | 2180 => lowBlock2180
  | 2200 => lowBlock2200
  | 2220 => lowBlock2220
  | 2240 => lowBlock2240
  | 2260 => lowBlock2260
  | 2280 => lowBlock2280
  | 2300 => lowBlock2300
  | 2320 => lowBlock2320
  | 2340 => lowBlock2340
  | 2360 => lowBlock2360
  | 2380 => lowBlock2380
  | 2400 => lowBlock2400
  | 2420 => lowBlock2420
  | 2440 => lowBlock2440
  | 2460 => lowBlock2460
  | 2480 => lowBlock2480
  | 2500 => lowBlock2500
  | 2520 => lowBlock2520
  | 2540 => lowBlock2540
  | 2560 => lowBlock2560
  | 2580 => lowBlock2580
  | 2600 => lowBlock2600
  | 2620 => lowBlock2620
  | 2640 => lowBlock2640
  | 2660 => lowBlock2660
  | 2680 => lowBlock2680
  | 2700 => lowBlock2700
  | 2720 => lowBlock2720
  | 2740 => lowBlock2740
  | 2760 => lowBlock2760
  | 2780 => lowBlock2780
  | 2800 => lowBlock2800
  | _ => []

theorem midLowBlockOK (b : ℕ) : AllSolved (midLowBlock b) := by
  unfold midLowBlock
  split
  · exact lowBlock1580OK
  · exact lowBlock1600OK
  · exact lowBlock1620OK
  · exact lowBlock1640OK
  · exact lowBlock1660OK
  · exact lowBlock1680OK
  · exact lowBlock1700OK
  · exact lowBlock1720OK
  · exact lowBlock1740OK
  · exact lowBlock1760OK
  · exact lowBlock1780OK
  · exact lowBlock1800OK
  · exact lowBlock1820OK
  · exact lowBlock1840OK
  · exact lowBlock1860OK
  · exact lowBlock1880OK
  · exact lowBlock1900OK
  · exact lowBlock1920OK
  · exact lowBlock1940OK
  · exact lowBlock1960OK
  · exact lowBlock1980OK
  · exact lowBlock2000OK
  · exact lowBlock2020OK
  · exact lowBlock2040OK
  · exact lowBlock2060OK
  · exact lowBlock2080OK
  · exact lowBlock2100OK
  · exact lowBlock2120OK
  · exact lowBlock2140OK
  · exact lowBlock2160OK
  · exact lowBlock2180OK
  · exact lowBlock2200OK
  · exact lowBlock2220OK
  · exact lowBlock2240OK
  · exact lowBlock2260OK
  · exact lowBlock2280OK
  · exact lowBlock2300OK
  · exact lowBlock2320OK
  · exact lowBlock2340OK
  · exact lowBlock2360OK
  · exact lowBlock2380OK
  · exact lowBlock2400OK
  · exact lowBlock2420OK
  · exact lowBlock2440OK
  · exact lowBlock2460OK
  · exact lowBlock2480OK
  · exact lowBlock2500OK
  · exact lowBlock2520OK
  · exact lowBlock2540OK
  · exact lowBlock2560OK
  · exact lowBlock2580OK
  · exact lowBlock2600OK
  · exact lowBlock2620OK
  · exact lowBlock2640OK
  · exact lowBlock2660OK
  · exact lowBlock2680OK
  · exact lowBlock2700OK
  · exact lowBlock2720OK
  · exact lowBlock2740OK
  · exact lowBlock2760OK
  · exact lowBlock2780OK
  · exact lowBlock2800OK
  · exact nilSolved

lemma all_in_lowBlocks (polys : List (ℤ × Profile)) (bs : List ℕ)
    (h : polys.all (fun kq => bs.any (fun b => (midLowBlock b).contains kq.2)) = true) :
    ∀ kq ∈ polys, Solved kq.2 := by
  intro kq hkq
  have hall := List.all_eq_true.mp h kq hkq
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hall
  exact midLowBlockOK b _ (by simpa [List.contains_eq_mem] using hb)

def midExcSupp0 : List Class := [0,1,2,3,4,5,6,7]
def midExcPolys0 : List (ℤ × Profile) := [(1,[(1,4),(3,2),(5,4),(7,2),(9,2),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,3),(5,2),(7,2),(9,2),(11,2),(13,1),(15,1)]),(1,[(1,4),(3,3),(5,3),(7,2),(9,2),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,3),(5,4),(7,1),(9,2),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,3),(5,4),(7,2),(9,1),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,1),(7,2),(9,2),(11,2),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,2),(7,1),(9,2),(11,2),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,2),(7,2),(9,1),(11,2),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,2),(7,2),(9,2),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,3),(7,1),(9,2),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,3),(7,2),(9,1),(11,1),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,4),(7,1),(9,1),(11,1),(13,1),(15,1)])]
theorem midExcOK0 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp0.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp0 [(.triple 3 1 6 7),(.triple 4 0 2 3),(.triple 5 0 1 2),(.triple 6 0 1 2),(.triple 7 0 1 2),(.twoPair 0 6 1 3),(.twoPair 0 7 1 3),(.twoPair 2 5 6 7)] midExcPolys0 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys0 [2780,2800]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp1 : List Class := [0,1,2,3,4,5,6]
def midExcPolys1 : List (ℤ × Profile) := [(1,[(1,3),(3,3),(5,3),(7,3),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,1),(5,3),(7,4),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,1),(5,4),(7,3),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,1),(5,4),(7,4),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,1),(5,4),(7,4),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,2),(5,2),(7,4),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,2),(5,3),(7,3),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,2),(5,3),(7,4),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,2),(5,3),(7,4),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,2),(5,4),(7,2),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,2),(5,4),(7,3),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,2),(5,4),(7,3),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,2),(5,4),(7,4),(9,1),(11,1),(13,1)]),(1,[(1,4),(3,3),(5,1),(7,4),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,2),(7,3),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,2),(7,4),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,2),(7,4),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,3),(5,3),(7,2),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,3),(7,3),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,3),(7,3),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,3),(5,3),(7,4),(9,1),(11,1),(13,1)]),(1,[(1,4),(3,3),(5,4),(7,1),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,4),(7,2),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,3),(5,4),(7,2),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,3),(5,4),(7,3),(9,1),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,1),(7,3),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,1),(7,4),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,1),(7,4),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,2),(7,2),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,2),(7,3),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,2),(7,3),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,2),(7,4),(9,1),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,3),(7,1),(9,2),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,3),(7,2),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,3),(7,2),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,3),(7,3),(9,1),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,4),(7,1),(9,1),(11,2),(13,1)]),(1,[(1,4),(3,4),(5,4),(7,1),(9,2),(11,1),(13,1)]),(1,[(1,4),(3,4),(5,4),(7,2),(9,1),(11,1),(13,1)])]
theorem midExcOK1 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp1.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp1 [(.triple 4 0 2 3),(.triple 5 0 1 2),(.triple 6 0 1 2),(.twoPair 0 6 1 3)] midExcPolys1 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys1 [2640,2660,2680,2700]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp2 : List Class := [0,1,2,3,4,5,7]
def midExcPolys2 : List (ℤ × Profile) := [(1,[(1,4),(3,2),(5,4),(7,2),(9,2),(11,2),(15,1)]),(1,[(1,4),(3,3),(5,3),(7,2),(9,2),(11,2),(15,1)]),(1,[(1,4),(3,3),(5,4),(7,1),(9,2),(11,2),(15,1)]),(1,[(1,4),(3,3),(5,4),(7,2),(9,1),(11,2),(15,1)]),(1,[(1,4),(3,3),(5,4),(7,2),(9,2),(11,1),(15,1)]),(1,[(1,4),(3,4),(5,2),(7,2),(9,2),(11,2),(15,1)]),(1,[(1,4),(3,4),(5,3),(7,1),(9,2),(11,2),(15,1)]),(1,[(1,4),(3,4),(5,3),(7,2),(9,1),(11,2),(15,1)]),(1,[(1,4),(3,4),(5,3),(7,2),(9,2),(11,1),(15,1)]),(1,[(1,4),(3,4),(5,4),(7,1),(9,1),(11,2),(15,1)]),(1,[(1,4),(3,4),(5,4),(7,1),(9,2),(11,1),(15,1)]),(1,[(1,4),(3,4),(5,4),(7,2),(9,1),(11,1),(15,1)])]
theorem midExcOK2 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp2.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp2 [(.triple 3 4 5 7),(.triple 4 0 2 3),(.triple 5 0 1 2),(.triple 7 0 1 2),(.twoPair 0 7 1 3)] midExcPolys2 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys2 [2700,2720]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp3 : List Class := [0,1,2,3,4,5]
def midExcPolys3 : List (ℤ × Profile) := [(43,[(1,1),(3,2),(39,2),(41,4),(43,4),(45,4)]),(43,[(1,2),(3,2),(39,2),(41,3),(43,4),(45,4)]),(43,[(1,2),(3,2),(39,2),(41,4),(43,4),(45,3)]),(57,[(1,1),(13,2),(15,4),(29,4),(43,2),(57,4)]),(35,[(1,1),(11,4),(23,2),(35,4),(47,4),(59,2)]),(35,[(1,2),(11,4),(23,3),(35,4),(47,2),(59,2)]),(35,[(1,2),(11,3),(23,3),(35,4),(47,3),(59,2)]),(57,[(1,1),(13,2),(15,4),(29,3),(43,3),(57,4)]),(35,[(1,1),(11,4),(23,3),(35,4),(47,3),(59,2)]),(35,[(1,2),(11,2),(23,3),(35,4),(47,4),(59,2)]),(57,[(1,1),(13,2),(15,3),(29,4),(43,3),(57,4)]),(35,[(1,1),(11,3),(23,3),(35,4),(47,4),(59,2)]),(35,[(1,1),(11,4),(23,3),(35,4),(47,4),(59,1)]),(51,[(1,1),(25,4),(27,4),(49,2),(51,4),(53,2)]),(35,[(1,2),(11,3),(23,4),(35,4),(47,2),(59,2)]),(57,[(1,1),(13,2),(15,4),(29,2),(43,4),(57,4)]),(35,[(1,1),(11,4),(23,4),(35,4),(47,2),(59,2)]),(35,[(1,2),(11,2),(23,4),(35,4),(47,3),(59,2)]),(57,[(1,1),(13,2),(15,3),(29,3),(43,4),(57,4)]),(35,[(1,1),(11,3),(23,4),(35,4),(47,3),(59,2)]),(35,[(1,1),(11,4),(23,4),(35,4),(47,3),(59,1)]),(55,[(1,1),(17,2),(19,4),(35,2),(37,4),(55,4)]),(57,[(1,1),(13,2),(15,2),(29,4),(43,4),(57,4)]),(35,[(1,1),(11,2),(23,4),(35,4),(47,4),(59,2)]),(35,[(1,1),(11,3),(23,4),(35,4),(47,4),(59,1)])]
theorem midExcOK3 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp3.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp3 [(.triple 4 0 2 3),(.triple 5 0 1 2)] midExcPolys3 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys3 [2160,2260,2280,2300,2320]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp4 : List Class := [0,1,2,3,4,6,7]
def midExcPolys4 : List (ℤ × Profile) := [(1,[(1,4),(3,3),(5,4),(7,2),(9,2),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,3),(7,2),(9,2),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,4),(7,1),(9,2),(13,1),(15,1)]),(1,[(1,4),(3,4),(5,4),(7,2),(9,1),(13,1),(15,1)])]
theorem midExcOK4 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp4.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp4 [(.triple 3 1 6 7),(.triple 4 0 2 3),(.triple 6 0 1 2),(.triple 7 0 1 2),(.twoPair 0 6 1 3),(.twoPair 0 7 1 3)] midExcPolys4 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys4 [2700]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp5 : List Class := [0,1,2,3,4,6]
def midExcPolys5 : List (ℤ × Profile) := [(59,[(1,1),(19,2),(29,4),(39,4),(49,2),(59,4)]),(59,[(1,1),(19,2),(29,4),(39,3),(49,3),(59,4)]),(59,[(1,1),(19,2),(29,3),(39,4),(49,3),(59,4)]),(57,[(1,1),(15,4),(27,1),(29,4),(43,3),(57,4)]),(59,[(1,1),(19,2),(29,4),(39,2),(49,4),(59,4)]),(59,[(1,1),(19,2),(29,3),(39,3),(49,4),(59,4)]),(57,[(1,1),(15,4),(27,1),(29,3),(43,4),(57,4)]),(59,[(1,1),(19,2),(29,2),(39,4),(49,4),(59,4)]),(57,[(1,1),(15,3),(27,1),(29,4),(43,4),(57,4)])]
theorem midExcOK5 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp5.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp5 [(.triple 4 0 2 3),(.triple 6 0 1 2),(.twoPair 0 6 1 3)] midExcPolys5 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys5 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp6 : List Class := [0,1,2,3,4,7,8]
def midExcPolys6 : List (ℤ × Profile) := [(1,[(1,4),(3,2),(5,4),(7,4),(9,1),(15,1),(17,1)])]
theorem midExcOK6 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp6.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp6 [(.triple 1 2 3 8),(.triple 4 0 2 3),(.triple 7 0 1 2),(.triple 8 0 1 2),(.twoPair 0 7 1 3),(.twoPair 0 8 1 3),(.twoPair 2 4 7 8)] midExcPolys6 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys6 [2720]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp7 : List Class := [0,1,2,3,4,7]
def midExcPolys7 : List (ℤ × Profile) := [(17,[(1,1),(9,4),(17,4),(25,2),(43,4),(51,2)]),(17,[(1,1),(9,4),(17,4),(25,2),(43,3),(51,3)]),(17,[(1,1),(9,3),(17,4),(25,2),(43,4),(51,3)]),(17,[(1,1),(9,4),(17,4),(25,1),(43,4),(51,3)]),(17,[(1,1),(9,4),(17,4),(25,2),(43,2),(51,4)]),(17,[(1,1),(9,3),(17,4),(25,2),(43,3),(51,4)]),(17,[(1,1),(9,4),(17,4),(25,1),(43,3),(51,4)]),(17,[(1,1),(9,2),(17,4),(25,2),(43,4),(51,4)]),(17,[(1,1),(9,3),(17,4),(25,1),(43,4),(51,4)])]
theorem midExcOK7 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp7.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp7 [(.triple 4 0 2 3),(.triple 7 0 1 2),(.twoPair 0 7 1 3)] midExcPolys7 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys7 [2180,2200,2220]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp8 : List Class := [0,1,2,3,4,8]
def midExcPolys8 : List (ℤ × Profile) := [(15,[(1,1),(7,2),(15,4),(23,4),(45,2),(53,4)])]
theorem midExcOK8 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp8.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp8 [(.triple 1 2 3 8),(.triple 4 0 2 3),(.triple 8 0 1 2),(.twoPair 0 8 1 3)] midExcPolys8 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys8 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp9 : List Class := [0,1,2,3,4]
def midExcPolys9 : List (ℤ × Profile) := [(57,[(1,2),(15,4),(29,4),(43,3),(57,4)]),(57,[(1,2),(15,4),(29,3),(43,4),(57,4)]),(57,[(1,2),(15,3),(29,4),(43,4),(57,4)]),(57,[(1,1),(15,4),(29,4),(43,4),(57,4)]),(43,[(1,2),(3,2),(41,4),(43,5),(45,4)]),(57,[(1,2),(15,4),(29,3),(43,3),(57,5)]),(57,[(1,2),(15,3),(29,4),(43,3),(57,5)]),(57,[(1,1),(15,4),(29,4),(43,3),(57,5)]),(57,[(1,2),(15,4),(29,2),(43,4),(57,5)]),(57,[(1,2),(15,3),(29,3),(43,4),(57,5)]),(57,[(1,1),(15,4),(29,3),(43,4),(57,5)]),(57,[(1,2),(15,2),(29,4),(43,4),(57,5)]),(57,[(1,1),(15,3),(29,4),(43,4),(57,5)]),(51,[(1,1),(25,5),(27,4),(51,5),(53,2)]),(57,[(1,2),(15,3),(29,2),(43,5),(57,5)]),(57,[(1,1),(15,4),(29,2),(43,5),(57,5)]),(57,[(1,2),(15,2),(29,3),(43,5),(57,5)]),(57,[(1,1),(15,3),(29,3),(43,5),(57,5)]),(55,[(1,1),(17,2),(19,4),(37,5),(55,5)]),(57,[(1,1),(15,2),(29,4),(43,5),(57,5)]),(43,[(1,1),(3,2),(41,4),(43,6),(45,4)]),(43,[(1,2),(3,2),(41,3),(43,6),(45,4)]),(43,[(1,2),(3,2),(41,4),(43,6),(45,3)]),(57,[(1,1),(15,4),(29,4),(43,2),(57,6)]),(57,[(1,2),(15,4),(29,2),(43,3),(57,6)]),(57,[(1,2),(15,3),(29,3),(43,3),(57,6)]),(57,[(1,1),(15,4),(29,3),(43,3),(57,6)]),(57,[(1,2),(15,2),(29,4),(43,3),(57,6)]),(57,[(1,1),(15,3),(29,4),(43,3),(57,6)]),(51,[(1,1),(25,4),(27,4),(51,6),(53,2)]),(57,[(1,2),(15,3),(29,2),(43,4),(57,6)]),(57,[(1,1),(15,4),(29,2),(43,4),(57,6)]),(57,[(1,2),(15,2),(29,3),(43,4),(57,6)]),(57,[(1,1),(15,3),(29,3),(43,4),(57,6)]),(55,[(1,1),(17,2),(19,4),(37,4),(55,6)]),(57,[(1,1),(15,2),(29,4),(43,4),(57,6)]),(51,[(1,1),(25,5),(27,3),(51,6),(53,2)]),(57,[(1,1),(15,4),(29,1),(43,5),(57,6)]),(57,[(1,2),(15,2),(29,2),(43,5),(57,6)]),(57,[(1,1),(15,3),(29,2),(43,5),(57,6)]),(55,[(1,1),(17,2),(19,3),(37,5),(55,6)]),(57,[(1,1),(15,2),(29,3),(43,5),(57,6)]),(57,[(1,1),(15,1),(29,4),(43,5),(57,6)]),(51,[(1,1),(25,6),(27,2),(51,6),(53,2)]),(57,[(1,1),(15,3),(29,1),(43,6),(57,6)]),(55,[(1,1),(17,2),(19,2),(37,6),(55,6)]),(57,[(1,1),(15,2),(29,2),(43,6),(57,6)]),(57,[(1,1),(15,1),(29,3),(43,6),(57,6)]),(43,[(1,1),(3,2),(41,3),(43,7),(45,4)]),(43,[(1,1),(3,2),(41,4),(43,7),(45,3)]),(43,[(1,1),(3,1),(41,4),(43,7),(45,4)]),(43,[(1,2),(3,2),(41,2),(43,7),(45,4)]),(43,[(1,2),(3,2),(41,3),(43,7),(45,3)]),(57,[(1,1),(15,4),(29,3),(43,2),(57,7)]),(43,[(1,2),(3,2),(41,4),(43,7),(45,2)]),(57,[(1,1),(15,3),(29,4),(43,2),(57,7)]),(51,[(1,1),(25,3),(27,4),(51,7),(53,2)]),(57,[(1,2),(15,3),(29,2),(43,3),(57,7)]),(57,[(1,1),(15,4),(29,2),(43,3),(57,7)]),(57,[(1,2),(15,2),(29,3),(43,3),(57,7)]),(57,[(1,1),(15,3),(29,3),(43,3),(57,7)]),(55,[(1,1),(17,2),(19,4),(37,3),(55,7)]),(57,[(1,1),(15,2),(29,4),(43,3),(57,7)]),(51,[(1,1),(25,4),(27,3),(51,7),(53,2)]),(57,[(1,1),(15,4),(29,1),(43,4),(57,7)]),(57,[(1,2),(15,2),(29,2),(43,4),(57,7)]),(57,[(1,1),(15,3),(29,2),(43,4),(57,7)]),(55,[(1,1),(17,2),(19,3),(37,4),(55,7)]),(57,[(1,1),(15,2),(29,3),(43,4),(57,7)]),(57,[(1,1),(15,1),(29,4),(43,4),(57,7)]),(51,[(1,1),(25,5),(27,2),(51,7),(53,2)]),(57,[(1,1),(15,3),(29,1),(43,5),(57,7)]),(55,[(1,1),(17,2),(19,2),(37,5),(55,7)]),(57,[(1,1),(15,2),(29,2),(43,5),(57,7)]),(57,[(1,1),(15,1),(29,3),(43,5),(57,7)]),(55,[(1,1),(17,2),(19,1),(37,6),(55,7)]),(57,[(1,1),(15,2),(29,1),(43,6),(57,7)]),(57,[(1,1),(15,1),(29,2),(43,6),(57,7)]),(57,[(1,1),(15,1),(29,1),(43,7),(57,7)]),(43,[(1,1),(3,2),(41,2),(43,8),(45,4)]),(43,[(1,1),(3,2),(41,3),(43,8),(45,3)]),(43,[(1,1),(3,1),(41,3),(43,8),(45,4)]),(43,[(1,1),(3,2),(41,4),(43,8),(45,2)]),(43,[(1,1),(3,1),(41,4),(43,8),(45,3)]),(51,[(1,1),(25,2),(27,4),(51,8),(53,2)]),(43,[(1,2),(3,2),(41,2),(43,8),(45,3)]),(57,[(1,1),(15,4),(29,2),(43,2),(57,8)]),(43,[(1,2),(3,2),(41,3),(43,8),(45,2)]),(57,[(1,1),(15,3),(29,3),(43,2),(57,8)]),(55,[(1,1),(17,2),(19,4),(37,2),(55,8)]),(57,[(1,1),(15,2),(29,4),(43,2),(57,8)]),(51,[(1,1),(25,3),(27,3),(51,8),(53,2)]),(57,[(1,1),(15,4),(29,1),(43,3),(57,8)]),(57,[(1,2),(15,2),(29,2),(43,3),(57,8)]),(57,[(1,1),(15,3),(29,2),(43,3),(57,8)]),(55,[(1,1),(17,2),(19,3),(37,3),(55,8)]),(57,[(1,1),(15,2),(29,3),(43,3),(57,8)]),(57,[(1,1),(15,1),(29,4),(43,3),(57,8)]),(51,[(1,1),(25,4),(27,2),(51,8),(53,2)]),(57,[(1,1),(15,3),(29,1),(43,4),(57,8)]),(55,[(1,1),(17,2),(19,2),(37,4),(55,8)]),(57,[(1,1),(15,2),(29,2),(43,4),(57,8)]),(57,[(1,1),(15,1),(29,3),(43,4),(57,8)]),(55,[(1,1),(17,2),(19,1),(37,5),(55,8)]),(57,[(1,1),(15,2),(29,1),(43,5),(57,8)]),(57,[(1,1),(15,1),(29,2),(43,5),(57,8)]),(57,[(1,1),(15,1),(29,1),(43,6),(57,8)])]
theorem midExcOK9 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp9.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp9 [(.four 2 0 1),(.four 3 0 1),(.triple 4 0 2 3)] midExcPolys9 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys9 [1580,1600,1780,1800,1820,1840,1860,1880,1900,1960,2000,2120,2140,2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp10 : List Class := [0,1,2,3,5,6,7]
def midExcPolys10 : List (ℤ × Profile) := [(1,[(1,4),(3,4),(5,4),(7,2),(11,1),(13,1),(15,1)])]
theorem midExcOK10 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp10.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp10 [(.triple 3 1 6 7),(.triple 5 0 1 2),(.triple 6 0 1 2),(.triple 7 0 1 2),(.twoPair 0 6 1 3),(.twoPair 0 7 1 3),(.twoPair 2 5 6 7)] midExcPolys10 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys10 [2700]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp11 : List Class := [0,1,2,3,5,6]
def midExcPolys11 : List (ℤ × Profile) := [(59,[(1,1),(9,2),(29,4),(39,4),(49,2),(59,4)]),(59,[(1,1),(9,2),(29,4),(39,3),(49,3),(59,4)]),(59,[(1,1),(9,2),(29,3),(39,4),(49,3),(59,4)]),(59,[(1,1),(9,1),(29,4),(39,4),(49,3),(59,4)]),(59,[(1,1),(9,2),(29,4),(39,2),(49,4),(59,4)]),(59,[(1,1),(9,2),(29,3),(39,3),(49,4),(59,4)]),(59,[(1,1),(9,1),(29,4),(39,3),(49,4),(59,4)]),(59,[(1,1),(9,2),(29,2),(39,4),(49,4),(59,4)]),(59,[(1,1),(9,1),(29,3),(39,4),(49,4),(59,4)])]
theorem midExcOK11 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp11.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp11 [(.triple 5 0 1 2),(.triple 6 0 1 2),(.twoPair 0 6 1 3)] midExcPolys11 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys11 [2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp12 : List Class := [0,1,2,3,5,7]
def midExcPolys12 : List (ℤ × Profile) := [(17,[(1,1),(9,4),(17,4),(43,4),(51,2),(59,2)]),(17,[(1,1),(9,4),(17,4),(43,3),(51,3),(59,2)]),(17,[(1,1),(9,3),(17,4),(43,4),(51,3),(59,2)]),(17,[(1,1),(9,4),(17,4),(43,4),(51,3),(59,1)]),(17,[(1,1),(9,4),(17,4),(43,2),(51,4),(59,2)]),(17,[(1,1),(9,3),(17,4),(43,3),(51,4),(59,2)]),(17,[(1,1),(9,4),(17,4),(43,3),(51,4),(59,1)]),(17,[(1,1),(9,2),(17,4),(43,4),(51,4),(59,2)]),(17,[(1,1),(9,3),(17,4),(43,4),(51,4),(59,1)])]
theorem midExcOK12 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp12.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp12 [(.triple 5 0 1 2),(.triple 7 0 1 2),(.twoPair 0 7 1 3)] midExcPolys12 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys12 [2180,2200,2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp13 : List Class := [0,1,2,3,5]
def midExcPolys13 : List (ℤ × Profile) := [(35,[(1,2),(11,4),(23,3),(35,4),(47,4)]),(35,[(1,2),(11,4),(23,4),(35,4),(47,3)]),(35,[(1,2),(11,3),(23,4),(35,4),(47,4)]),(35,[(1,1),(11,4),(23,4),(35,4),(47,4)])]
theorem midExcOK13 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp13.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp13 [(.four 0 2 5),(.four 1 3 5),(.four 2 0 1),(.four 3 0 1),(.triple 5 0 1 2)] midExcPolys13 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys13 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp14 : List Class := [0,1,2,3,6]
def midExcPolys14 : List (ℤ × Profile) := [(59,[(1,1),(29,4),(39,4),(49,4),(59,4)])]
theorem midExcOK14 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp14.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp14 [(.four 0 2 6),(.four 1 2 6),(.four 2 0 1),(.four 3 0 1),(.triple 6 0 1 2),(.twoPair 0 6 1 3)] midExcPolys14 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys14 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp15 : List Class := [0,1,2,3,7]
def midExcPolys15 : List (ℤ × Profile) := [(17,[(1,1),(9,4),(17,4),(43,4),(51,4)])]
theorem midExcOK15 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp15.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp15 [(.four 0 2 7),(.four 1 0 7),(.four 2 0 1),(.four 3 0 1),(.triple 7 0 1 2),(.twoPair 0 7 1 3)] midExcPolys15 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys15 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp16 : List Class := [0,1,2,3,28,29,30,31]
def midExcPolys16 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(5,2),(7,1),(57,1),(59,2),(61,2),(63,4)]),(1,[(1,4),(3,2),(5,1),(7,1),(57,1),(59,2),(61,2),(63,4)]),(1,[(1,4),(3,2),(5,2),(7,1),(57,1),(59,1),(61,2),(63,4)]),(1,[(1,4),(3,2),(5,2),(7,1),(57,1),(59,2),(61,1),(63,4)]),(1,[(1,4),(3,2),(5,2),(7,1),(57,1),(59,2),(61,2),(63,3)])]
theorem midExcOK16 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp16.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp16 [(.triple 1 2 3 28),(.triple 2 0 1 28),(.triple 3 0 1 28),(.triple 28 0 1 2),(.triple 29 0 1 2),(.triple 30 0 28 29),(.twoPair 0 3 1 28),(.twoPair 0 28 1 3)] midExcPolys16 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys16 [2780]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp17 : List Class := [0,1,2,3,29,30,31]
def midExcPolys17 : List (ℤ × Profile) := [(1,[(1,4),(3,2),(5,2),(7,1),(59,2),(61,2),(63,4)])]
theorem midExcOK17 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp17.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp17 [(.triple 1 2 3 29),(.triple 2 0 1 29),(.triple 3 0 1 29),(.triple 29 0 1 2),(.triple 30 1 2 3),(.twoPair 0 3 1 29)] midExcPolys17 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys17 [2640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp18 : List Class := [0,1,2,4,5,6,7]
def midExcPolys18 : List (ℤ × Profile) := [(1,[(1,4),(3,4),(5,4),(9,2),(11,1),(13,1),(15,1)])]
theorem midExcOK18 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp18.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp18 [(.triple 4 0 2 5),(.triple 5 0 1 2),(.triple 6 0 1 2),(.triple 7 0 1 2),(.twoPair 0 7 1 4),(.twoPair 1 6 2 4),(.twoPair 2 5 6 7)] midExcPolys18 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys18 [2640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp19 : List Class := [0,1,2,4,5,6]
def midExcPolys19 : List (ℤ × Profile) := [(59,[(1,1),(9,2),(19,2),(39,4),(49,4),(59,4)])]
theorem midExcOK19 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp19.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp19 [(.triple 4 0 2 5),(.triple 5 0 1 2),(.triple 6 0 1 2),(.twoPair 1 6 2 4)] midExcPolys19 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys19 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp20 : List Class := [0,1,2,4,5,7]
def midExcPolys20 : List (ℤ × Profile) := [(17,[(1,1),(17,4),(25,2),(43,4),(51,4),(59,2)])]
theorem midExcOK20 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp20.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp20 [(.triple 4 0 2 5),(.triple 5 0 1 2),(.triple 7 0 1 2),(.twoPair 0 7 1 4)] midExcPolys20 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys20 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp21 : List Class := [0,1,2,4,6,7]
def midExcPolys21 : List (ℤ × Profile) := [(59,[(1,1),(11,1),(19,4),(39,4),(49,3),(59,4)]),(59,[(1,1),(11,1),(19,4),(39,3),(49,4),(59,4)]),(59,[(1,1),(11,1),(19,3),(39,4),(49,4),(59,4)])]
theorem midExcOK21 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp21.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp21 [(.triple 6 0 1 2),(.triple 7 0 1 2),(.twoPair 0 7 1 4),(.twoPair 1 6 2 4),(.twoPair 2 6 4 7)] midExcPolys21 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys21 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp22 : List Class := [0,1,2,4,6]
def midExcPolys22 : List (ℤ × Profile) := [(59,[(1,1),(19,4),(39,4),(49,4),(59,4)])]
theorem midExcOK22 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp22.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp22 [(.four 0 2 6),(.four 1 2 6),(.four 2 0 1),(.four 4 0 1),(.triple 6 0 1 2),(.twoPair 1 6 2 4)] midExcPolys22 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys22 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp23 : List Class := [0,1,2,4,7]
def midExcPolys23 : List (ℤ × Profile) := [(17,[(1,1),(17,4),(25,4),(43,4),(51,4)])]
theorem midExcOK23 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp23.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp23 [(.four 0 2 7),(.four 1 0 7),(.four 2 0 1),(.four 4 0 1),(.triple 7 0 1 2),(.twoPair 0 7 1 4)] midExcPolys23 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys23 [1900]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp24 : List Class := [0,1,2,4,8]
def midExcPolys24 : List (ℤ × Profile) := [(15,[(1,1),(7,4),(15,4),(45,4),(53,4)])]
theorem midExcOK24 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp24.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp24 [(.four 0 2 8),(.four 1 0 8),(.four 2 0 1),(.four 4 0 1),(.triple 8 0 1 2),(.twoPair 0 8 1 4)] midExcPolys24 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys24 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp25 : List Class := [0,1,2,18,19,21,22]
def midExcPolys25 : List (ℤ × Profile) := [(1,[(1,4),(3,4),(5,1),(37,1),(39,1),(43,4),(45,2)])]
theorem midExcOK25 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp25.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp25 [(.triple 2 0 1 18),(.triple 18 0 1 2),(.triple 19 0 1 2),(.triple 22 1 2 19),(.twoPair 0 18 1 21),(.twoPair 1 19 2 21),(.twoPair 21 2 0 1)] midExcPolys25 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys25 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp26 : List Class := [0,1,2,18,21,22]
def midExcPolys26 : List (ℤ × Profile) := [(45,[(1,1),(7,3),(15,4),(23,4),(31,1),(45,4)]),(45,[(1,1),(7,4),(15,3),(23,4),(31,1),(45,4)]),(45,[(1,1),(7,4),(15,4),(23,3),(31,1),(45,4)])]
theorem midExcOK26 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp26.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp26 [(.triple 2 0 1 18),(.triple 18 0 1 2),(.twoPair 0 18 1 21),(.twoPair 21 2 0 1),(.twoPair 22 2 0 1)] midExcPolys26 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys26 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp27 : List Class := [0,1,2,19,20,21,22,23]
def midExcPolys27 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(5,1),(39,1),(41,3),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,1),(5,1),(39,1),(41,4),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,1),(5,1),(39,1),(41,4),(43,4),(45,1),(47,1)]),(1,[(1,4),(3,1),(5,1),(39,2),(41,2),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,2),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,3),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,3),(43,4),(45,1),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,4),(43,2),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,4),(43,3),(45,1),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,1),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,2),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,2),(43,4),(45,1),(47,1)]),(1,[(1,4),(3,2),(5,2),(39,2),(41,2),(43,2),(45,2),(47,1)])]
theorem midExcOK27 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp27.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp27 [(.triple 1 19 20 21),(.triple 2 0 1 19),(.triple 19 0 1 2),(.triple 22 0 2 23),(.triple 23 0 1 2),(.twoPair 0 23 1 20),(.twoPair 20 2 0 1),(.twoPair 21 2 0 1),(.twoPair 20 19 2 23)] midExcPolys27 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys27 [2740,2760]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp28 : List Class := [0,1,2,19,20,21,22]
def midExcPolys28 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(5,1),(39,1),(41,4),(43,4),(45,2)]),(1,[(1,4),(3,1),(5,1),(39,2),(41,3),(43,4),(45,2)]),(1,[(1,4),(3,1),(5,1),(39,2),(41,4),(43,3),(45,2)]),(1,[(1,4),(3,1),(5,1),(39,2),(41,4),(43,4),(45,1)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,3),(43,4),(45,2)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,4),(43,3),(45,2)]),(1,[(1,4),(3,2),(5,1),(39,1),(41,4),(43,4),(45,1)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,2),(43,4),(45,2)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,3),(43,3),(45,2)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,3),(43,4),(45,1)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,4),(43,2),(45,2)]),(1,[(1,4),(3,2),(5,1),(39,2),(41,4),(43,3),(45,1)])]
theorem midExcOK28 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp28.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp28 [(.triple 1 19 20 21),(.triple 2 0 1 19),(.triple 19 0 1 2),(.triple 22 1 2 19),(.twoPair 20 2 0 1),(.twoPair 21 2 0 1)] midExcPolys28 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys28 [2480,2500]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp29 : List Class := [0,1,2,19,20,21,23]
def midExcPolys29 : List (ℤ × Profile) := [(1,[(1,4),(3,2),(5,1),(39,1),(41,4),(43,4),(47,1)])]
theorem midExcOK29 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp29.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp29 [(.triple 1 19 20 21),(.triple 2 0 1 19),(.triple 19 0 1 2),(.triple 23 0 1 2),(.twoPair 0 23 1 20),(.twoPair 20 2 0 1),(.twoPair 20 19 2 23),(.twoPair 21 2 0 1)] midExcPolys29 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys29 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp30 : List Class := [0,1,2,19,20,21]
def midExcPolys30 : List (ℤ × Profile) := [(51,[(1,1),(17,4),(25,2),(43,4),(51,4),(59,2)])]
theorem midExcOK30 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp30.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp30 [(.triple 1 19 20 21),(.triple 2 0 1 19),(.triple 19 0 1 2),(.twoPair 20 2 0 1)] midExcPolys30 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys30 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp31 : List Class := [0,1,2,19,20,22,23]
def midExcPolys31 : List (ℤ × Profile) := [(1,[(1,4),(3,4),(5,1),(39,1),(41,4),(45,2),(47,1)]),(1,[(1,4),(3,4),(5,2),(39,2),(41,2),(45,2),(47,1)])]
theorem midExcOK31 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp31.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp31 [(.triple 2 0 1 19),(.triple 19 0 1 2),(.triple 22 0 2 23),(.triple 23 0 1 2),(.twoPair 0 23 1 20),(.twoPair 20 2 0 1),(.twoPair 20 19 2 23)] midExcPolys31 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys31 [2480]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp32 : List Class := [0,1,2,19,20,22]
def midExcPolys32 : List (ℤ × Profile) := [(51,[(1,1),(9,2),(25,4),(43,4),(51,4),(59,2)])]
theorem midExcOK32 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp32.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp32 [(.triple 2 0 1 19),(.triple 19 0 1 2),(.triple 22 1 2 19),(.twoPair 20 2 0 1)] midExcPolys32 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys32 [2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp33 : List Class := [0,1,2,20,21,22,23]
def midExcPolys33 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(5,1),(41,4),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(41,3),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(41,4),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,2),(5,1),(41,4),(43,4),(45,1),(47,1)])]
theorem midExcOK33 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp33.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp33 [(.triple 1 20 21 22),(.triple 2 0 1 20),(.triple 22 0 2 23),(.triple 23 0 1 2),(.twoPair 0 23 1 20),(.twoPair 20 2 0 1),(.twoPair 21 2 0 1)] midExcPolys33 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys33 [2480]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp34 : List Class := [0,1,2,20,21,22]
def midExcPolys34 : List (ℤ × Profile) := [(51,[(1,1),(9,4),(17,4),(25,1),(43,3),(51,4)]),(51,[(1,1),(9,4),(17,3),(25,1),(43,4),(51,4)]),(51,[(1,1),(9,3),(17,4),(25,1),(43,4),(51,4)]),(51,[(1,1),(9,4),(17,4),(25,2),(43,2),(51,4)]),(51,[(1,1),(9,4),(17,3),(25,2),(43,3),(51,4)]),(51,[(1,1),(9,3),(17,4),(25,2),(43,3),(51,4)]),(51,[(1,1),(9,4),(17,2),(25,2),(43,4),(51,4)]),(51,[(1,1),(9,3),(17,3),(25,2),(43,4),(51,4)]),(51,[(1,1),(9,2),(17,4),(25,2),(43,4),(51,4)])]
theorem midExcOK34 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp34.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp34 [(.triple 1 20 21 22),(.triple 2 0 1 20),(.twoPair 20 2 0 1),(.twoPair 21 2 0 1)] midExcPolys34 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys34 [2180,2200,2220]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp35 : List Class := [0,1,2,20,21,23]
def midExcPolys35 : List (ℤ × Profile) := [(49,[(1,1),(11,1),(19,3),(39,4),(49,4),(59,4)]),(49,[(1,1),(11,1),(19,4),(39,3),(49,4),(59,4)]),(49,[(1,1),(11,1),(19,4),(39,4),(49,4),(59,3)])]
theorem midExcOK35 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp35.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp35 [(.triple 2 0 1 20),(.triple 23 0 1 2),(.twoPair 0 23 1 20),(.twoPair 20 2 0 1),(.twoPair 21 2 0 1)] midExcPolys35 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys35 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp36 : List Class := [0,1,2,20,21]
def midExcPolys36 : List (ℤ × Profile) := [(51,[(1,1),(17,4),(25,4),(43,4),(51,4)])]
theorem midExcOK36 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp36.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp36 [(.four 0 2 20),(.four 1 0 20),(.triple 2 0 1 20),(.four 20 0 1),(.four 21 1 2),(.twoPair 20 2 0 1)] midExcPolys36 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys36 [1900]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp37 : List Class := [0,1,2,20,22]
def midExcPolys37 : List (ℤ × Profile) := [(51,[(1,1),(9,4),(25,4),(43,4),(51,4)])]
theorem midExcOK37 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp37.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp37 [(.four 0 2 20),(.four 1 0 20),(.triple 2 0 1 20),(.four 20 0 1),(.four 22 0 1),(.twoPair 20 2 0 1)] midExcPolys37 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys37 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp38 : List Class := [0,1,2,21,22]
def midExcPolys38 : List (ℤ × Profile) := [(51,[(1,1),(9,4),(17,4),(25,4),(51,4)])]
theorem midExcOK38 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp38.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp38 [(.four 0 2 21),(.four 1 0 21),(.triple 2 0 1 21),(.four 21 1 2),(.four 22 0 1),(.twoPair 21 2 0 1)] midExcPolys38 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys38 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp39 : List Class := [0,1,2,27,28,30,31]
def midExcPolys39 : List (ℤ × Profile) := [(1,[(1,4),(3,4),(5,2),(55,1),(57,1),(61,1),(63,4)])]
theorem midExcOK39 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp39.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp39 [(.triple 2 0 1 27),(.triple 27 0 1 2),(.triple 28 0 1 2),(.twoPair 0 30 1 27),(.twoPair 0 27 1 30),(.twoPair 0 28 1 31)] midExcPolys39 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys39 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp40 : List Class := [0,1,2,28,29,30,31]
def midExcPolys40 : List (ℤ × Profile) := [(1,[(1,4),(3,2),(5,2),(57,1),(59,2),(61,2),(63,4)])]
theorem midExcOK40 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp40.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp40 [(.triple 1 28 29 30),(.triple 2 0 1 28),(.triple 28 0 1 2),(.triple 29 0 1 2),(.triple 30 0 28 29),(.twoPair 0 28 1 31)] midExcPolys40 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys40 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp41 : List Class := [0,1,2,28,29,31]
def midExcPolys41 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(19,2),(27,4),(45,2),(55,4)])]
theorem midExcOK41 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp41.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp41 [(.triple 2 0 1 28),(.triple 28 0 1 2),(.triple 29 0 1 2),(.twoPair 0 28 1 31)] midExcPolys41 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys41 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp42 : List Class := [0,1,2,28,30,31]
def midExcPolys42 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(27,2),(37,4),(45,2),(55,4)]),(9,[(1,1),(9,4),(27,3),(37,4),(45,1),(55,4)]),(9,[(1,1),(9,4),(27,3),(37,3),(45,2),(55,4)]),(9,[(1,1),(9,4),(27,3),(37,4),(45,2),(55,3)]),(9,[(1,1),(9,4),(27,4),(37,3),(45,1),(55,4)]),(9,[(1,1),(9,4),(27,4),(37,4),(45,1),(55,3)]),(9,[(1,1),(9,4),(27,4),(37,2),(45,2),(55,4)]),(9,[(1,1),(9,4),(27,4),(37,3),(45,2),(55,3)]),(9,[(1,1),(9,4),(27,4),(37,4),(45,2),(55,2)])]
theorem midExcOK42 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp42.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp42 [(.triple 2 0 1 28),(.triple 28 0 1 2),(.twoPair 0 28 1 31)] midExcPolys42 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys42 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp43 : List Class := [0,1,2,29,30,31]
def midExcPolys43 : List (ℤ × Profile) := [(43,[(1,1),(21,4),(23,2),(41,2),(43,4),(63,4)]),(51,[(1,1),(13,4),(25,2),(39,4),(51,4),(63,2)]),(13,[(1,1),(13,4),(25,4),(39,2),(51,4),(63,2)]),(51,[(1,2),(13,4),(25,2),(39,3),(51,4),(63,2)]),(51,[(1,2),(13,3),(25,2),(39,4),(51,4),(63,2)]),(51,[(1,1),(13,4),(25,3),(39,4),(51,4),(63,1)]),(51,[(1,1),(13,4),(25,3),(39,3),(51,4),(63,2)]),(51,[(1,1),(13,3),(25,3),(39,4),(51,4),(63,2)]),(13,[(1,1),(13,4),(25,3),(39,3),(51,4),(63,2)]),(13,[(1,1),(13,4),(25,4),(39,3),(51,3),(63,2)]),(13,[(1,2),(13,4),(25,2),(39,3),(51,4),(63,2)]),(51,[(1,2),(13,3),(25,3),(39,3),(51,4),(63,2)]),(63,[(1,2),(3,4),(5,2),(59,2),(61,3),(63,4)]),(13,[(1,1),(13,4),(25,3),(39,4),(51,4),(63,1)]),(51,[(1,1),(13,3),(25,4),(39,4),(51,4),(63,1)]),(51,[(1,1),(13,4),(25,4),(39,2),(51,4),(63,2)]),(51,[(1,1),(13,3),(25,4),(39,3),(51,4),(63,2)]),(51,[(1,1),(13,2),(25,4),(39,4),(51,4),(63,2)]),(13,[(1,1),(13,4),(25,2),(39,4),(51,4),(63,2)]),(13,[(1,1),(13,4),(25,3),(39,4),(51,3),(63,2)]),(13,[(1,1),(13,4),(25,4),(39,4),(51,2),(63,2)]),(21,[(1,1),(21,4),(23,2),(41,2),(43,4),(63,4)]),(51,[(1,2),(13,3),(25,4),(39,2),(51,4),(63,2)]),(63,[(1,2),(3,3),(5,2),(59,2),(61,4),(63,4)]),(63,[(1,1),(3,4),(5,2),(59,2),(61,4),(63,4)])]
theorem midExcOK43 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp43.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp43 [(.triple 2 0 1 29),(.triple 29 0 1 2)] midExcPolys43 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys43 [2160,2280,2300,2320,2340]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp44 : List Class := [0,1,2,30,31]
def midExcPolys44 : List (ℤ × Profile) := [(51,[(1,2),(13,4),(25,3),(39,4),(51,4)]),(51,[(1,1),(13,4),(25,4),(39,4),(51,4)]),(51,[(1,2),(13,4),(25,4),(39,3),(51,4)]),(51,[(1,2),(13,3),(25,4),(39,4),(51,4)])]
theorem midExcOK44 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp44.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp44 [(.four 0 2 30),(.four 1 0 30),(.triple 2 0 1 30),(.four 30 0 1)] midExcPolys44 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys44 [1740,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp45 : List Class := [0,1,3,4,5,6]
def midExcPolys45 : List (ℤ × Profile) := [(59,[(1,1),(9,2),(19,2),(29,4),(49,4),(59,4)])]
theorem midExcOK45 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp45.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp45 [(.triple 4 0 3 6),(.triple 5 0 3 4),(.triple 6 0 1 3),(.twoPair 0 6 1 3)] midExcPolys45 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys45 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp46 : List Class := [0,1,3,4,5,7,8]
def midExcPolys46 : List (ℤ × Profile) := [(1,[(1,4),(3,4),(7,2),(9,4),(11,1),(15,1),(17,1)])]
theorem midExcOK46 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp46.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp46 [(.triple 3 4 5 7),(.triple 5 0 1 8),(.triple 7 0 1 3),(.triple 8 0 1 3),(.twoPair 0 7 1 3),(.twoPair 0 8 1 3),(.twoPair 4 5 0 7)] midExcPolys46 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys46 [2720]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp47 : List Class := [0,1,3,4,5,8]
def midExcPolys47 : List (ℤ × Profile) := [(15,[(1,1),(7,4),(15,4),(23,2),(37,2),(45,4)])]
theorem midExcOK47 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp47.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp47 [(.triple 3 4 5 8),(.triple 5 0 1 8),(.triple 8 0 1 3),(.twoPair 0 8 1 3)] midExcPolys47 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys47 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp48 : List Class := [0,1,3,4,5]
def midExcPolys48 : List (ℤ × Profile) := [(35,[(1,2),(11,4),(23,3),(35,4),(59,4)]),(35,[(1,2),(11,3),(23,4),(35,4),(59,4)]),(35,[(1,2),(11,4),(23,4),(35,4),(59,3)]),(35,[(1,1),(11,4),(23,4),(35,4),(59,4)]),(43,[(1,2),(3,4),(39,2),(43,5),(45,4)]),(35,[(1,2),(11,3),(23,3),(35,5),(59,4)]),(35,[(1,2),(11,4),(23,3),(35,5),(59,3)]),(35,[(1,1),(11,4),(23,3),(35,5),(59,4)]),(35,[(1,2),(11,2),(23,4),(35,5),(59,4)]),(35,[(1,2),(11,3),(23,4),(35,5),(59,3)]),(35,[(1,1),(11,3),(23,4),(35,5),(59,4)]),(35,[(1,2),(11,4),(23,4),(35,5),(59,2)]),(35,[(1,1),(11,4),(23,4),(35,5),(59,3)]),(43,[(1,1),(3,4),(39,2),(43,6),(45,4)]),(43,[(1,2),(3,4),(39,2),(43,6),(45,3)]),(43,[(1,2),(3,3),(39,2),(43,6),(45,4)]),(35,[(1,1),(11,4),(23,2),(35,6),(59,4)]),(35,[(1,2),(11,2),(23,3),(35,6),(59,4)]),(35,[(1,2),(11,3),(23,3),(35,6),(59,3)]),(35,[(1,1),(11,3),(23,3),(35,6),(59,4)]),(35,[(1,2),(11,4),(23,3),(35,6),(59,2)]),(35,[(1,1),(11,4),(23,3),(35,6),(59,3)]),(55,[(1,1),(17,4),(35,2),(37,4),(55,6)]),(35,[(1,2),(11,2),(23,4),(35,6),(59,3)]),(35,[(1,1),(11,2),(23,4),(35,6),(59,4)]),(35,[(1,2),(11,3),(23,4),(35,6),(59,2)]),(35,[(1,1),(11,3),(23,4),(35,6),(59,3)]),(57,[(1,1),(13,2),(15,4),(43,4),(57,6)]),(35,[(1,1),(11,4),(23,4),(35,6),(59,2)]),(43,[(1,1),(3,4),(39,2),(43,7),(45,3)]),(43,[(1,1),(3,3),(39,2),(43,7),(45,4)]),(43,[(1,1),(3,4),(39,1),(43,7),(45,4)]),(43,[(1,2),(3,4),(39,2),(43,7),(45,2)]),(43,[(1,2),(3,3),(39,2),(43,7),(45,3)]),(35,[(1,1),(11,3),(23,2),(35,7),(59,4)]),(43,[(1,2),(3,2),(39,2),(43,7),(45,4)]),(35,[(1,1),(11,4),(23,2),(35,7),(59,3)]),(55,[(1,1),(17,4),(35,2),(37,3),(55,7)]),(35,[(1,2),(11,2),(23,3),(35,7),(59,3)]),(35,[(1,1),(11,2),(23,3),(35,7),(59,4)]),(35,[(1,2),(11,3),(23,3),(35,7),(59,2)]),(35,[(1,1),(11,3),(23,3),(35,7),(59,3)]),(57,[(1,1),(13,2),(15,4),(43,3),(57,7)]),(35,[(1,1),(11,4),(23,3),(35,7),(59,2)]),(55,[(1,1),(17,3),(35,2),(37,4),(55,7)]),(35,[(1,1),(11,1),(23,4),(35,7),(59,4)]),(35,[(1,2),(11,2),(23,4),(35,7),(59,2)]),(35,[(1,1),(11,2),(23,4),(35,7),(59,3)]),(57,[(1,1),(13,2),(15,3),(43,4),(57,7)]),(35,[(1,1),(11,3),(23,4),(35,7),(59,2)]),(35,[(1,1),(11,4),(23,4),(35,7),(59,1)]),(43,[(1,1),(3,4),(39,2),(43,8),(45,2)]),(43,[(1,1),(3,3),(39,2),(43,8),(45,3)]),(43,[(1,1),(3,4),(39,1),(43,8),(45,3)]),(43,[(1,1),(3,2),(39,2),(43,8),(45,4)]),(43,[(1,1),(3,3),(39,1),(43,8),(45,4)]),(55,[(1,1),(17,4),(35,2),(37,2),(55,8)]),(43,[(1,2),(3,3),(39,2),(43,8),(45,2)]),(35,[(1,1),(11,2),(23,2),(35,8),(59,4)]),(43,[(1,2),(3,2),(39,2),(43,8),(45,3)]),(35,[(1,1),(11,3),(23,2),(35,8),(59,3)]),(57,[(1,1),(13,2),(15,4),(43,2),(57,8)]),(35,[(1,1),(11,4),(23,2),(35,8),(59,2)]),(55,[(1,1),(17,3),(35,2),(37,3),(55,8)]),(35,[(1,1),(11,1),(23,3),(35,8),(59,4)]),(35,[(1,2),(11,2),(23,3),(35,8),(59,2)]),(35,[(1,1),(11,2),(23,3),(35,8),(59,3)]),(57,[(1,1),(13,2),(15,3),(43,3),(57,8)]),(35,[(1,1),(11,3),(23,3),(35,8),(59,2)]),(35,[(1,1),(11,4),(23,3),(35,8),(59,1)]),(55,[(1,1),(17,2),(35,2),(37,4),(55,8)]),(35,[(1,1),(11,1),(23,4),(35,8),(59,3)]),(57,[(1,1),(13,2),(15,2),(43,4),(57,8)]),(35,[(1,1),(11,2),(23,4),(35,8),(59,2)]),(35,[(1,1),(11,3),(23,4),(35,8),(59,1)])]
theorem midExcOK48 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp48.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp48 [(.four 1 3 5),(.four 3 0 1),(.four 4 0 1),(.triple 5 0 3 4)] midExcPolys48 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys48 [1580,1600,1660,1680,1700,1720,1900,1980,2000,2020,2060,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp49 : List Class := [0,1,3,4,7,8]
def midExcPolys49 : List (ℤ × Profile) := [(15,[(1,1),(7,4),(15,4),(23,4),(31,1),(45,3)]),(15,[(1,1),(7,4),(15,4),(23,3),(31,1),(45,4)]),(15,[(1,1),(7,3),(15,4),(23,4),(31,1),(45,4)])]
theorem midExcOK49 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp49.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp49 [(.triple 7 0 1 3),(.triple 8 0 1 3),(.twoPair 0 7 1 3),(.twoPair 0 8 1 3)] midExcPolys49 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys49 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp50 : List Class := [0,1,3,4,7]
def midExcPolys50 : List (ℤ × Profile) := [(17,[(1,1),(9,4),(17,4),(25,4),(51,4)])]
theorem midExcOK50 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp50.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp50 [(.four 0 3 7),(.four 1 0 7),(.four 3 0 1),(.four 4 0 1),(.triple 7 0 1 3),(.twoPair 0 7 1 3)] midExcPolys50 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys50 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp51 : List Class := [0,1,3,4,8]
def midExcPolys51 : List (ℤ × Profile) := [(15,[(1,1),(7,4),(15,4),(23,4),(45,4)])]
theorem midExcOK51 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp51.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp51 [(.four 0 3 8),(.four 1 0 8),(.four 3 0 1),(.four 4 0 1),(.triple 8 0 1 3),(.twoPair 0 8 1 3)] midExcPolys51 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys51 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp52 : List Class := [0,1,3,4,29,30,31]
def midExcPolys52 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(7,1),(9,1),(59,2),(61,4),(63,4)])]
theorem midExcOK52 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp52.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp52 [(.triple 3 0 1 29),(.triple 4 0 1 29),(.triple 29 0 30 31),(.twoPair 0 1 4 29),(.twoPair 0 3 1 29),(.twoPair 0 4 1 29)] midExcPolys52 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys52 [2640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp53 : List Class := [0,1,3,5,7]
def midExcPolys53 : List (ℤ × Profile) := [(17,[(1,1),(9,4),(17,4),(51,4),(59,4)])]
theorem midExcOK53 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp53.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp53 [(.four 0 3 7),(.four 1 0 7),(.four 3 0 1),(.four 5 0 1),(.triple 7 0 1 3),(.twoPair 0 7 1 3)] midExcPolys53 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys53 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp54 : List Class := [0,1,3,28,30,31]
def midExcPolys54 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(27,3),(37,4),(55,4),(63,1)]),(55,[(1,1),(9,4),(27,3),(37,4),(55,4),(63,1)]),(55,[(1,1),(9,3),(27,4),(37,4),(55,4),(63,1)])]
theorem midExcOK54 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp54.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp54 [(.triple 3 0 1 28),(.triple 28 0 1 3),(.twoPair 0 3 1 28),(.twoPair 0 28 1 3)] midExcPolys54 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys54 [2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp55 : List Class := [0,1,3,29,30,31]
def midExcPolys55 : List (ℤ × Profile) := [(55,[(1,1),(9,4),(27,4),(37,2),(45,2),(55,4)]),(55,[(1,1),(9,4),(27,4),(37,3),(45,1),(55,4)]),(55,[(1,1),(9,4),(27,3),(37,3),(45,2),(55,4)]),(55,[(1,1),(9,3),(27,4),(37,3),(45,2),(55,4)]),(55,[(1,1),(9,4),(27,3),(37,4),(45,1),(55,4)]),(55,[(1,1),(9,3),(27,4),(37,4),(45,1),(55,4)]),(55,[(1,1),(9,4),(27,2),(37,4),(45,2),(55,4)]),(55,[(1,1),(9,3),(27,3),(37,4),(45,2),(55,4)]),(55,[(1,1),(9,2),(27,4),(37,4),(45,2),(55,4)])]
theorem midExcOK55 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp55.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp55 [(.triple 3 0 1 29),(.triple 29 0 30 31),(.twoPair 0 3 1 29)] midExcPolys55 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys55 [2200,2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp56 : List Class := [0,1,3,29,30]
def midExcPolys56 : List (ℤ × Profile) := [(55,[(1,1),(27,4),(37,4),(45,4),(55,4)])]
theorem midExcOK56 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp56.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp56 [(.four 0 3 29),(.four 1 0 29),(.triple 3 0 1 29),(.four 29 0 1),(.four 30 0 1),(.twoPair 0 3 1 29)] midExcPolys56 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys56 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp57 : List Class := [0,1,3,29,31]
def midExcPolys57 : List (ℤ × Profile) := [(55,[(1,1),(9,4),(37,4),(45,4),(55,4)])]
theorem midExcOK57 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp57.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp57 [(.four 0 3 29),(.four 1 0 29),(.triple 3 0 1 29),(.four 29 0 1),(.four 31 0 3),(.twoPair 0 3 1 29)] midExcPolys57 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys57 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp58 : List Class := [0,1,3,30,31]
def midExcPolys58 : List (ℤ × Profile) := [(55,[(1,1),(9,4),(27,4),(37,4),(55,4)])]
theorem midExcOK58 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp58.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp58 [(.four 0 3 30),(.four 1 0 30),(.triple 3 0 1 30),(.four 30 0 1),(.four 31 0 3),(.twoPair 0 3 1 30)] midExcPolys58 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys58 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp59 : List Class := [0,1,4,5,6]
def midExcPolys59 : List (ℤ × Profile) := [(59,[(1,2),(9,4),(19,2),(49,4),(59,5)]),(59,[(1,2),(9,4),(19,2),(49,3),(59,6)]),(57,[(1,1),(13,4),(27,2),(43,4),(57,6)]),(59,[(1,2),(9,3),(19,2),(49,4),(59,6)]),(59,[(1,1),(9,4),(19,2),(49,4),(59,6)]),(43,[(1,2),(3,2),(39,4),(43,7),(47,2)]),(57,[(1,1),(13,4),(27,2),(43,3),(57,7)]),(59,[(1,2),(9,3),(19,2),(49,3),(59,7)]),(59,[(1,1),(9,4),(19,2),(49,3),(59,7)]),(57,[(1,1),(13,3),(27,2),(43,4),(57,7)]),(59,[(1,1),(9,4),(19,1),(49,4),(59,7)]),(59,[(1,2),(9,2),(19,2),(49,4),(59,7)]),(59,[(1,1),(9,3),(19,2),(49,4),(59,7)]),(43,[(1,1),(3,2),(39,4),(43,8),(47,2)]),(57,[(1,1),(13,4),(27,2),(43,2),(57,8)]),(43,[(1,2),(3,2),(39,3),(43,8),(47,2)]),(59,[(1,1),(9,4),(19,2),(49,2),(59,8)]),(57,[(1,1),(13,3),(27,2),(43,3),(57,8)]),(59,[(1,1),(9,4),(19,1),(49,3),(59,8)]),(59,[(1,2),(9,2),(19,2),(49,3),(59,8)]),(59,[(1,1),(9,3),(19,2),(49,3),(59,8)]),(57,[(1,1),(13,2),(27,2),(43,4),(57,8)]),(59,[(1,1),(9,3),(19,1),(49,4),(59,8)]),(35,[(1,1),(23,4),(35,8),(57,2),(59,2)]),(59,[(1,1),(9,2),(19,2),(49,4),(59,8)])]
theorem midExcOK59 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp59.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp59 [(.four 1 5 6),(.triple 4 0 5 6),(.four 5 0 1),(.triple 6 0 4 5)] midExcPolys59 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys59 [1580,1640,1660,1740,1960,1980,2000,2060]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp60 : List Class := [0,1,5,6,7]
def midExcPolys60 : List (ℤ × Profile) := [(35,[(1,2),(13,2),(23,4),(35,5),(57,4)]),(35,[(1,2),(13,2),(23,3),(35,6),(57,4)]),(35,[(1,1),(13,2),(23,4),(35,6),(57,4)]),(35,[(1,2),(13,2),(23,4),(35,6),(57,3)]),(17,[(1,1),(17,6),(35,4),(51,4),(59,2)]),(43,[(1,2),(5,2),(39,2),(43,7),(47,4)]),(35,[(1,1),(13,2),(23,3),(35,7),(57,4)]),(35,[(1,2),(13,2),(23,3),(35,7),(57,3)]),(17,[(1,1),(17,7),(35,4),(51,3),(59,2)]),(35,[(1,1),(13,2),(23,4),(35,7),(57,3)]),(35,[(1,1),(13,1),(23,4),(35,7),(57,4)]),(59,[(1,2),(9,2),(11,2),(49,4),(59,7)]),(17,[(1,1),(17,7),(35,3),(51,4),(59,2)]),(43,[(1,1),(5,2),(39,2),(43,8),(47,4)]),(35,[(1,1),(13,2),(23,2),(35,8),(57,4)]),(43,[(1,2),(5,2),(39,2),(43,8),(47,3)]),(17,[(1,1),(17,8),(35,4),(51,2),(59,2)]),(35,[(1,1),(13,2),(23,3),(35,8),(57,3)]),(35,[(1,1),(13,1),(23,3),(35,8),(57,4)]),(59,[(1,2),(9,2),(11,2),(49,3),(59,8)]),(17,[(1,1),(17,8),(35,3),(51,3),(59,2)]),(35,[(1,1),(13,2),(23,4),(35,8),(57,2)]),(35,[(1,1),(13,1),(23,4),(35,8),(57,3)]),(59,[(1,1),(9,2),(11,2),(49,4),(59,8)]),(17,[(1,1),(17,8),(35,2),(51,4),(59,2)])]
theorem midExcOK60 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp60.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp60 [(.four 1 0 7),(.triple 5 0 6 7),(.four 6 0 1),(.triple 7 0 5 6)] midExcPolys60 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys60 [1620,1640,1720,1740,1900,1920,2040,2060,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp61 : List Class := [0,1,6,7,8]
def midExcPolys61 : List (ℤ × Profile) := [(43,[(1,2),(5,4),(37,2),(43,7),(47,2)]),(43,[(1,1),(5,4),(37,2),(43,8),(47,2)]),(59,[(1,1),(11,4),(21,2),(49,2),(59,8)]),(43,[(1,2),(5,3),(37,2),(43,8),(47,2)]),(15,[(1,1),(15,8),(31,4),(45,2),(61,2)])]
theorem midExcOK61 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp61.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp61 [(.triple 1 6 7 8),(.triple 6 0 7 8),(.four 7 0 1),(.triple 8 0 6 7)] midExcPolys61 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys61 [1620,1680,1880,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp62 : List Class := [0,1,7,8,9]
def midExcPolys62 : List (ℤ × Profile) := [(43,[(1,2),(5,2),(37,4),(43,7),(49,2)]),(43,[(1,1),(5,2),(37,4),(43,8),(49,2)]),(17,[(1,1),(17,8),(33,4),(51,2),(61,2)]),(43,[(1,2),(5,2),(37,3),(43,8),(49,2)]),(27,[(1,1),(21,2),(27,8),(47,2),(53,4)])]
theorem midExcOK62 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp62.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp62 [(.triple 1 7 8 9),(.triple 7 0 8 9),(.four 8 0 1),(.triple 9 0 7 8)] midExcPolys62 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys62 [1620,1920,1940,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp63 : List Class := [0,1,8,9,10]
def midExcPolys63 : List (ℤ × Profile) := [(43,[(1,2),(7,2),(37,2),(43,7),(49,4)]),(43,[(1,1),(7,2),(37,2),(43,8),(49,4)]),(15,[(1,1),(15,8),(29,4),(45,2),(59,2)]),(43,[(1,2),(7,2),(37,2),(43,8),(49,3)]),(61,[(1,1),(7,4),(13,2),(55,2),(61,8)])]
theorem midExcOK63 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp63.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp63 [(.triple 1 8 9 10),(.triple 8 0 9 10),(.four 9 0 1),(.triple 10 0 8 9)] midExcPolys63 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys63 [1640,1880,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp64 : List Class := [0,1,9,10,11]
def midExcPolys64 : List (ℤ × Profile) := [(43,[(1,2),(7,4),(35,2),(43,7),(49,2)]),(43,[(1,1),(7,4),(35,2),(43,8),(49,2)]),(27,[(1,1),(19,2),(27,8),(47,2),(55,4)]),(43,[(1,2),(7,3),(35,2),(43,8),(49,2)]),(39,[(1,1),(11,2),(27,2),(39,8),(51,4)])]
theorem midExcOK64 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp64.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp64 [(.triple 1 9 10 11),(.triple 9 0 10 11),(.four 10 0 1),(.triple 11 0 9 10)] midExcPolys64 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys64 [1640,1680,1920,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp65 : List Class := [0,1,10,11,12]
def midExcPolys65 : List (ℤ × Profile) := [(41,[(1,2),(5,2),(35,2),(41,7),(47,4)]),(43,[(1,1),(7,2),(35,4),(43,8),(51,2)]),(61,[(1,1),(5,4),(11,2),(55,2),(61,8)]),(41,[(1,2),(5,2),(35,2),(41,8),(47,3)]),(41,[(1,1),(5,2),(35,2),(41,8),(47,4)])]
theorem midExcOK65 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp65.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp65 [(.triple 1 10 11 12),(.triple 10 0 11 12),(.four 11 0 1),(.triple 12 0 10 11)] midExcPolys65 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys65 [1620,2020]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp66 : List Class := [0,1,11,12,13,24,25,26]
def midExcPolys66 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(23,1),(25,2),(27,2),(49,1),(51,4),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,3),(27,1),(49,1),(51,4),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,3),(27,2),(49,1),(51,3),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,3),(27,2),(49,1),(51,4),(53,1)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,1),(49,1),(51,3),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,1),(49,1),(51,4),(53,1)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(51,2),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(51,3),(53,1)])]
theorem midExcOK66 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp66.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp66 [(.triple 1 0 11 24),(.triple 11 0 1 25),(.triple 13 1 11 12),(.triple 24 0 1 12),(.triple 26 0 13 25),(.twoPair 0 1 11 24),(.twoPair 0 11 1 26),(.twoPair 0 24 1 11)] midExcPolys66 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys66 [2760]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp67 : List Class := [0,1,11,12,13,24,25]
def midExcPolys67 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(51,4)])]
theorem midExcOK67 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp67.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp67 [(.triple 1 0 11 24),(.triple 11 0 1 25),(.triple 13 1 11 12),(.triple 24 0 1 12),(.twoPair 0 1 11 24),(.twoPair 0 24 1 11),(.twoPair 25 11 12 13)] midExcPolys67 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys67 [2620]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp68 : List Class := [0,1,11,12,13,24,26]
def midExcPolys68 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(53,4)])]
theorem midExcOK68 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp68.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp68 [(.triple 1 0 11 24),(.triple 11 0 1 26),(.triple 13 1 11 12),(.triple 24 0 1 12),(.twoPair 0 1 11 24),(.twoPair 0 11 1 26),(.twoPair 0 24 1 11)] midExcPolys68 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys68 [2620]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp69 : List Class := [0,1,11,12,13,25,26]
def midExcPolys69 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(23,1),(25,3),(27,2),(51,4),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,1),(51,4),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,2),(51,3),(53,2)]),(1,[(1,4),(3,1),(23,1),(25,4),(27,2),(51,4),(53,1)])]
theorem midExcOK69 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp69.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp69 [(.triple 1 0 11 25),(.triple 11 0 1 25),(.triple 13 1 11 12),(.triple 26 0 13 25),(.twoPair 0 1 11 25),(.twoPair 0 11 1 26)] midExcPolys69 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys69 [2620]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp70 : List Class := [0,1,11,12,13]
def midExcPolys70 : List (ℤ × Profile) := [(43,[(1,2),(9,2),(35,2),(43,7),(51,4)]),(43,[(1,1),(9,2),(35,2),(43,8),(51,4)]),(39,[(1,1),(11,2),(29,2),(39,8),(49,4)]),(43,[(1,2),(9,2),(35,2),(43,8),(51,3)]),(19,[(1,1),(19,8),(37,4),(53,2),(57,2)])]
theorem midExcOK70 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp70.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp70 [(.triple 1 11 12 13),(.triple 11 0 12 13),(.four 12 0 1),(.triple 13 1 11 12)] midExcPolys70 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys70 [1640,1680,1920,2060]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp71 : List Class := [0,1,11,12,24,25,26]
def midExcPolys71 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(23,1),(25,4),(49,1),(51,4),(53,2)])]
theorem midExcOK71 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp71.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp71 [(.triple 1 0 11 24),(.triple 11 0 1 25),(.triple 24 0 1 12),(.triple 26 0 24 25),(.twoPair 0 1 11 24),(.twoPair 0 11 1 26),(.twoPair 0 24 1 11)] midExcPolys71 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys71 [2560]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp72 : List Class := [0,1,11,12,25,26]
def midExcPolys72 : List (ℤ × Profile) := [(39,[(1,1),(11,1),(19,4),(39,4),(49,3),(59,4)]),(39,[(1,1),(11,1),(19,4),(39,4),(49,4),(59,3)]),(39,[(1,1),(11,1),(19,3),(39,4),(49,4),(59,4)])]
theorem midExcOK72 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp72.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp72 [(.triple 1 0 11 25),(.triple 11 0 1 25),(.twoPair 0 1 11 25),(.twoPair 0 11 1 26)] midExcPolys72 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys72 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp73 : List Class := [0,1,12,13,14,25,26]
def midExcPolys73 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(25,2),(27,4),(29,1),(51,4),(53,1)])]
theorem midExcOK73 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp73.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp73 [(.triple 1 0 12 25),(.triple 12 0 13 14),(.triple 14 0 1 25),(.triple 26 0 13 14),(.twoPair 0 1 12 25),(.twoPair 0 14 1 25),(.twoPair 0 26 1 14)] midExcPolys73 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys73 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp74 : List Class := [0,1,12,13,14]
def midExcPolys74 : List (ℤ × Profile) := [(41,[(1,2),(5,2),(37,2),(41,7),(45,4)]),(43,[(1,1),(9,4),(33,2),(43,8),(51,2)]),(41,[(1,1),(5,2),(37,2),(41,8),(45,4)]),(41,[(1,2),(5,2),(37,2),(41,8),(45,3)]),(53,[(1,1),(23,4),(31,2),(45,2),(53,8)])]
theorem midExcOK74 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp74.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp74 [(.triple 1 12 13 14),(.triple 12 0 13 14),(.four 13 0 1),(.triple 14 0 12 13)] midExcPolys74 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys74 [1620,1660,1960,2020,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp75 : List Class := [0,1,12,13,24,25,26]
def midExcPolys75 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(25,2),(27,2),(49,2),(51,4),(53,2)]),(1,[(1,4),(3,1),(25,3),(27,1),(49,2),(51,4),(53,2)]),(1,[(1,4),(3,1),(25,3),(27,2),(49,1),(51,4),(53,2)]),(1,[(1,4),(3,1),(25,3),(27,2),(49,2),(51,3),(53,2)]),(1,[(1,4),(3,1),(25,3),(27,2),(49,2),(51,4),(53,1)]),(1,[(1,4),(3,1),(25,4),(27,1),(49,1),(51,4),(53,2)]),(1,[(1,4),(3,1),(25,4),(27,1),(49,2),(51,3),(53,2)]),(1,[(1,4),(3,1),(25,4),(27,1),(49,2),(51,4),(53,1)]),(1,[(1,4),(3,1),(25,4),(27,2),(49,1),(51,3),(53,2)]),(1,[(1,4),(3,1),(25,4),(27,2),(49,1),(51,4),(53,1)]),(1,[(1,4),(3,1),(25,4),(27,2),(49,2),(51,2),(53,2)]),(1,[(1,4),(3,1),(25,4),(27,2),(49,2),(51,3),(53,1)])]
theorem midExcOK75 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp75.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp75 [(.triple 1 0 12 24),(.triple 13 1 24 26),(.triple 24 0 1 12),(.triple 26 0 13 25),(.twoPair 0 1 12 24)] midExcPolys75 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys75 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp76 : List Class := [0,1,12,13,24,25]
def midExcPolys76 : List (ℤ × Profile) := [(43,[(1,1),(9,4),(17,4),(43,4),(51,2),(59,2)]),(43,[(1,1),(9,3),(17,4),(43,4),(51,3),(59,2)]),(43,[(1,1),(9,4),(17,4),(43,4),(51,3),(59,1)]),(43,[(1,1),(9,4),(17,3),(43,4),(51,3),(59,2)]),(43,[(1,1),(9,2),(17,4),(43,4),(51,4),(59,2)]),(43,[(1,1),(9,3),(17,4),(43,4),(51,4),(59,1)]),(43,[(1,1),(9,3),(17,3),(43,4),(51,4),(59,2)]),(43,[(1,1),(9,4),(17,3),(43,4),(51,4),(59,1)]),(43,[(1,1),(9,4),(17,2),(43,4),(51,4),(59,2)])]
theorem midExcOK76 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp76.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp76 [(.triple 1 0 12 24),(.triple 24 0 1 12),(.twoPair 0 1 12 24)] midExcPolys76 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys76 [2180,2200,2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp77 : List Class := [0,1,12,13,24,26]
def midExcPolys77 : List (ℤ × Profile) := [(43,[(1,1),(9,2),(25,4),(43,4),(51,4),(59,2)])]
theorem midExcOK77 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp77.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp77 [(.triple 1 0 12 24),(.triple 13 1 24 26),(.triple 24 0 1 12),(.twoPair 0 1 12 24)] midExcPolys77 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys77 [2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp78 : List Class := [0,1,12,13,25,26]
def midExcPolys78 : List (ℤ × Profile) := [(43,[(1,1),(9,4),(17,4),(25,2),(43,4),(51,2)]),(43,[(1,1),(9,3),(17,4),(25,2),(43,4),(51,3)]),(43,[(1,1),(9,4),(17,3),(25,2),(43,4),(51,3)]),(43,[(1,1),(9,4),(17,4),(25,1),(43,4),(51,3)]),(43,[(1,1),(9,2),(17,4),(25,2),(43,4),(51,4)]),(43,[(1,1),(9,3),(17,3),(25,2),(43,4),(51,4)]),(43,[(1,1),(9,3),(17,4),(25,1),(43,4),(51,4)]),(43,[(1,1),(9,4),(17,2),(25,2),(43,4),(51,4)]),(43,[(1,1),(9,4),(17,3),(25,1),(43,4),(51,4)])]
theorem midExcOK78 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp78.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp78 [(.triple 1 0 12 25),(.triple 26 0 13 25),(.twoPair 0 1 12 25)] midExcPolys78 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys78 [2180,2200,2220]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp79 : List Class := [0,1,12,13,25]
def midExcPolys79 : List (ℤ × Profile) := [(43,[(1,1),(9,4),(17,4),(43,4),(51,4)])]
theorem midExcOK79 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp79.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp79 [(.four 0 12 25),(.triple 1 0 12 25),(.four 12 0 1),(.four 13 0 1),(.four 25 0 1),(.twoPair 0 1 12 25)] midExcPolys79 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys79 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp80 : List Class := [0,1,12,13,26]
def midExcPolys80 : List (ℤ × Profile) := [(43,[(1,1),(9,4),(25,4),(43,4),(51,4)])]
theorem midExcOK80 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp80.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp80 [(.four 0 12 26),(.triple 1 0 12 26),(.four 12 0 1),(.four 13 0 1),(.four 26 0 1),(.twoPair 0 1 12 26)] midExcPolys80 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys80 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp81 : List Class := [0,1,12,24,25,26]
def midExcPolys81 : List (ℤ × Profile) := [(43,[(1,1),(17,4),(25,2),(43,4),(51,4),(59,2)])]
theorem midExcOK81 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp81.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp81 [(.triple 1 0 12 24),(.triple 24 0 1 12),(.triple 26 0 24 25),(.twoPair 0 1 12 24)] midExcPolys81 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys81 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp82 : List Class := [0,1,12,25,26]
def midExcPolys82 : List (ℤ × Profile) := [(43,[(1,1),(17,4),(25,4),(43,4),(51,4)])]
theorem midExcOK82 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp82.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp82 [(.four 0 12 25),(.triple 1 0 12 25),(.four 12 0 1),(.four 25 0 1),(.four 26 0 1),(.twoPair 0 1 12 25)] midExcPolys82 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys82 [1900]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp83 : List Class := [0,1,13,14,15]
def midExcPolys83 : List (ℤ × Profile) := [(33,[(1,2),(5,2),(29,2),(33,7),(61,4)]),(43,[(1,1),(9,2),(33,4),(43,8),(53,2)]),(19,[(1,1),(19,8),(39,4),(51,2),(57,2)]),(33,[(1,2),(5,2),(29,2),(33,8),(61,3)]),(33,[(1,1),(5,2),(29,2),(33,8),(61,4)])]
theorem midExcOK83 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp83.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp83 [(.triple 1 13 14 15),(.triple 13 0 14 15),(.four 14 0 1),(.triple 15 0 13 14)] midExcPolys83 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys83 [1620,1640,1920,2020]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp84 : List Class := [0,1,13,24,25]
def midExcPolys84 : List (ℤ × Profile) := [(43,[(1,1),(9,4),(17,4),(43,4),(59,4)])]
theorem midExcOK84 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp84.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp84 [(.four 0 13 24),(.triple 1 0 13 24),(.four 13 0 1),(.four 24 0 1),(.four 25 0 1),(.twoPair 0 1 13 24)] midExcPolys84 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys84 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp85 : List Class := [0,1,14,15,16,17,30,31]
def midExcPolys85 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(29,1),(31,1),(33,4),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,2),(33,3),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,2),(33,4),(35,1),(61,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,2),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,3),(35,1),(61,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,4),(35,1),(61,1),(63,2)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,1),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,2),(35,1),(61,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,3),(35,1),(61,1),(63,2)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,4),(35,1),(61,1),(63,1)])]
theorem midExcOK85 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp85.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp85 [(.triple 1 0 14 30),(.triple 14 0 1 17),(.triple 17 0 1 14),(.triple 30 0 1 14),(.twoPair 0 1 14 30),(.twoPair 0 14 1 17),(.twoPair 0 17 1 14),(.twoPair 0 30 1 14)] midExcPolys85 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys85 [2720,2740]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp86 : List Class := [0,1,14,15,16,17,31]
def midExcPolys86 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(29,1),(31,2),(33,4),(35,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,3),(35,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,4),(35,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,2),(35,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,3),(35,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,4),(35,1),(63,2)])]
theorem midExcOK86 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp86.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp86 [(.triple 1 0 14 31),(.triple 14 0 1 17),(.triple 17 0 1 14),(.twoPair 0 1 14 31),(.twoPair 0 14 1 17),(.twoPair 0 17 1 14)] midExcPolys86 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys86 [2440]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp87 : List Class := [0,1,14,15,16,30,31]
def midExcPolys87 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(29,1),(31,2),(33,4),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,3),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,3),(33,4),(61,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,2),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,3),(61,1),(63,3)]),(1,[(1,4),(3,1),(29,1),(31,4),(33,4),(61,1),(63,2)]),(1,[(1,4),(3,1),(29,2),(31,3),(33,2),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,2),(31,4),(33,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(29,2),(31,4),(33,2),(61,1),(63,3)])]
theorem midExcOK87 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp87.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp87 [(.triple 1 0 14 30),(.triple 14 0 1 31),(.triple 30 0 1 14),(.twoPair 0 1 14 30),(.twoPair 0 30 1 14),(.twoPair 16 14 0 15)] midExcPolys87 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys87 [2420]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp88 : List Class := [0,1,14,15,16,31]
def midExcPolys88 : List (ℤ × Profile) := [(53,[(1,1),(11,4),(21,3),(31,1),(43,4),(53,4)]),(43,[(1,1),(11,3),(21,4),(33,1),(43,4),(53,4)]),(53,[(1,1),(11,3),(21,4),(31,1),(43,4),(53,4)]),(43,[(1,1),(11,2),(21,4),(33,2),(43,4),(53,4)])]
theorem midExcOK88 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp88.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp88 [(.triple 1 0 14 31),(.triple 14 0 1 31),(.twoPair 0 1 14 31),(.twoPair 16 14 0 15)] midExcPolys88 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys88 [2240,2260]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp89 : List Class := [0,1,14,15,16]
def midExcPolys89 : List (ℤ × Profile) := [(53,[(1,1),(21,4),(31,2),(43,4),(53,6)]),(43,[(1,1),(11,4),(33,1),(43,7),(53,4)]),(53,[(1,1),(21,3),(31,2),(43,4),(53,7)]),(53,[(1,1),(21,4),(31,2),(43,3),(53,7)]),(31,[(1,2),(3,2),(31,7),(35,2),(63,4)]),(43,[(1,1),(11,4),(33,1),(43,8),(53,3)]),(43,[(1,1),(11,3),(33,1),(43,8),(53,4)]),(43,[(1,1),(11,2),(33,2),(43,8),(53,4)]),(53,[(1,1),(21,2),(31,2),(43,4),(53,8)]),(53,[(1,1),(21,3),(31,2),(43,3),(53,8)]),(53,[(1,1),(21,4),(31,2),(43,2),(53,8)]),(31,[(1,2),(3,2),(31,8),(35,2),(63,3)]),(31,[(1,1),(3,2),(31,8),(35,2),(63,4)])]
theorem midExcOK89 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp89.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp89 [(.triple 1 14 15 16),(.triple 14 0 15 16),(.four 15 0 14),(.four 16 0 15),(.twoPair 16 14 0 15)] midExcPolys89 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys89 [1580,1680,1700,1940,1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp90 : List Class := [0,1,15,16,17,30,31]
def midExcPolys90 : List (ℤ × Profile) := [(1,[(1,4),(3,1),(31,1),(33,4),(35,2),(61,1),(63,4)]),(1,[(1,4),(3,1),(31,2),(33,3),(35,2),(61,1),(63,4)]),(1,[(1,4),(3,1),(31,2),(33,4),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(31,2),(33,4),(35,2),(61,1),(63,3)]),(1,[(1,4),(3,1),(31,3),(33,3),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(31,3),(33,4),(35,1),(61,1),(63,3)]),(1,[(1,4),(3,1),(31,4),(33,2),(35,1),(61,1),(63,4)]),(1,[(1,4),(3,1),(31,4),(33,3),(35,1),(61,1),(63,3)]),(1,[(1,4),(3,1),(31,4),(33,4),(35,1),(61,1),(63,2)])]
theorem midExcOK90 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp90.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp90 [(.triple 1 0 15 30),(.triple 17 0 1 31),(.triple 30 0 1 15),(.twoPair 0 1 15 30),(.twoPair 0 30 1 15),(.twoPair 15 17 0 16)] midExcPolys90 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys90 [2400,2420]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp91 : List Class := [0,1,15,16,17,31]
def midExcPolys91 : List (ℤ × Profile) := [(43,[(1,1),(11,4),(21,4),(31,2),(43,4),(53,2)]),(43,[(1,1),(11,4),(21,4),(31,1),(43,4),(53,3)]),(43,[(1,1),(11,3),(21,4),(31,1),(43,4),(53,4)]),(43,[(1,1),(11,4),(21,3),(31,1),(43,4),(53,4)])]
theorem midExcOK91 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp91.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp91 [(.triple 1 0 15 31),(.triple 17 0 1 31),(.twoPair 0 1 15 31),(.twoPair 15 17 0 16)] midExcPolys91 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys91 [2260]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp92 : List Class := [0,1,15,16,17]
def midExcPolys92 : List (ℤ × Profile) := [(11,[(1,1),(11,6),(21,4),(33,2),(43,4)]),(43,[(1,1),(11,4),(31,1),(43,7),(53,4)]),(33,[(1,2),(3,2),(29,2),(33,7),(63,4)]),(11,[(1,1),(11,7),(21,4),(33,2),(43,3)]),(11,[(1,1),(11,7),(21,3),(33,2),(43,4)]),(43,[(1,1),(11,4),(31,2),(43,8),(53,2)]),(43,[(1,1),(11,4),(31,1),(43,8),(53,3)]),(43,[(1,1),(11,3),(31,1),(43,8),(53,4)]),(33,[(1,1),(3,2),(29,2),(33,8),(63,4)]),(33,[(1,2),(3,2),(29,2),(33,8),(63,3)]),(11,[(1,1),(11,8),(21,4),(33,2),(43,2)]),(11,[(1,1),(11,8),(21,3),(33,2),(43,3)]),(11,[(1,1),(11,8),(21,2),(33,2),(43,4)])]
theorem midExcOK92 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp92.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp92 [(.triple 1 15 16 17),(.four 15 0 16),(.four 16 0 15),(.triple 17 0 15 16),(.twoPair 15 17 0 16)] midExcPolys92 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys92 [1580,1680,1700,1720,1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp93 : List Class := [0,1,15,16,30,31]
def midExcPolys93 : List (ℤ × Profile) := [(21,[(1,1),(11,3),(21,4),(43,4),(53,4),(63,1)]),(43,[(1,1),(11,3),(21,4),(43,4),(53,4),(63,1)]),(43,[(1,1),(11,4),(21,3),(43,4),(53,4),(63,1)])]
theorem midExcOK93 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp93.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp93 [(.triple 1 0 15 30),(.triple 30 0 1 15),(.twoPair 0 1 15 30),(.twoPair 0 30 1 15)] midExcPolys93 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys93 [2260]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp94 : List Class := [0,1,15,16,31]
def midExcPolys94 : List (ℤ × Profile) := [(43,[(1,1),(11,4),(21,4),(43,4),(53,4)])]
theorem midExcOK94 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp94.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp94 [(.four 0 15 31),(.triple 1 0 15 31),(.four 15 0 16),(.four 16 0 15),(.four 31 0 15),(.twoPair 0 1 15 31)] midExcPolys94 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys94 [1680]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp95 : List Class := [0,1,16,17,18]
def midExcPolys95 : List (ℤ × Profile) := [(31,[(1,2),(5,2),(31,7),(35,2),(61,4)]),(43,[(1,1),(11,2),(31,4),(43,8),(55,2)]),(31,[(1,1),(5,2),(31,8),(35,2),(61,4)]),(31,[(1,2),(5,2),(31,8),(35,2),(61,3)]),(45,[(1,1),(7,2),(39,4),(45,8),(51,2)])]
theorem midExcOK95 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp95.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp95 [(.triple 1 16 17 18),(.triple 16 0 17 18),(.four 17 0 1),(.triple 18 0 16 17)] midExcPolys95 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys95 [1620,1640,1680,2020]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp96 : List Class := [0,1,17,18,19]
def midExcPolys96 : List (ℤ × Profile) := [(11,[(1,2),(11,7),(23,4),(33,2),(45,2)]),(43,[(1,1),(13,2),(31,2),(43,8),(55,4)]),(11,[(1,1),(11,8),(23,4),(33,2),(45,2)]),(11,[(1,2),(11,8),(23,3),(33,2),(45,2)]),(23,[(1,1),(23,8),(37,2),(45,4),(59,2)])]
theorem midExcOK96 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp96.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp96 [(.triple 1 17 18 19),(.triple 17 0 18 19),(.four 18 0 1),(.triple 19 0 17 18)] midExcPolys96 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys96 [1720,1740,1960,2080,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp97 : List Class := [0,1,18,19,20]
def midExcPolys97 : List (ℤ × Profile) := [(45,[(1,2),(7,2),(37,4),(45,7),(53,2)]),(43,[(1,1),(13,4),(29,2),(43,8),(55,2)]),(45,[(1,1),(7,2),(37,4),(45,8),(53,2)]),(45,[(1,2),(7,2),(37,3),(45,8),(53,2)]),(25,[(1,1),(25,8),(29,2),(49,4),(53,2)])]
theorem midExcOK97 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp97.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp97 [(.triple 1 18 19 20),(.triple 18 0 19 20),(.four 19 0 1),(.triple 20 0 18 19)] midExcPolys97 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys97 [1640,1760,1980,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp98 : List Class := [0,1,18,19,21,22]
def midExcPolys98 : List (ℤ × Profile) := [(45,[(1,1),(7,4),(15,4),(23,2),(37,2),(45,4)])]
theorem midExcOK98 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp98.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp98 [(.triple 18 0 1 21),(.triple 19 0 1 22),(.triple 22 1 18 19),(.twoPair 0 18 1 21)] midExcPolys98 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys98 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp99 : List Class := [0,1,18,20,21]
def midExcPolys99 : List (ℤ × Profile) := [(45,[(1,1),(7,4),(15,4),(45,4),(53,4)])]
theorem midExcOK99 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp99.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp99 [(.four 0 18 21),(.four 1 0 18),(.triple 18 0 1 21),(.four 20 0 1),(.four 21 1 18),(.twoPair 0 18 1 21)] midExcPolys99 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys99 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp100 : List Class := [0,1,18,21,22]
def midExcPolys100 : List (ℤ × Profile) := [(45,[(1,1),(7,4),(15,4),(23,4),(45,4)])]
theorem midExcOK100 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp100.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp100 [(.four 0 18 21),(.four 1 0 18),(.triple 18 0 1 21),(.four 21 1 18),(.four 22 0 1),(.twoPair 0 18 1 21)] midExcPolys100 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys100 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp101 : List Class := [0,1,19,20,21,22,23]
def midExcPolys101 : List (ℤ × Profile) := [(1,[(1,3),(3,2),(39,2),(41,3),(43,3),(45,3),(47,1)]),(1,[(1,4),(3,1),(39,1),(41,2),(43,4),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,1),(41,3),(43,3),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,1),(41,3),(43,4),(45,3),(47,1)]),(1,[(1,4),(3,1),(39,1),(41,4),(43,2),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,1),(41,4),(43,3),(45,3),(47,1)]),(1,[(1,4),(3,1),(39,1),(41,4),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,1),(43,4),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,2),(43,3),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,2),(43,4),(45,3),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,3),(43,2),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,3),(43,3),(45,3),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,3),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,4),(43,1),(45,4),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,4),(43,2),(45,3),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,4),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,1),(39,2),(41,4),(43,4),(45,1),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,1),(43,4),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,2),(43,3),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,2),(43,4),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,3),(43,2),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,3),(43,3),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,3),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,4),(43,1),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,4),(43,2),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,4),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,2),(39,1),(41,4),(43,4),(45,1),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,1),(43,3),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,1),(43,4),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,2),(43,2),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,2),(43,3),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,2),(43,4),(45,2),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,3),(43,1),(45,4),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,3),(43,2),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,3),(43,3),(45,2),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,3),(43,4),(45,1),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,4),(43,1),(45,3),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,4),(43,2),(45,2),(47,1)]),(1,[(1,4),(3,2),(39,2),(41,4),(43,3),(45,1),(47,1)])]
theorem midExcOK101 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp101.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp101 [(.triple 1 19 20 21),(.triple 19 0 1 22),(.triple 23 0 1 19),(.twoPair 0 23 1 20)] midExcPolys101 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys101 [2360,2380,2400]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp102 : List Class := [0,1,19,20,21,22]
def midExcPolys102 : List (ℤ × Profile) := [(23,[(1,1),(11,4),(23,4),(35,4),(47,3),(59,1)]),(23,[(1,1),(11,4),(23,4),(35,3),(47,4),(59,1)]),(23,[(1,1),(11,3),(23,4),(35,4),(47,4),(59,1)]),(43,[(1,1),(13,2),(15,4),(29,2),(43,4),(57,4)]),(43,[(1,1),(13,2),(15,4),(29,3),(43,4),(57,3)]),(43,[(1,1),(13,2),(15,3),(29,3),(43,4),(57,4)]),(43,[(1,1),(13,2),(15,4),(29,4),(43,4),(57,2)]),(43,[(1,1),(13,2),(15,3),(29,4),(43,4),(57,3)]),(43,[(1,1),(13,2),(15,2),(29,4),(43,4),(57,4)]),(23,[(1,1),(11,4),(23,4),(35,4),(47,2),(59,2)]),(23,[(1,1),(11,4),(23,4),(35,3),(47,3),(59,2)]),(23,[(1,1),(11,3),(23,4),(35,4),(47,3),(59,2)]),(23,[(1,1),(11,4),(23,4),(35,2),(47,4),(59,2)]),(23,[(1,1),(11,3),(23,4),(35,3),(47,4),(59,2)]),(23,[(1,1),(11,2),(23,4),(35,4),(47,4),(59,2)]),(25,[(1,1),(25,4),(27,4),(49,2),(51,4),(53,2)]),(23,[(1,2),(11,4),(23,4),(35,3),(47,2),(59,2)]),(23,[(1,2),(11,3),(23,4),(35,4),(47,2),(59,2)]),(3,[(1,2),(3,4),(5,3),(7,4),(9,2),(11,2)]),(23,[(1,2),(11,3),(23,4),(35,3),(47,3),(59,2)]),(23,[(1,2),(11,2),(23,4),(35,4),(47,3),(59,2)]),(3,[(1,1),(3,4),(5,4),(7,4),(9,2),(11,2)]),(3,[(1,2),(3,4),(5,4),(7,3),(9,2),(11,2)]),(23,[(1,2),(11,2),(23,4),(35,3),(47,4),(59,2)]),(37,[(1,1),(17,2),(19,4),(35,2),(37,4),(55,4)])]
theorem midExcOK102 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp102.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp102 [(.triple 1 19 20 21),(.triple 19 0 1 22)] midExcPolys102 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys102 [2160,2260,2280,2300,2320]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp103 : List Class := [0,1,19,20,21,23]
def midExcPolys103 : List (ℤ × Profile) := [(49,[(1,1),(9,2),(19,2),(39,4),(49,4),(59,4)])]
theorem midExcOK103 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp103.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp103 [(.triple 1 19 20 21),(.triple 19 0 20 21),(.triple 23 0 1 19),(.twoPair 0 23 1 20)] midExcPolys103 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys103 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp104 : List Class := [0,1,19,20,21]
def midExcPolys104 : List (ℤ × Profile) := [(43,[(1,2),(13,2),(29,4),(43,5),(57,4)]),(43,[(1,1),(13,2),(29,4),(43,6),(57,4)]),(23,[(1,1),(23,6),(35,4),(47,4),(59,2)]),(43,[(1,2),(13,2),(29,3),(43,6),(57,4)]),(43,[(1,2),(13,2),(29,4),(43,6),(57,3)]),(43,[(1,1),(13,1),(29,4),(43,7),(57,4)]),(43,[(1,1),(13,2),(29,3),(43,7),(57,4)]),(43,[(1,1),(13,2),(29,4),(43,7),(57,3)]),(23,[(1,1),(23,7),(35,4),(47,3),(59,2)]),(23,[(1,1),(23,7),(35,3),(47,4),(59,2)]),(43,[(1,2),(13,2),(29,2),(43,7),(57,4)]),(43,[(1,2),(13,2),(29,3),(43,7),(57,3)]),(3,[(1,2),(3,7),(5,4),(9,2),(11,2)]),(43,[(1,1),(13,1),(29,3),(43,8),(57,4)]),(43,[(1,1),(13,1),(29,4),(43,8),(57,3)]),(43,[(1,1),(13,2),(29,2),(43,8),(57,4)]),(43,[(1,1),(13,2),(29,3),(43,8),(57,3)]),(43,[(1,1),(13,2),(29,4),(43,8),(57,2)]),(23,[(1,1),(23,8),(35,4),(47,2),(59,2)]),(23,[(1,1),(23,8),(35,3),(47,3),(59,2)]),(23,[(1,1),(23,8),(35,2),(47,4),(59,2)]),(25,[(1,1),(25,8),(49,2),(51,4),(53,2)]),(43,[(1,2),(13,2),(29,2),(43,8),(57,3)]),(3,[(1,2),(3,8),(5,3),(9,2),(11,2)]),(3,[(1,1),(3,8),(5,4),(9,2),(11,2)])]
theorem midExcOK104 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp104.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp104 [(.triple 1 19 20 21),(.triple 19 0 20 21),(.four 20 0 1),(.four 21 19 20)] midExcPolys104 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys104 [1620,1720,1740,1960,1980,2020,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp105 : List Class := [0,1,19,20,22,23]
def midExcPolys105 : List (ℤ × Profile) := [(49,[(1,1),(9,2),(19,2),(29,4),(39,4),(49,4)]),(49,[(1,1),(9,1),(19,3),(29,4),(39,4),(49,4)]),(49,[(1,1),(9,2),(19,3),(29,4),(39,3),(49,4)]),(49,[(1,1),(9,2),(19,3),(29,3),(39,4),(49,4)]),(49,[(1,1),(9,1),(19,4),(29,4),(39,3),(49,4)]),(49,[(1,1),(9,1),(19,4),(29,3),(39,4),(49,4)]),(49,[(1,1),(9,2),(19,4),(29,4),(39,2),(49,4)]),(49,[(1,1),(9,2),(19,4),(29,3),(39,3),(49,4)]),(49,[(1,1),(9,2),(19,4),(29,2),(39,4),(49,4)])]
theorem midExcOK105 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp105.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp105 [(.triple 19 0 1 22),(.triple 23 0 1 19),(.twoPair 0 23 1 20)] midExcPolys105 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys105 [2160,2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp106 : List Class := [0,1,19,20,22]
def midExcPolys106 : List (ℤ × Profile) := [(23,[(1,2),(11,4),(23,4),(47,4),(59,3)]),(23,[(1,1),(11,4),(23,4),(47,4),(59,4)]),(23,[(1,2),(11,4),(23,4),(47,3),(59,4)]),(23,[(1,2),(11,3),(23,4),(47,4),(59,4)])]
theorem midExcOK106 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp106.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp106 [(.four 0 19 22),(.four 1 0 19),(.triple 19 0 1 22),(.four 20 0 1),(.four 22 0 1)] midExcPolys106 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys106 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp107 : List Class := [0,1,19,20,23]
def midExcPolys107 : List (ℤ × Profile) := [(49,[(1,1),(9,4),(19,4),(39,4),(49,4)])]
theorem midExcOK107 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp107.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp107 [(.four 0 19 23),(.four 1 0 19),(.four 19 0 1),(.four 20 0 1),(.triple 23 0 1 19),(.twoPair 0 23 1 20)] midExcPolys107 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys107 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp108 : List Class := [0,1,19,21,22,23]
def midExcPolys108 : List (ℤ × Profile) := [(49,[(1,1),(9,2),(19,2),(29,4),(49,4),(59,4)])]
theorem midExcOK108 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp108.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp108 [(.triple 1 19 21 23),(.triple 19 0 1 22),(.triple 23 0 1 19),(.twoPair 21 23 0 22)] midExcPolys108 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys108 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp109 : List Class := [0,1,19,21,22]
def midExcPolys109 : List (ℤ × Profile) := [(23,[(1,2),(11,4),(23,4),(35,4),(59,3)]),(23,[(1,1),(11,4),(23,4),(35,4),(59,4)]),(23,[(1,2),(11,4),(23,4),(35,3),(59,4)]),(23,[(1,2),(11,3),(23,4),(35,4),(59,4)])]
theorem midExcOK109 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp109.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp109 [(.four 0 19 22),(.four 1 0 19),(.triple 19 0 1 22),(.four 22 0 1)] midExcPolys109 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys109 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp110 : List Class := [0,1,20,21,22,23]
def midExcPolys110 : List (ℤ × Profile) := [(43,[(1,1),(15,4),(27,1),(29,3),(43,4),(57,4)]),(43,[(1,1),(15,4),(27,1),(29,4),(43,4),(57,3)]),(43,[(1,1),(15,3),(27,1),(29,4),(43,4),(57,4)]),(49,[(1,1),(19,2),(29,4),(39,2),(49,4),(59,4)]),(49,[(1,1),(19,2),(29,4),(39,3),(49,4),(59,3)]),(49,[(1,1),(19,2),(29,3),(39,3),(49,4),(59,4)]),(49,[(1,1),(19,2),(29,4),(39,4),(49,4),(59,2)]),(49,[(1,1),(19,2),(29,3),(39,4),(49,4),(59,3)]),(49,[(1,1),(19,2),(29,2),(39,4),(49,4),(59,4)])]
theorem midExcOK110 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp110.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp110 [(.triple 1 20 21 22),(.triple 23 0 1 20),(.twoPair 0 23 1 20)] midExcPolys110 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys110 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp111 : List Class := [0,1,20,21,22]
def midExcPolys111 : List (ℤ × Profile) := [(43,[(1,1),(15,4),(29,4),(43,4),(57,4)]),(43,[(1,2),(15,4),(29,3),(43,4),(57,4)]),(43,[(1,2),(15,4),(29,4),(43,4),(57,3)]),(43,[(1,2),(15,3),(29,4),(43,4),(57,4)]),(43,[(1,1),(15,4),(29,2),(43,5),(57,5)]),(43,[(1,1),(15,4),(29,3),(43,5),(57,4)]),(43,[(1,1),(15,3),(29,3),(43,5),(57,5)]),(43,[(1,1),(15,4),(29,4),(43,5),(57,3)]),(43,[(1,1),(15,3),(29,4),(43,5),(57,4)]),(43,[(1,1),(15,2),(29,4),(43,5),(57,5)]),(25,[(1,1),(25,5),(27,4),(51,5),(53,2)]),(43,[(1,2),(15,4),(29,2),(43,5),(57,4)]),(43,[(1,2),(15,3),(29,2),(43,5),(57,5)]),(43,[(1,2),(15,4),(29,3),(43,5),(57,3)]),(43,[(1,2),(15,3),(29,3),(43,5),(57,4)]),(43,[(1,2),(15,2),(29,3),(43,5),(57,5)]),(3,[(1,2),(3,5),(5,4),(7,4),(9,2)]),(43,[(1,2),(15,3),(29,4),(43,5),(57,3)]),(43,[(1,2),(15,2),(29,4),(43,5),(57,4)]),(37,[(1,1),(17,2),(19,4),(37,5),(55,5)]),(43,[(1,1),(15,4),(29,1),(43,6),(57,5)]),(43,[(1,1),(15,3),(29,1),(43,6),(57,6)]),(43,[(1,1),(15,4),(29,2),(43,6),(57,4)]),(43,[(1,1),(15,3),(29,2),(43,6),(57,5)]),(43,[(1,1),(15,2),(29,2),(43,6),(57,6)]),(43,[(1,1),(15,4),(29,3),(43,6),(57,3)]),(43,[(1,1),(15,3),(29,3),(43,6),(57,4)]),(43,[(1,1),(15,2),(29,3),(43,6),(57,5)]),(43,[(1,1),(15,1),(29,3),(43,6),(57,6)]),(43,[(1,1),(15,4),(29,4),(43,6),(57,2)]),(43,[(1,1),(15,3),(29,4),(43,6),(57,3)]),(43,[(1,1),(15,2),(29,4),(43,6),(57,4)]),(43,[(1,1),(15,1),(29,4),(43,6),(57,5)]),(25,[(1,1),(25,6),(27,4),(51,4),(53,2)]),(25,[(1,1),(25,6),(27,3),(51,5),(53,2)]),(25,[(1,1),(25,6),(27,2),(51,6),(53,2)]),(43,[(1,2),(15,4),(29,2),(43,6),(57,3)]),(43,[(1,2),(15,3),(29,2),(43,6),(57,4)]),(43,[(1,2),(15,2),(29,2),(43,6),(57,5)]),(37,[(1,1),(17,2),(19,2),(37,6),(55,6)]),(3,[(1,2),(3,6),(5,3),(7,4),(9,2)]),(43,[(1,2),(15,3),(29,3),(43,6),(57,3)]),(43,[(1,2),(15,2),(29,3),(43,6),(57,4)]),(37,[(1,1),(17,2),(19,3),(37,6),(55,5)]),(3,[(1,1),(3,6),(5,4),(7,4),(9,2)]),(3,[(1,2),(3,6),(5,4),(7,3),(9,2)]),(43,[(1,2),(15,2),(29,4),(43,6),(57,3)]),(37,[(1,1),(17,2),(19,4),(37,6),(55,4)]),(43,[(1,1),(15,4),(29,1),(43,7),(57,4)]),(43,[(1,1),(15,3),(29,1),(43,7),(57,5)]),(43,[(1,1),(15,2),(29,1),(43,7),(57,6)]),(43,[(1,1),(15,1),(29,1),(43,7),(57,7)]),(43,[(1,1),(15,4),(29,2),(43,7),(57,3)]),(43,[(1,1),(15,3),(29,2),(43,7),(57,4)]),(43,[(1,1),(15,2),(29,2),(43,7),(57,5)]),(43,[(1,1),(15,1),(29,2),(43,7),(57,6)]),(43,[(1,1),(15,4),(29,3),(43,7),(57,2)]),(43,[(1,1),(15,3),(29,3),(43,7),(57,3)]),(43,[(1,1),(15,2),(29,3),(43,7),(57,4)]),(43,[(1,1),(15,1),(29,3),(43,7),(57,5)]),(3,[(1,1),(3,7),(5,4),(7,4),(9,1)]),(43,[(1,1),(15,3),(29,4),(43,7),(57,2)]),(43,[(1,1),(15,2),(29,4),(43,7),(57,3)]),(43,[(1,1),(15,1),(29,4),(43,7),(57,4)]),(25,[(1,1),(25,7),(27,4),(51,3),(53,2)]),(25,[(1,1),(25,7),(27,3),(51,4),(53,2)]),(25,[(1,1),(25,7),(27,2),(51,5),(53,2)]),(37,[(1,1),(17,2),(19,1),(37,7),(55,6)]),(3,[(1,2),(3,7),(5,2),(7,4),(9,2)]),(43,[(1,2),(15,3),(29,2),(43,7),(57,3)]),(43,[(1,2),(15,2),(29,2),(43,7),(57,4)]),(37,[(1,1),(17,2),(19,2),(37,7),(55,5)]),(3,[(1,1),(3,7),(5,3),(7,4),(9,2)]),(3,[(1,2),(3,7),(5,3),(7,3),(9,2)]),(43,[(1,2),(15,2),(29,3),(43,7),(57,3)]),(37,[(1,1),(17,2),(19,3),(37,7),(55,4)]),(3,[(1,1),(3,7),(5,4),(7,3),(9,2)]),(3,[(1,2),(3,7),(5,4),(7,2),(9,2)]),(37,[(1,1),(17,2),(19,4),(37,7),(55,3)]),(43,[(1,1),(15,4),(29,1),(43,8),(57,3)]),(43,[(1,1),(15,3),(29,1),(43,8),(57,4)]),(43,[(1,1),(15,2),(29,1),(43,8),(57,5)]),(43,[(1,1),(15,1),(29,1),(43,8),(57,6)]),(43,[(1,1),(15,4),(29,2),(43,8),(57,2)]),(43,[(1,1),(15,3),(29,2),(43,8),(57,3)]),(43,[(1,1),(15,2),(29,2),(43,8),(57,4)]),(43,[(1,1),(15,1),(29,2),(43,8),(57,5)]),(3,[(1,1),(3,8),(5,3),(7,4),(9,1)]),(43,[(1,1),(15,3),(29,3),(43,8),(57,2)]),(43,[(1,1),(15,2),(29,3),(43,8),(57,3)]),(43,[(1,1),(15,1),(29,3),(43,8),(57,4)]),(3,[(1,1),(3,8),(5,4),(7,3),(9,1)]),(43,[(1,1),(15,2),(29,4),(43,8),(57,2)]),(43,[(1,1),(15,1),(29,4),(43,8),(57,3)]),(25,[(1,1),(25,8),(27,4),(51,2),(53,2)]),(25,[(1,1),(25,8),(27,3),(51,3),(53,2)]),(25,[(1,1),(25,8),(27,2),(51,4),(53,2)]),(37,[(1,1),(17,2),(19,1),(37,8),(55,5)]),(3,[(1,1),(3,8),(5,2),(7,4),(9,2)]),(3,[(1,2),(3,8),(5,2),(7,3),(9,2)]),(43,[(1,2),(15,2),(29,2),(43,8),(57,3)]),(37,[(1,1),(17,2),(19,2),(37,8),(55,4)]),(3,[(1,1),(3,8),(5,3),(7,3),(9,2)]),(3,[(1,2),(3,8),(5,3),(7,2),(9,2)]),(37,[(1,1),(17,2),(19,3),(37,8),(55,3)]),(3,[(1,1),(3,8),(5,4),(7,2),(9,2)]),(37,[(1,1),(17,2),(19,4),(37,8),(55,2)])]
theorem midExcOK111 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp111.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp111 [(.triple 1 20 21 22),(.four 20 0 1),(.four 22 0 1)] midExcPolys111 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys111 [1600,1620,1780,1800,1820,1840,1860,1880,1900,1960,1980,2020,2120,2140,2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp112 : List Class := [0,1,20,21,23]
def midExcPolys112 : List (ℤ × Profile) := [(49,[(1,1),(19,4),(39,4),(49,4),(59,4)])]
theorem midExcOK112 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp112.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp112 [(.four 0 20 23),(.four 1 0 20),(.four 20 0 1),(.four 21 20 23),(.triple 23 0 1 20),(.twoPair 0 23 1 20)] midExcPolys112 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys112 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp113 : List Class := [0,1,20,22,23]
def midExcPolys113 : List (ℤ × Profile) := [(49,[(1,1),(19,4),(29,4),(39,4),(49,4)])]
theorem midExcOK113 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp113.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp113 [(.four 0 20 23),(.four 1 0 20),(.four 20 0 1),(.four 22 0 1),(.triple 23 0 1 20),(.twoPair 0 23 1 20)] midExcPolys113 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys113 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp114 : List Class := [0,1,21,22,23]
def midExcPolys114 : List (ℤ × Profile) := [(49,[(1,1),(19,2),(29,4),(49,6),(59,4)]),(43,[(1,1),(15,4),(27,1),(43,7),(57,4)]),(3,[(1,2),(3,7),(7,4),(9,2),(13,2)]),(49,[(1,1),(19,2),(29,4),(49,7),(59,3)]),(49,[(1,1),(19,2),(29,3),(49,7),(59,4)]),(43,[(1,1),(15,4),(27,2),(43,8),(57,2)]),(43,[(1,1),(15,4),(27,1),(43,8),(57,3)]),(43,[(1,1),(15,3),(27,1),(43,8),(57,4)]),(3,[(1,1),(3,8),(7,4),(9,2),(13,2)]),(3,[(1,2),(3,8),(7,3),(9,2),(13,2)]),(49,[(1,1),(19,2),(29,4),(49,8),(59,2)]),(49,[(1,1),(19,2),(29,3),(49,8),(59,3)]),(49,[(1,1),(19,2),(29,2),(49,8),(59,4)])]
theorem midExcOK114 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp114.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp114 [(.triple 1 21 22 23),(.four 21 22 23),(.four 22 0 1),(.triple 23 0 21 22),(.twoPair 21 23 0 22)] midExcPolys114 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys114 [1620,1820,1840,1920,2020]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp115 : List Class := [0,1,22,23,24]
def midExcPolys115 : List (ℤ × Profile) := [(47,[(1,2),(13,2),(33,4),(47,7),(61,2)]),(43,[(1,1),(15,2),(27,4),(43,8),(59,2)]),(37,[(1,1),(17,2),(21,2),(37,8),(53,4)]),(47,[(1,2),(13,2),(33,3),(47,8),(61,2)]),(47,[(1,1),(13,2),(33,4),(47,8),(61,2)])]
theorem midExcOK115 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp115.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp115 [(.triple 1 22 23 24),(.triple 22 0 23 24),(.four 23 0 1),(.triple 24 0 22 23)] midExcPolys115 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys115 [1740,1800,1900,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp116 : List Class := [0,1,23,24,25]
def midExcPolys116 : List (ℤ × Profile) := [(5,[(1,2),(5,7),(11,4),(15,2),(21,2)]),(43,[(1,1),(17,2),(27,2),(43,8),(59,4)]),(49,[(1,1),(19,2),(31,4),(49,8),(61,2)]),(5,[(1,2),(5,8),(11,3),(15,2),(21,2)]),(5,[(1,1),(5,8),(11,4),(15,2),(21,2)])]
theorem midExcOK116 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp116.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp116 [(.triple 1 23 24 25),(.triple 23 0 24 25),(.four 24 0 1),(.triple 25 0 23 24)] midExcPolys116 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys116 [1620,1900,1920,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp117 : List Class := [0,1,24,25,26]
def midExcPolys117 : List (ℤ × Profile) := [(29,[(1,2),(13,2),(29,7),(41,2),(57,4)]),(43,[(1,1),(17,4),(25,2),(43,8),(59,2)]),(47,[(1,1),(13,2),(35,4),(47,8),(59,2)]),(29,[(1,2),(13,2),(29,8),(41,2),(57,3)]),(29,[(1,1),(13,2),(29,8),(41,2),(57,4)])]
theorem midExcOK117 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp117.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp117 [(.triple 1 24 25 26),(.triple 24 0 25 26),(.four 25 0 1),(.triple 26 0 24 25)] midExcPolys117 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys117 [1740,1900,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp118 : List Class := [0,1,25,26,27]
def midExcPolys118 : List (ℤ × Profile) := [(5,[(1,2),(5,7),(9,4),(15,2),(19,2)]),(43,[(1,1),(17,2),(25,4),(43,8),(61,2)]),(5,[(1,1),(5,8),(9,4),(15,2),(19,2)]),(5,[(1,2),(5,8),(9,3),(15,2),(19,2)]),(7,[(1,1),(7,8),(13,4),(21,2),(27,2)])]
theorem midExcOK118 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp118.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp118 [(.triple 1 25 26 27),(.triple 25 0 26 27),(.four 26 0 1),(.triple 27 0 25 26)] midExcPolys118 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys118 [1620,1640,1900,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp119 : List Class := [0,1,26,27,28]
def midExcPolys119 : List (ℤ × Profile) := [(9,[(1,2),(9,7),(17,4),(27,2),(35,2)]),(43,[(1,1),(19,2),(25,2),(43,8),(61,4)]),(29,[(1,1),(11,2),(29,8),(41,2),(59,4)]),(9,[(1,2),(9,8),(17,3),(27,2),(35,2)]),(9,[(1,1),(9,8),(17,4),(27,2),(35,2)])]
theorem midExcOK119 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp119.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp119 [(.triple 1 26 27 28),(.triple 26 0 27 28),(.four 27 0 1),(.triple 28 0 26 27)] midExcPolys119 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys119 [1660,1680,1920,2060]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp120 : List Class := [0,1,27,28,29]
def midExcPolys120 : List (ℤ × Profile) := [(7,[(1,2),(7,7),(15,4),(21,2),(29,2)]),(43,[(1,1),(19,4),(23,2),(43,8),(61,2)]),(7,[(1,1),(7,8),(15,4),(21,2),(29,2)]),(7,[(1,2),(7,8),(15,3),(21,2),(29,2)]),(13,[(1,1),(13,8),(27,4),(39,2),(53,2)])]
theorem midExcOK120 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp120.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp120 [(.triple 1 27 28 29),(.triple 27 0 28 29),(.four 28 0 1),(.triple 29 0 27 28)] midExcPolys120 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys120 [1640,1780,1920,2040]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp121 : List Class := [0,1,28,29,30]
def midExcPolys121 : List (ℤ × Profile) := [(9,[(1,2),(9,7),(19,4),(27,2),(37,2)]),(43,[(1,1),(19,2),(23,4),(43,8),(63,2)]),(9,[(1,1),(9,8),(19,4),(27,2),(37,2)]),(9,[(1,2),(9,8),(19,3),(27,2),(37,2)]),(21,[(1,1),(21,8),(41,4),(45,2),(63,2)])]
theorem midExcOK121 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp121.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp121 [(.triple 1 28 29 30),(.triple 28 0 29 30),(.four 29 0 1),(.triple 30 0 28 29)] midExcPolys121 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys121 [1660,1920,1940,2060]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp122 : List Class := [0,1,28,30,31]
def midExcPolys122 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(27,4),(37,4),(55,4)])]
theorem midExcOK122 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp122.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp122 [(.four 0 28 31),(.four 1 0 28),(.triple 28 0 1 31),(.four 30 0 1),(.four 31 0 28),(.twoPair 0 28 1 31)] midExcPolys122 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys122 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp123 : List Class := [0,1,29,30,31]
def midExcPolys123 : List (ℤ × Profile) := [(13,[(1,2),(13,4),(25,4),(39,3),(51,4)]),(13,[(1,1),(13,4),(25,4),(39,4),(51,4)]),(13,[(1,2),(13,4),(25,3),(39,4),(51,4)]),(13,[(1,2),(13,4),(25,4),(39,4),(51,3)]),(13,[(1,2),(13,5),(25,4),(39,2),(51,4)]),(13,[(1,1),(13,5),(25,4),(39,3),(51,4)]),(13,[(1,2),(13,5),(25,3),(39,3),(51,4)]),(13,[(1,2),(13,5),(25,4),(39,3),(51,3)]),(13,[(1,1),(13,5),(25,3),(39,4),(51,4)]),(13,[(1,1),(13,5),(25,4),(39,4),(51,3)]),(13,[(1,2),(13,5),(25,2),(39,4),(51,4)]),(13,[(1,2),(13,5),(25,3),(39,4),(51,3)]),(63,[(1,2),(3,4),(5,2),(61,4),(63,5)]),(43,[(1,1),(21,4),(23,2),(43,6),(63,4)]),(13,[(1,1),(13,6),(25,4),(39,2),(51,4)]),(13,[(1,2),(13,6),(25,3),(39,2),(51,4)]),(13,[(1,2),(13,6),(25,4),(39,2),(51,3)]),(13,[(1,1),(13,6),(25,3),(39,3),(51,4)]),(13,[(1,1),(13,6),(25,4),(39,3),(51,3)]),(13,[(1,2),(13,6),(25,2),(39,3),(51,4)]),(13,[(1,2),(13,6),(25,3),(39,3),(51,3)]),(63,[(1,2),(3,4),(5,2),(61,3),(63,6)]),(13,[(1,1),(13,6),(25,2),(39,4),(51,4)]),(13,[(1,1),(13,6),(25,3),(39,4),(51,3)]),(13,[(1,1),(13,6),(25,4),(39,4),(51,2)]),(21,[(1,1),(21,6),(41,2),(43,4),(63,4)]),(13,[(1,2),(13,6),(25,2),(39,4),(51,3)]),(63,[(1,2),(3,3),(5,2),(61,4),(63,6)]),(63,[(1,1),(3,4),(5,2),(61,4),(63,6)]),(13,[(1,1),(13,7),(25,4),(39,1),(51,4)]),(43,[(1,1),(21,4),(23,2),(43,7),(63,3)]),(43,[(1,1),(21,3),(23,2),(43,7),(63,4)]),(13,[(1,1),(13,7),(25,3),(39,2),(51,4)]),(13,[(1,1),(13,7),(25,4),(39,2),(51,3)]),(13,[(1,2),(13,7),(25,2),(39,2),(51,4)]),(13,[(1,2),(13,7),(25,3),(39,2),(51,3)]),(63,[(1,2),(3,4),(5,2),(61,2),(63,7)]),(13,[(1,1),(13,7),(25,2),(39,3),(51,4)]),(13,[(1,1),(13,7),(25,3),(39,3),(51,3)]),(13,[(1,1),(13,7),(25,4),(39,3),(51,2)]),(21,[(1,1),(21,7),(41,2),(43,4),(63,3)]),(13,[(1,2),(13,7),(25,2),(39,3),(51,3)]),(63,[(1,2),(3,3),(5,2),(61,3),(63,7)]),(63,[(1,1),(3,4),(5,2),(61,3),(63,7)]),(13,[(1,1),(13,7),(25,1),(39,4),(51,4)]),(13,[(1,1),(13,7),(25,2),(39,4),(51,3)]),(13,[(1,1),(13,7),(25,3),(39,4),(51,2)]),(63,[(1,1),(3,4),(5,1),(61,4),(63,7)]),(21,[(1,1),(21,7),(41,2),(43,3),(63,4)]),(63,[(1,2),(3,2),(5,2),(61,4),(63,7)]),(63,[(1,1),(3,3),(5,2),(61,4),(63,7)]),(13,[(1,1),(13,8),(25,3),(39,1),(51,4)]),(13,[(1,1),(13,8),(25,4),(39,1),(51,3)]),(43,[(1,1),(21,4),(23,2),(43,8),(63,2)]),(43,[(1,1),(21,3),(23,2),(43,8),(63,3)]),(43,[(1,1),(21,2),(23,2),(43,8),(63,4)]),(13,[(1,1),(13,8),(25,2),(39,2),(51,4)]),(13,[(1,1),(13,8),(25,3),(39,2),(51,3)]),(13,[(1,1),(13,8),(25,4),(39,2),(51,2)]),(21,[(1,1),(21,8),(41,2),(43,4),(63,2)]),(13,[(1,2),(13,8),(25,2),(39,2),(51,3)]),(63,[(1,2),(3,3),(5,2),(61,2),(63,8)]),(63,[(1,1),(3,4),(5,2),(61,2),(63,8)]),(13,[(1,1),(13,8),(25,1),(39,3),(51,4)]),(13,[(1,1),(13,8),(25,2),(39,3),(51,3)]),(13,[(1,1),(13,8),(25,3),(39,3),(51,2)]),(63,[(1,1),(3,4),(5,1),(61,3),(63,8)]),(21,[(1,1),(21,8),(41,2),(43,3),(63,3)]),(63,[(1,2),(3,2),(5,2),(61,3),(63,8)]),(63,[(1,1),(3,3),(5,2),(61,3),(63,8)]),(13,[(1,1),(13,8),(25,1),(39,4),(51,3)]),(13,[(1,1),(13,8),(25,2),(39,4),(51,2)]),(63,[(1,1),(3,3),(5,1),(61,4),(63,8)]),(21,[(1,1),(21,8),(41,2),(43,2),(63,4)]),(63,[(1,1),(3,2),(5,2),(61,4),(63,8)])]
theorem midExcOK123 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp123.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp123 [(.four 1 0 29),(.triple 29 0 30 31),(.four 30 0 1),(.four 31 0 29)] midExcPolys123 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys123 [1580,1600,1740,1760,1780,1940,1980,2000,2100,2120]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp124 : List Class := [0,2,3,4,5,6]
def midExcPolys124 : List (ℤ × Profile) := [(59,[(1,1),(9,2),(19,2),(29,4),(39,4),(59,4)])]
theorem midExcOK124 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp124.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp124 [(.triple 4 0 2 3),(.triple 5 0 2 4),(.triple 6 0 2 5),(.twoPair 2 6 4 5)] midExcPolys124 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys124 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp125 : List Class := [0,2,3,5,7]
def midExcPolys125 : List (ℤ × Profile) := [(17,[(1,1),(9,4),(17,4),(43,4),(59,4)])]
theorem midExcOK125 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp125.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp125 [(.four 0 2 5),(.four 2 0 3),(.four 3 0 2),(.four 5 0 2),(.triple 7 0 2 3),(.twoPair 0 7 3 5)] midExcPolys125 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys125 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp126 : List Class := [0,2,3,29,30,31]
def midExcPolys126 : List (ℤ × Profile) := [(55,[(1,1),(9,4),(19,2),(27,4),(45,2),(55,4)])]
theorem midExcOK126 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp126.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp126 [(.triple 2 0 3 29),(.triple 3 0 2 29),(.triple 29 0 2 3),(.twoPair 31 3 0 30)] midExcPolys126 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys126 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp127 : List Class := [0,2,19,20,21,22,23]
def midExcPolys127 : List (ℤ × Profile) := [(1,[(1,4),(5,1),(39,1),(41,4),(43,4),(45,2),(47,1)])]
theorem midExcOK127 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp127.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp127 [(.triple 2 0 19 20),(.triple 19 0 2 20),(.triple 22 0 2 23),(.triple 23 0 2 22),(.twoPair 20 2 0 19),(.twoPair 21 23 0 22),(.twoPair 20 19 2 23),(.twoPair 21 2 0 22)] midExcPolys127 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys127 [2460]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp128 : List Class := [0,2,19,20,21,22]
def midExcPolys128 : List (ℤ × Profile) := [(51,[(1,1),(9,4),(17,4),(43,3),(51,4),(59,1)]),(51,[(1,1),(9,4),(17,3),(43,4),(51,4),(59,1)]),(51,[(1,1),(9,3),(17,4),(43,4),(51,4),(59,1)]),(51,[(1,1),(9,4),(17,4),(43,2),(51,4),(59,2)]),(51,[(1,1),(9,4),(17,3),(43,3),(51,4),(59,2)]),(51,[(1,1),(9,3),(17,4),(43,3),(51,4),(59,2)]),(51,[(1,1),(9,4),(17,2),(43,4),(51,4),(59,2)]),(51,[(1,1),(9,3),(17,3),(43,4),(51,4),(59,2)]),(51,[(1,1),(9,2),(17,4),(43,4),(51,4),(59,2)])]
theorem midExcOK128 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp128.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp128 [(.triple 2 0 19 20),(.triple 19 0 2 20),(.twoPair 20 2 0 19),(.twoPair 21 2 0 22)] midExcPolys128 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys128 [2180,2200,2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp129 : List Class := [0,2,19,21,22]
def midExcPolys129 : List (ℤ × Profile) := [(51,[(1,1),(9,4),(17,4),(51,4),(59,4)])]
theorem midExcOK129 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp129.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp129 [(.four 0 2 19),(.triple 2 0 21 22),(.four 19 0 2),(.four 21 2 22),(.four 22 0 2),(.twoPair 21 2 0 22)] midExcPolys129 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys129 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp130 : List Class := [0,2,20,21,22]
def midExcPolys130 : List (ℤ × Profile) := [(51,[(1,1),(9,4),(17,4),(43,4),(51,4)])]
theorem midExcOK130 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp130.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp130 [(.four 0 2 20),(.triple 2 0 20 21),(.four 20 0 21),(.four 21 2 20),(.four 22 0 2),(.twoPair 20 2 0 21)] midExcPolys130 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys130 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp131 : List Class := [0,2,28,30,31]
def midExcPolys131 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(37,4),(45,4),(55,4)])]
theorem midExcOK131 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp131.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp131 [(.four 0 2 28),(.four 2 0 28),(.triple 28 0 30 31),(.four 30 0 28),(.four 31 0 28),(.twoPair 31 28 0 30)] midExcPolys131 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys131 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp132 : List Class := [0,5,6,11,17]
def midExcPolys132 : List (ℤ × Profile) := [(59,[(1,1),(9,4),(17,4),(51,4),(59,4)])]
theorem midExcOK132 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp132.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp132 [(.four 0 5 11),(.four 5 0 6),(.triple 6 0 5 17),(.four 11 0 5),(.four 17 5 6),(.twoPair 17 6 0 5)] midExcPolys132 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys132 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp133 : List Class := [0,5,6,17,23]
def midExcPolys133 : List (ℤ × Profile) := [(59,[(1,1),(9,4),(17,4),(43,4),(59,4)])]
theorem midExcOK133 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp133.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp133 [(.four 0 5 17),(.four 5 0 6),(.triple 6 0 5 17),(.four 17 0 23),(.four 23 0 5),(.twoPair 17 6 0 5)] midExcPolys133 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys133 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp134 : List Class := [0,5,23,28,29]
def midExcPolys134 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(19,4),(29,4),(39,4)])]
theorem midExcOK134 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp134.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp134 [(.four 0 5 23),(.four 5 0 23),(.four 23 0 5),(.triple 28 0 23 29),(.four 29 0 23),(.twoPair 23 28 0 29)] midExcPolys134 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys134 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp135 : List Class := [0,6,7,13,14,20,21]
def midExcPolys135 : List (ℤ × Profile) := [(1,[(1,4),(13,1),(15,2),(27,1),(29,4),(41,1),(43,4)]),(1,[(1,4),(13,2),(15,2),(27,1),(29,2),(41,2),(43,4)])]
theorem midExcOK135 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp135.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp135 [(.triple 6 0 7 21),(.triple 7 0 6 20),(.triple 13 0 6 14),(.triple 20 0 6 7),(.twoPair 14 6 13 20),(.twoPair 21 13 0 14),(.twoPair 14 20 0 7)] midExcPolys135 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys135 [2640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp136 : List Class := [0,6,7,13,14,21]
def midExcPolys136 : List (ℤ × Profile) := [(19,[(1,1),(9,1),(19,4),(29,3),(39,4),(49,4)]),(19,[(1,1),(9,1),(19,4),(29,4),(39,3),(49,4)]),(19,[(1,1),(9,1),(19,4),(29,4),(39,4),(49,3)]),(19,[(1,1),(9,2),(19,4),(29,2),(39,4),(49,4)]),(19,[(1,1),(9,2),(19,4),(29,3),(39,3),(49,4)]),(19,[(1,1),(9,2),(19,4),(29,3),(39,4),(49,3)]),(19,[(1,1),(9,2),(19,4),(29,4),(39,2),(49,4)]),(19,[(1,1),(9,2),(19,4),(29,4),(39,3),(49,3)]),(19,[(1,1),(9,2),(19,4),(29,4),(39,4),(49,2)])]
theorem midExcOK136 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp136.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp136 [(.triple 6 0 7 21),(.triple 13 0 6 14),(.twoPair 7 13 14 21),(.twoPair 14 13 0 6)] midExcPolys136 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys136 [2160,2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp137 : List Class := [0,6,7,13,14]
def midExcPolys137 : List (ℤ × Profile) := [(19,[(1,1),(9,4),(19,4),(29,4),(39,4)])]
theorem midExcOK137 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp137.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp137 [(.four 0 6 13),(.four 6 0 7),(.four 7 0 6),(.triple 13 0 6 14),(.four 14 0 7),(.twoPair 14 13 0 6)] midExcPolys137 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys137 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp138 : List Class := [0,6,7,14,20,21]
def midExcPolys138 : List (ℤ × Profile) := [(25,[(1,1),(9,2),(25,4),(43,4),(51,4),(59,2)])]
theorem midExcOK138 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp138.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp138 [(.triple 6 0 7 21),(.triple 7 0 6 20),(.triple 20 0 6 7),(.twoPair 14 20 0 7)] midExcPolys138 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys138 [2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp139 : List Class := [0,6,7,14,21]
def midExcPolys139 : List (ℤ × Profile) := [(59,[(1,1),(11,4),(23,4),(47,4),(59,4)]),(59,[(1,2),(11,3),(23,4),(47,4),(59,4)]),(59,[(1,2),(11,4),(23,4),(47,3),(59,4)]),(59,[(1,2),(11,4),(23,3),(47,4),(59,4)])]
theorem midExcOK139 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp139.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp139 [(.four 0 6 14),(.triple 6 0 7 21),(.four 7 0 6),(.four 14 0 7),(.four 21 6 7)] midExcPolys139 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys139 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp140 : List Class := [0,6,7,20,21,27,28]
def midExcPolys140 : List (ℤ × Profile) := [(1,[(1,4),(13,1),(15,2),(41,1),(43,4),(55,1),(57,4)])]
theorem midExcOK140 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp140.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp140 [(.triple 6 0 7 21),(.triple 7 0 6 20),(.triple 20 0 6 7),(.triple 27 0 6 7),(.twoPair 0 6 20 28),(.twoPair 0 27 7 21),(.twoPair 28 20 0 21)] midExcPolys140 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys140 [2620]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp141 : List Class := [0,6,7,21,27,28]
def midExcPolys141 : List (ℤ × Profile) := [(7,[(1,1),(7,4),(15,4),(23,2),(37,2),(45,4)])]
theorem midExcOK141 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp141.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp141 [(.triple 6 0 7 21),(.triple 7 0 6 27),(.triple 27 0 6 7),(.twoPair 0 27 7 21)] midExcPolys141 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys141 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp142 : List Class := [0,6,7,21,28]
def midExcPolys142 : List (ℤ × Profile) := [(59,[(1,1),(11,4),(23,4),(35,4),(59,4)]),(59,[(1,2),(11,3),(23,4),(35,4),(59,4)]),(59,[(1,2),(11,4),(23,3),(35,4),(59,4)]),(59,[(1,2),(11,4),(23,4),(35,3),(59,4)])]
theorem midExcOK142 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp142.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp142 [(.four 0 6 21),(.triple 6 0 7 21),(.four 7 0 6),(.four 21 6 7)] midExcPolys142 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys142 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp143 : List Class := [0,6,12,18,19]
def midExcPolys143 : List (ℤ × Profile) := [(45,[(1,1),(27,4),(37,4),(45,4),(55,4)])]
theorem midExcOK143 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp143.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp143 [(.four 0 6 12),(.four 6 0 18),(.four 12 0 6),(.triple 18 0 6 19),(.four 19 0 6),(.twoPair 6 18 0 19)] midExcPolys143 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys143 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp144 : List Class := [0,6,13,14,21]
def midExcPolys144 : List (ℤ × Profile) := [(19,[(1,1),(9,4),(19,4),(39,4),(49,4)])]
theorem midExcOK144 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp144.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp144 [(.four 0 6 13),(.four 6 0 14),(.triple 13 0 6 14),(.four 14 0 13),(.four 21 6 13),(.twoPair 14 13 0 6)] midExcPolys144 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys144 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp145 : List Class := [0,6,18,19,25]
def midExcPolys145 : List (ℤ × Profile) := [(45,[(1,1),(9,4),(37,4),(45,4),(55,4)])]
theorem midExcOK145 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp145.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp145 [(.four 0 6 18),(.four 6 0 18),(.triple 18 0 6 19),(.four 19 0 6),(.four 25 0 6),(.twoPair 6 18 0 19)] midExcPolys145 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys145 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp146 : List Class := [0,7,13,14,21]
def midExcPolys146 : List (ℤ × Profile) := [(19,[(1,1),(19,4),(29,4),(39,4),(49,4)])]
theorem midExcOK146 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp146.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp146 [(.four 0 7 13),(.four 7 0 13),(.triple 13 0 7 14),(.four 14 0 7),(.four 21 13 14),(.twoPair 7 13 14 21)] midExcPolys146 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys146 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp147 : List Class := [0,7,14,20,21]
def midExcPolys147 : List (ℤ × Profile) := [(25,[(1,1),(9,4),(25,4),(43,4),(51,4)])]
theorem midExcOK147 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp147.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp147 [(.four 0 7 14),(.four 7 0 20),(.four 14 0 7),(.triple 20 0 7 14),(.four 21 7 20),(.twoPair 7 20 0 21)] midExcPolys147 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys147 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp148 : List Class := [0,7,20,21,27,28]
def midExcPolys148 : List (ℤ × Profile) := [(7,[(1,1),(7,4),(15,4),(23,3),(31,1),(45,4)]),(7,[(1,1),(7,4),(15,4),(23,4),(31,1),(45,3)]),(7,[(1,1),(7,4),(15,3),(23,4),(31,1),(45,4)])]
theorem midExcOK148 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp148.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp148 [(.triple 20 0 7 21),(.triple 27 0 7 21),(.twoPair 0 27 7 21),(.twoPair 7 20 0 21),(.twoPair 28 20 0 21)] midExcPolys148 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys148 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp149 : List Class := [0,7,20,21,28]
def midExcPolys149 : List (ℤ × Profile) := [(25,[(1,1),(9,4),(17,4),(25,4),(51,4)])]
theorem midExcOK149 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp149.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp149 [(.four 0 7 20),(.four 7 0 20),(.triple 20 0 7 21),(.four 21 7 20),(.four 28 0 20),(.twoPair 7 20 0 21)] midExcPolys149 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys149 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp150 : List Class := [0,7,21,27,28]
def midExcPolys150 : List (ℤ × Profile) := [(7,[(1,1),(7,4),(15,4),(23,4),(45,4)])]
theorem midExcOK150 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp150.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp150 [(.four 0 7 21),(.four 7 0 21),(.four 21 7 27),(.triple 27 0 7 21),(.four 28 0 27),(.twoPair 0 27 7 21)] midExcPolys150 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys150 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp151 : List Class := [0,8,9,17,18,26,27]
def midExcPolys151 : List (ℤ × Profile) := [(1,[(1,3),(17,2),(19,3),(35,2),(37,3),(53,1),(55,3)]),(1,[(1,4),(17,1),(19,1),(35,2),(37,4),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,2),(35,1),(37,4),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,2),(35,2),(37,3),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,2),(35,2),(37,4),(53,1),(55,3)]),(1,[(1,4),(17,1),(19,3),(35,1),(37,3),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,3),(35,1),(37,4),(53,1),(55,3)]),(1,[(1,4),(17,1),(19,3),(35,2),(37,2),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,3),(35,2),(37,3),(53,1),(55,3)]),(1,[(1,4),(17,1),(19,3),(35,2),(37,4),(53,1),(55,2)]),(1,[(1,4),(17,1),(19,4),(35,1),(37,2),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,4),(35,1),(37,3),(53,1),(55,3)]),(1,[(1,4),(17,1),(19,4),(35,1),(37,4),(53,1),(55,2)]),(1,[(1,4),(17,1),(19,4),(35,2),(37,1),(53,1),(55,4)]),(1,[(1,4),(17,1),(19,4),(35,2),(37,2),(53,1),(55,3)]),(1,[(1,4),(17,1),(19,4),(35,2),(37,3),(53,1),(55,2)]),(1,[(1,4),(17,1),(19,4),(35,2),(37,4),(53,1),(55,1)]),(1,[(1,4),(17,2),(19,1),(35,1),(37,4),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,1),(35,2),(37,3),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,1),(35,2),(37,4),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,2),(35,1),(37,3),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,2),(35,1),(37,4),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,2),(35,2),(37,2),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,2),(35,2),(37,3),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,2),(35,2),(37,4),(53,1),(55,2)]),(1,[(1,4),(17,2),(19,3),(35,1),(37,2),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,3),(35,1),(37,3),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,3),(35,1),(37,4),(53,1),(55,2)]),(1,[(1,4),(17,2),(19,3),(35,2),(37,1),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,3),(35,2),(37,2),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,3),(35,2),(37,3),(53,1),(55,2)]),(1,[(1,4),(17,2),(19,3),(35,2),(37,4),(53,1),(55,1)]),(1,[(1,4),(17,2),(19,4),(35,1),(37,1),(53,1),(55,4)]),(1,[(1,4),(17,2),(19,4),(35,1),(37,2),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,4),(35,1),(37,3),(53,1),(55,2)]),(1,[(1,4),(17,2),(19,4),(35,1),(37,4),(53,1),(55,1)]),(1,[(1,4),(17,2),(19,4),(35,2),(37,1),(53,1),(55,3)]),(1,[(1,4),(17,2),(19,4),(35,2),(37,2),(53,1),(55,2)]),(1,[(1,4),(17,2),(19,4),(35,2),(37,3),(53,1),(55,1)])]
theorem midExcOK151 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp151.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp151 [(.triple 8 0 9 27),(.triple 17 0 8 18),(.triple 26 0 8 9),(.twoPair 0 26 9 18)] midExcPolys151 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys151 [2520,2540,2560]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp152 : List Class := [0,8,9,17,18,26]
def midExcPolys152 : List (ℤ × Profile) := [(29,[(1,1),(9,2),(19,2),(29,4),(39,4),(49,4)]),(29,[(1,1),(9,2),(19,3),(29,4),(39,3),(49,4)]),(29,[(1,1),(9,1),(19,3),(29,4),(39,4),(49,4)]),(29,[(1,1),(9,2),(19,3),(29,4),(39,4),(49,3)]),(29,[(1,1),(9,2),(19,4),(29,4),(39,2),(49,4)]),(29,[(1,1),(9,1),(19,4),(29,4),(39,3),(49,4)]),(29,[(1,1),(9,2),(19,4),(29,4),(39,3),(49,3)]),(29,[(1,1),(9,1),(19,4),(29,4),(39,4),(49,3)]),(29,[(1,1),(9,2),(19,4),(29,4),(39,4),(49,2)])]
theorem midExcOK152 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp152.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp152 [(.triple 17 0 8 18),(.triple 26 0 8 9),(.twoPair 0 26 9 18)] midExcPolys152 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys152 [2160,2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp153 : List Class := [0,8,9,17,18,27]
def midExcPolys153 : List (ℤ × Profile) := [(15,[(1,1),(13,2),(15,4),(29,2),(43,4),(57,4)]),(11,[(1,1),(11,4),(23,4),(35,4),(47,3),(59,1)]),(15,[(1,1),(13,2),(15,4),(29,3),(43,3),(57,4)]),(15,[(1,1),(13,2),(15,4),(29,3),(43,4),(57,3)]),(11,[(1,1),(11,4),(23,3),(35,4),(47,4),(59,1)]),(11,[(1,1),(11,4),(23,4),(35,3),(47,4),(59,1)]),(15,[(1,1),(13,2),(15,4),(29,4),(43,2),(57,4)]),(15,[(1,1),(13,2),(15,4),(29,4),(43,3),(57,3)]),(15,[(1,1),(13,2),(15,4),(29,4),(43,4),(57,2)]),(27,[(1,1),(25,4),(27,4),(49,2),(51,4),(53,2)]),(11,[(1,1),(11,4),(23,4),(35,4),(47,2),(59,2)]),(11,[(1,2),(11,4),(23,3),(35,4),(47,2),(59,2)]),(11,[(1,2),(11,4),(23,4),(35,3),(47,2),(59,2)]),(11,[(1,1),(11,4),(23,3),(35,4),(47,3),(59,2)]),(11,[(1,1),(11,4),(23,4),(35,3),(47,3),(59,2)]),(45,[(1,2),(3,2),(39,2),(41,3),(43,4),(45,4)]),(11,[(1,2),(11,4),(23,3),(35,3),(47,3),(59,2)]),(7,[(1,2),(3,4),(5,3),(7,4),(9,2),(11,2)]),(11,[(1,1),(11,4),(23,2),(35,4),(47,4),(59,2)]),(11,[(1,1),(11,4),(23,3),(35,3),(47,4),(59,2)]),(11,[(1,1),(11,4),(23,4),(35,2),(47,4),(59,2)]),(45,[(1,1),(3,2),(39,2),(41,4),(43,4),(45,4)]),(45,[(1,2),(3,2),(39,2),(41,4),(43,3),(45,4)]),(7,[(1,2),(3,3),(5,4),(7,4),(9,2),(11,2)]),(7,[(1,1),(3,4),(5,4),(7,4),(9,2),(11,2)])]
theorem midExcOK153 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp153.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp153 [(.triple 8 0 9 27),(.triple 17 0 8 18)] midExcPolys153 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys153 [2160,2260,2280,2320]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp154 : List Class := [0,8,9,17,18]
def midExcPolys154 : List (ℤ × Profile) := [(11,[(1,2),(11,4),(23,4),(47,4),(59,3)]),(11,[(1,2),(11,4),(23,4),(47,3),(59,4)]),(11,[(1,1),(11,4),(23,4),(47,4),(59,4)]),(11,[(1,2),(11,4),(23,3),(47,4),(59,4)])]
theorem midExcOK154 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp154.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp154 [(.four 0 8 17),(.four 8 0 9),(.four 9 0 8),(.triple 17 0 8 18),(.four 18 0 17)] midExcPolys154 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys154 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp155 : List Class := [0,8,9,17,26,27]
def midExcPolys155 : List (ℤ × Profile) := [(29,[(1,1),(9,2),(19,2),(29,4),(39,4),(59,4)])]
theorem midExcOK155 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp155.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp155 [(.triple 8 0 9 27),(.triple 17 0 8 27),(.triple 26 0 8 9),(.twoPair 9 26 8 17)] midExcPolys155 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys155 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp156 : List Class := [0,8,9,17,26]
def midExcPolys156 : List (ℤ × Profile) := [(29,[(1,1),(9,4),(19,4),(29,4),(39,4)])]
theorem midExcOK156 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp156.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp156 [(.four 0 8 17),(.four 8 0 9),(.four 9 0 8),(.four 17 0 8),(.triple 26 0 8 9),(.twoPair 9 26 8 17)] midExcPolys156 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys156 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp157 : List Class := [0,8,9,18,19,27,28]
def midExcPolys157 : List (ℤ × Profile) := [(1,[(1,4),(17,1),(19,4),(37,2),(39,1),(55,4),(57,1)])]
theorem midExcOK157 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp157.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp157 [(.triple 8 0 9 19),(.triple 18 0 9 19),(.triple 19 0 8 9),(.triple 28 0 8 9),(.twoPair 0 19 9 27),(.twoPair 0 28 8 18),(.twoPair 9 8 19 28)] midExcPolys157 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys157 [2560]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp158 : List Class := [0,8,9,18,19,27]
def midExcPolys158 : List (ℤ × Profile) := [(23,[(1,1),(7,2),(15,4),(23,4),(45,2),(53,4)])]
theorem midExcOK158 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp158.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp158 [(.triple 8 0 9 19),(.triple 18 0 9 19),(.triple 19 0 8 9),(.twoPair 0 19 9 27)] midExcPolys158 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys158 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp159 : List Class := [0,8,9,18,26,27]
def midExcPolys159 : List (ℤ × Profile) := [(15,[(1,1),(15,4),(27,1),(29,3),(43,4),(57,4)]),(15,[(1,1),(15,4),(27,1),(29,4),(43,3),(57,4)]),(15,[(1,1),(15,4),(27,1),(29,4),(43,4),(57,3)]),(29,[(1,1),(19,2),(29,4),(39,2),(49,4),(59,4)]),(29,[(1,1),(19,2),(29,4),(39,3),(49,3),(59,4)]),(29,[(1,1),(19,2),(29,4),(39,3),(49,4),(59,3)]),(29,[(1,1),(19,2),(29,4),(39,4),(49,2),(59,4)]),(29,[(1,1),(19,2),(29,4),(39,4),(49,3),(59,3)]),(29,[(1,1),(19,2),(29,4),(39,4),(49,4),(59,2)])]
theorem midExcOK159 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp159.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp159 [(.triple 8 0 9 27),(.triple 26 0 8 9),(.twoPair 0 26 9 18)] midExcPolys159 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys159 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp160 : List Class := [0,8,9,18,26]
def midExcPolys160 : List (ℤ × Profile) := [(29,[(1,1),(19,4),(29,4),(39,4),(49,4)])]
theorem midExcOK160 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp160.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp160 [(.four 0 8 18),(.four 8 0 9),(.four 9 0 8),(.four 18 9 26),(.triple 26 0 8 9),(.twoPair 0 26 9 18)] midExcPolys160 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys160 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp161 : List Class := [0,8,9,18,27,28]
def midExcPolys161 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(17,4),(25,1),(43,3),(51,4)]),(9,[(1,1),(9,4),(17,4),(25,1),(43,4),(51,3)]),(9,[(1,1),(9,4),(17,3),(25,1),(43,4),(51,4)]),(9,[(1,1),(9,4),(17,4),(25,2),(43,2),(51,4)]),(9,[(1,1),(9,4),(17,4),(25,2),(43,3),(51,3)]),(9,[(1,1),(9,4),(17,3),(25,2),(43,3),(51,4)]),(9,[(1,1),(9,4),(17,4),(25,2),(43,4),(51,2)]),(9,[(1,1),(9,4),(17,3),(25,2),(43,4),(51,3)]),(9,[(1,1),(9,4),(17,2),(25,2),(43,4),(51,4)])]
theorem midExcOK161 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp161.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp161 [(.triple 8 0 9 27),(.triple 28 0 8 9),(.twoPair 0 28 8 18)] midExcPolys161 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys161 [2220]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp162 : List Class := [0,8,9,18,27]
def midExcPolys162 : List (ℤ × Profile) := [(15,[(1,1),(15,4),(29,4),(43,4),(57,4)]),(15,[(1,2),(15,4),(29,3),(43,4),(57,4)]),(15,[(1,2),(15,4),(29,4),(43,3),(57,4)]),(15,[(1,2),(15,4),(29,4),(43,4),(57,3)])]
theorem midExcOK162 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp162.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp162 [(.four 0 8 18),(.triple 8 0 9 27),(.four 9 0 8)] midExcPolys162 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys162 [1880,2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp163 : List Class := [0,8,9,18,28]
def midExcPolys163 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(25,4),(43,4),(51,4)])]
theorem midExcOK163 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp163.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp163 [(.four 0 8 18),(.four 8 0 9),(.four 9 0 8),(.four 18 0 28),(.triple 28 0 8 9),(.twoPair 0 28 8 18)] midExcPolys163 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys163 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp164 : List Class := [0,8,17,18,26,27]
def midExcPolys164 : List (ℤ × Profile) := [(29,[(1,1),(9,2),(19,2),(29,4),(49,4),(59,4)])]
theorem midExcOK164 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp164.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp164 [(.triple 8 0 26 27),(.triple 17 0 8 18),(.triple 26 0 8 27),(.twoPair 27 26 0 18)] midExcPolys164 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys164 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp165 : List Class := [0,8,17,18,27]
def midExcPolys165 : List (ℤ × Profile) := [(11,[(1,2),(11,4),(23,4),(35,4),(59,3)]),(11,[(1,1),(11,4),(23,4),(35,4),(59,4)]),(11,[(1,2),(11,4),(23,3),(35,4),(59,4)]),(11,[(1,2),(11,4),(23,4),(35,3),(59,4)])]
theorem midExcOK165 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp165.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp165 [(.four 0 8 17),(.four 8 0 18),(.triple 17 0 8 18),(.four 18 0 17)] midExcPolys165 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys165 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp166 : List Class := [0,8,18,19,27,28]
def midExcPolys166 : List (ℤ × Profile) := [(23,[(1,1),(7,3),(15,4),(23,4),(31,1),(45,4)]),(23,[(1,1),(7,4),(15,4),(23,4),(31,1),(45,3)]),(23,[(1,1),(7,4),(15,3),(23,4),(31,1),(45,4)])]
theorem midExcOK166 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp166.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp166 [(.triple 19 0 8 18),(.triple 28 0 8 18),(.twoPair 0 28 8 18),(.twoPair 8 19 0 18),(.twoPair 18 19 0 8)] midExcPolys166 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys166 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp167 : List Class := [0,8,18,19,27]
def midExcPolys167 : List (ℤ × Profile) := [(23,[(1,1),(7,4),(15,4),(23,4),(45,4)])]
theorem midExcOK167 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp167.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp167 [(.four 0 8 18),(.four 8 0 18),(.four 18 0 19),(.triple 19 0 8 18),(.four 27 0 19),(.twoPair 8 19 0 18)] midExcPolys167 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys167 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp168 : List Class := [0,8,18,27,28]
def midExcPolys168 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(17,4),(25,4),(51,4)])]
theorem midExcOK168 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp168.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp168 [(.four 0 8 18),(.four 8 0 18),(.four 18 0 28),(.four 27 0 28),(.triple 28 0 8 18),(.twoPair 0 28 8 18)] midExcPolys168 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys168 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp169 : List Class := [0,9,10,11,20,21]
def midExcPolys169 : List (ℤ × Profile) := [(27,[(1,1),(9,4),(19,2),(27,4),(45,2),(55,4)])]
theorem midExcOK169 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp169.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp169 [(.triple 9 0 10 11),(.triple 11 0 9 10),(.triple 20 0 9 21),(.twoPair 21 9 0 10)] midExcPolys169 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys169 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp170 : List Class := [0,9,10,20,21,30,31]
def midExcPolys170 : List (ℤ × Profile) := [(1,[(1,4),(19,1),(21,4),(41,2),(43,4),(61,1),(63,1)])]
theorem midExcOK170 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp170.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp170 [(.triple 9 0 10 21),(.triple 20 0 9 21),(.triple 30 0 9 10),(.twoPair 0 9 20 31),(.twoPair 0 30 10 21),(.twoPair 10 31 0 30),(.twoPair 21 31 0 30)] midExcPolys170 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys170 [2420]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp171 : List Class := [0,9,10,20,21,31]
def midExcPolys171 : List (ℤ × Profile) := [(27,[(1,1),(9,4),(27,4),(37,4),(45,2),(55,2)]),(27,[(1,1),(9,4),(27,4),(37,4),(45,1),(55,3)]),(27,[(1,1),(9,3),(27,4),(37,4),(45,2),(55,3)]),(27,[(1,1),(9,4),(27,4),(37,3),(45,2),(55,3)]),(27,[(1,1),(9,3),(27,4),(37,4),(45,1),(55,4)]),(27,[(1,1),(9,4),(27,4),(37,3),(45,1),(55,4)]),(27,[(1,1),(9,2),(27,4),(37,4),(45,2),(55,4)]),(27,[(1,1),(9,3),(27,4),(37,3),(45,2),(55,4)]),(27,[(1,1),(9,4),(27,4),(37,2),(45,2),(55,4)])]
theorem midExcOK171 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp171.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp171 [(.triple 9 0 10 21),(.triple 20 0 9 21),(.twoPair 0 9 20 31)] midExcPolys171 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys171 [2200,2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp172 : List Class := [0,9,10,20,31]
def midExcPolys172 : List (ℤ × Profile) := [(27,[(1,1),(27,4),(37,4),(45,4),(55,4)])]
theorem midExcOK172 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp172.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp172 [(.four 0 9 20),(.triple 9 0 10 31),(.four 10 0 9),(.four 20 0 9),(.four 31 0 9),(.twoPair 0 9 20 31)] midExcPolys172 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys172 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp173 : List Class := [0,9,10,21,22,31]
def midExcPolys173 : List (ℤ × Profile) := [(37,[(1,1),(9,3),(27,4),(37,4),(55,4),(63,1)]),(27,[(1,1),(9,3),(27,4),(37,4),(55,4),(63,1)]),(37,[(1,1),(9,4),(27,3),(37,4),(55,4),(63,1)])]
theorem midExcOK173 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp173.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp173 [(.triple 9 0 10 21),(.triple 22 0 9 10),(.twoPair 10 9 0 22),(.twoPair 21 22 0 9),(.twoPair 10 22 0 9),(.twoPair 21 9 0 10)] midExcPolys173 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys173 [2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp174 : List Class := [0,9,10,21,31]
def midExcPolys174 : List (ℤ × Profile) := [(27,[(1,1),(9,4),(27,4),(37,4),(55,4)])]
theorem midExcOK174 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp174.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp174 [(.four 0 9 21),(.triple 9 0 10 21),(.four 10 0 9),(.four 21 9 10),(.four 31 0 9),(.twoPair 10 9 0 31)] midExcPolys174 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys174 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp175 : List Class := [0,9,17,18,26,27]
def midExcPolys175 : List (ℤ × Profile) := [(29,[(1,1),(9,2),(29,4),(39,2),(49,4),(59,4)]),(29,[(1,1),(9,1),(29,4),(39,3),(49,4),(59,4)]),(29,[(1,1),(9,2),(29,4),(39,3),(49,3),(59,4)]),(29,[(1,1),(9,2),(29,4),(39,3),(49,4),(59,3)]),(29,[(1,1),(9,1),(29,4),(39,4),(49,3),(59,4)]),(29,[(1,1),(9,1),(29,4),(39,4),(49,4),(59,3)]),(29,[(1,1),(9,2),(29,4),(39,4),(49,2),(59,4)]),(29,[(1,1),(9,2),(29,4),(39,4),(49,3),(59,3)]),(29,[(1,1),(9,2),(29,4),(39,4),(49,4),(59,2)])]
theorem midExcOK175 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp175.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp175 [(.triple 17 0 9 18),(.triple 26 0 9 18),(.twoPair 0 26 9 18)] midExcPolys175 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys175 [2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp176 : List Class := [0,9,17,18,27,28]
def midExcPolys176 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(17,4),(43,2),(51,4),(59,2)]),(9,[(1,1),(9,4),(17,4),(43,3),(51,4),(59,1)]),(9,[(1,1),(9,4),(17,4),(43,3),(51,3),(59,2)]),(9,[(1,1),(9,4),(17,3),(43,3),(51,4),(59,2)]),(9,[(1,1),(9,4),(17,4),(43,4),(51,3),(59,1)]),(9,[(1,1),(9,4),(17,3),(43,4),(51,4),(59,1)]),(9,[(1,1),(9,4),(17,4),(43,4),(51,2),(59,2)]),(9,[(1,1),(9,4),(17,3),(43,4),(51,3),(59,2)]),(9,[(1,1),(9,4),(17,2),(43,4),(51,4),(59,2)])]
theorem midExcOK176 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp176.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp176 [(.triple 17 0 9 18),(.triple 28 0 9 17),(.twoPair 9 28 0 17),(.twoPair 27 28 0 17)] midExcPolys176 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys176 [2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp177 : List Class := [0,9,17,18,27]
def midExcPolys177 : List (ℤ × Profile) := [(11,[(1,2),(11,4),(23,4),(35,4),(47,3)]),(11,[(1,1),(11,4),(23,4),(35,4),(47,4)]),(11,[(1,2),(11,4),(23,3),(35,4),(47,4)]),(11,[(1,2),(11,4),(23,4),(35,3),(47,4)])]
theorem midExcOK177 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp177.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp177 [(.four 0 9 17),(.four 9 0 17),(.triple 17 0 9 18),(.four 18 0 17),(.four 27 9 17)] midExcPolys177 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys177 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp178 : List Class := [0,9,17,27,28]
def midExcPolys178 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(17,4),(43,4),(59,4)])]
theorem midExcOK178 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp178.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp178 [(.four 0 9 17),(.four 9 0 17),(.four 17 0 9),(.four 27 0 28),(.triple 28 0 9 17),(.twoPair 9 28 0 17)] midExcPolys178 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys178 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp179 : List Class := [0,9,18,26,27]
def midExcPolys179 : List (ℤ × Profile) := [(29,[(1,1),(29,4),(39,4),(49,4),(59,4)])]
theorem midExcOK179 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp179.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp179 [(.four 0 9 18),(.four 9 0 27),(.four 18 9 26),(.triple 26 0 9 18),(.four 27 0 26),(.twoPair 0 26 9 18)] midExcPolys179 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys179 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp180 : List Class := [0,9,18,27,28]
def midExcPolys180 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(17,4),(43,4),(51,4)])]
theorem midExcOK180 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp180.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp180 [(.four 0 9 18),(.four 9 0 27),(.four 18 0 28),(.four 27 0 28),(.triple 28 0 9 27),(.twoPair 9 28 0 27)] midExcPolys180 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys180 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp181 : List Class := [0,10,11,20,21,31]
def midExcPolys181 : List (ℤ × Profile) := [(61,[(1,1),(3,4),(5,2),(59,2),(61,4),(63,4)]),(39,[(1,1),(13,4),(25,4),(39,4),(51,2),(63,2)]),(25,[(1,1),(13,2),(25,4),(39,4),(51,4),(63,2)]),(61,[(1,2),(3,4),(5,2),(59,2),(61,4),(63,3)]),(61,[(1,2),(3,3),(5,2),(59,2),(61,4),(63,4)]),(25,[(1,1),(13,3),(25,4),(39,4),(51,4),(63,1)]),(39,[(1,1),(13,3),(25,4),(39,4),(51,3),(63,2)]),(39,[(1,1),(13,4),(25,3),(39,4),(51,3),(63,2)]),(25,[(1,1),(13,3),(25,4),(39,4),(51,3),(63,2)]),(25,[(1,1),(13,3),(25,4),(39,3),(51,4),(63,2)]),(3,[(1,2),(3,4),(5,2),(59,2),(61,4),(63,3)]),(39,[(1,2),(13,3),(25,3),(39,4),(51,3),(63,2)]),(25,[(1,2),(13,3),(25,4),(39,2),(51,4),(63,2)]),(39,[(1,1),(13,3),(25,4),(39,4),(51,4),(63,1)]),(39,[(1,1),(13,4),(25,3),(39,4),(51,4),(63,1)]),(39,[(1,1),(13,2),(25,4),(39,4),(51,4),(63,2)]),(39,[(1,1),(13,3),(25,3),(39,4),(51,4),(63,2)]),(39,[(1,1),(13,4),(25,2),(39,4),(51,4),(63,2)]),(25,[(1,1),(13,4),(25,4),(39,4),(51,2),(63,2)]),(25,[(1,1),(13,4),(25,4),(39,3),(51,3),(63,2)]),(25,[(1,1),(13,4),(25,4),(39,2),(51,4),(63,2)]),(3,[(1,1),(3,4),(5,2),(59,2),(61,4),(63,4)]),(3,[(1,2),(3,4),(5,2),(59,2),(61,3),(63,4)]),(39,[(1,2),(13,3),(25,2),(39,4),(51,4),(63,2)]),(63,[(1,1),(21,4),(23,2),(41,2),(43,4),(63,4)])]
theorem midExcOK181 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp181.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp181 [(.triple 11 0 10 20),(.triple 20 0 10 11)] midExcPolys181 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys181 [2160,2280,2300,2320,2340]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp182 : List Class := [0,10,11,21,22,31]
def midExcPolys182 : List (ℤ × Profile) := [(37,[(1,1),(9,2),(27,4),(37,4),(45,2),(55,4)]),(37,[(1,1),(9,3),(27,4),(37,4),(45,1),(55,4)]),(37,[(1,1),(9,3),(27,4),(37,4),(45,2),(55,3)]),(37,[(1,1),(9,3),(27,3),(37,4),(45,2),(55,4)]),(37,[(1,1),(9,4),(27,4),(37,4),(45,1),(55,3)]),(37,[(1,1),(9,4),(27,3),(37,4),(45,1),(55,4)]),(37,[(1,1),(9,4),(27,4),(37,4),(45,2),(55,2)]),(37,[(1,1),(9,4),(27,3),(37,4),(45,2),(55,3)]),(37,[(1,1),(9,4),(27,2),(37,4),(45,2),(55,4)])]
theorem midExcOK182 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp182.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp182 [(.triple 11 0 10 31),(.triple 22 0 10 21),(.twoPair 10 22 21 31),(.twoPair 21 22 0 10)] midExcPolys182 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys182 [2200,2220,2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp183 : List Class := [0,10,11,21,22]
def midExcPolys183 : List (ℤ × Profile) := [(37,[(1,1),(9,4),(37,4),(45,4),(55,4)])]
theorem midExcOK183 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp183.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp183 [(.four 0 10 21),(.four 10 0 11),(.four 11 0 10),(.four 21 10 22),(.triple 22 0 10 21),(.twoPair 21 22 0 10)] midExcPolys183 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys183 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp184 : List Class := [0,10,11,21,31]
def midExcPolys184 : List (ℤ × Profile) := [(39,[(1,2),(13,4),(25,4),(39,4),(51,3)]),(39,[(1,1),(13,4),(25,4),(39,4),(51,4)]),(39,[(1,2),(13,3),(25,4),(39,4),(51,4)]),(39,[(1,2),(13,4),(25,3),(39,4),(51,4)])]
theorem midExcOK184 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp184.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp184 [(.four 0 10 21),(.four 10 0 11),(.triple 11 0 10 31),(.four 31 0 10)] midExcPolys184 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys184 [1740,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp185 : List Class := [0,10,20,21,31]
def midExcPolys185 : List (ℤ × Profile) := [(25,[(1,2),(13,3),(25,4),(39,4),(51,4)]),(25,[(1,1),(13,4),(25,4),(39,4),(51,4)]),(25,[(1,2),(13,4),(25,4),(39,4),(51,3)]),(25,[(1,2),(13,4),(25,4),(39,3),(51,4)])]
theorem midExcOK185 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp185.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp185 [(.four 0 10 20),(.triple 20 0 10 21),(.four 21 10 20),(.four 31 0 10)] midExcPolys185 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys185 [1740,2100]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp186 : List Class := [0,10,21,22,31]
def midExcPolys186 : List (ℤ × Profile) := [(37,[(1,1),(9,4),(27,4),(37,4),(55,4)])]
theorem midExcOK186 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp186.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp186 [(.four 0 10 21),(.four 10 21 22),(.four 21 10 22),(.triple 22 0 10 21),(.four 31 0 10),(.twoPair 10 22 21 31)] midExcPolys186 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys186 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp187 : List Class := [0,11,12,13,24,25,26]
def midExcPolys187 : List (ℤ × Profile) := [(1,[(1,3),(23,1),(25,3),(27,3),(49,2),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,1),(27,3),(49,2),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,1),(27,4),(49,1),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,1),(27,4),(49,2),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,1),(27,4),(49,2),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,2),(27,2),(49,2),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,2),(27,3),(49,1),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,2),(27,3),(49,2),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,2),(27,3),(49,2),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,2),(27,4),(49,1),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,2),(27,4),(49,1),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,2),(27,4),(49,2),(51,2),(53,2)]),(1,[(1,4),(23,1),(25,2),(27,4),(49,2),(51,3),(53,1)]),(1,[(1,4),(23,1),(25,3),(27,1),(49,2),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,2),(49,1),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,2),(49,2),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,2),(49,2),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,3),(27,3),(49,1),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,3),(49,1),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,3),(27,3),(49,2),(51,2),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,3),(49,2),(51,3),(53,1)]),(1,[(1,4),(23,1),(25,3),(27,4),(49,1),(51,2),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,4),(49,1),(51,3),(53,1)]),(1,[(1,4),(23,1),(25,3),(27,4),(49,2),(51,1),(53,2)]),(1,[(1,4),(23,1),(25,3),(27,4),(49,2),(51,2),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,1),(49,1),(51,4),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,1),(49,2),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,1),(49,2),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,2),(49,1),(51,3),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,2),(49,1),(51,4),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,2),(49,2),(51,2),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,2),(49,2),(51,3),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,3),(49,1),(51,2),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,3),(49,1),(51,3),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,3),(49,2),(51,1),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,3),(49,2),(51,2),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,4),(49,1),(51,1),(53,2)]),(1,[(1,4),(23,1),(25,4),(27,4),(49,1),(51,2),(53,1)]),(1,[(1,4),(23,1),(25,4),(27,4),(49,2),(51,1),(53,1)])]
theorem midExcOK187 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp187.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp187 [(.triple 11 0 12 13),(.triple 24 0 11 25),(.triple 26 0 13 25),(.twoPair 0 11 24 26)] midExcPolys187 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys187 [2560,2580,2600,2620]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp188 : List Class := [0,11,12,13,24,25]
def midExcPolys188 : List (ℤ × Profile) := [(39,[(1,1),(9,2),(29,4),(39,4),(49,2),(59,4)]),(39,[(1,1),(9,2),(29,3),(39,4),(49,3),(59,4)]),(39,[(1,1),(9,1),(29,4),(39,4),(49,3),(59,4)]),(39,[(1,1),(9,2),(29,4),(39,4),(49,3),(59,3)]),(39,[(1,1),(9,2),(29,2),(39,4),(49,4),(59,4)]),(39,[(1,1),(9,1),(29,3),(39,4),(49,4),(59,4)]),(39,[(1,1),(9,2),(29,3),(39,4),(49,4),(59,3)]),(39,[(1,1),(9,1),(29,4),(39,4),(49,4),(59,3)]),(39,[(1,1),(9,2),(29,4),(39,4),(49,4),(59,2)])]
theorem midExcOK188 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp188.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp188 [(.triple 11 0 12 13),(.triple 24 0 11 25),(.twoPair 13 11 0 12),(.twoPair 25 11 12 13)] midExcPolys188 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys188 [2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp189 : List Class := [0,11,12,13,24,26]
def midExcPolys189 : List (ℤ × Profile) := [(39,[(1,1),(9,2),(19,4),(29,4),(39,4),(49,2)]),(39,[(1,1),(9,2),(19,4),(29,3),(39,4),(49,3)]),(39,[(1,1),(9,1),(19,4),(29,4),(39,4),(49,3)]),(39,[(1,1),(9,2),(19,3),(29,4),(39,4),(49,3)]),(39,[(1,1),(9,2),(19,4),(29,2),(39,4),(49,4)]),(39,[(1,1),(9,1),(19,4),(29,3),(39,4),(49,4)]),(39,[(1,1),(9,2),(19,3),(29,3),(39,4),(49,4)]),(39,[(1,1),(9,1),(19,3),(29,4),(39,4),(49,4)]),(39,[(1,1),(9,2),(19,2),(29,4),(39,4),(49,4)])]
theorem midExcOK189 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp189.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp189 [(.triple 11 0 12 13),(.triple 24 0 12 13),(.twoPair 0 11 24 26)] midExcPolys189 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys189 [2160,2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp190 : List Class := [0,11,12,13,25,26]
def midExcPolys190 : List (ℤ × Profile) := [(39,[(1,1),(19,2),(29,4),(39,4),(49,2),(59,4)]),(39,[(1,1),(19,2),(29,3),(39,4),(49,3),(59,4)]),(39,[(1,1),(19,2),(29,4),(39,4),(49,3),(59,3)]),(29,[(1,1),(15,4),(27,1),(29,4),(43,3),(57,4)]),(39,[(1,1),(19,2),(29,2),(39,4),(49,4),(59,4)]),(39,[(1,1),(19,2),(29,3),(39,4),(49,4),(59,3)]),(29,[(1,1),(15,3),(27,1),(29,4),(43,4),(57,4)]),(39,[(1,1),(19,2),(29,4),(39,4),(49,4),(59,2)]),(29,[(1,1),(15,4),(27,1),(29,4),(43,4),(57,3)])]
theorem midExcOK190 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp190.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp190 [(.triple 11 0 12 13),(.triple 26 0 13 25),(.twoPair 12 11 0 26),(.twoPair 13 11 0 12)] midExcPolys190 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys190 [2300]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp191 : List Class := [0,11,12,13,25]
def midExcPolys191 : List (ℤ × Profile) := [(39,[(1,1),(29,4),(39,4),(49,4),(59,4)])]
theorem midExcOK191 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp191.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp191 [(.four 0 11 25),(.triple 11 0 12 13),(.four 12 0 11),(.four 13 0 11),(.four 25 0 11),(.twoPair 13 11 0 12)] midExcPolys191 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys191 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp192 : List Class := [0,11,12,13,26]
def midExcPolys192 : List (ℤ × Profile) := [(39,[(1,1),(19,4),(29,4),(39,4),(49,4)])]
theorem midExcOK192 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp192.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp192 [(.four 0 11 26),(.triple 11 0 12 13),(.four 12 0 11),(.four 13 0 11),(.four 26 0 12),(.twoPair 12 11 0 26)] midExcPolys192 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys192 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp193 : List Class := [0,11,12,24,25,26]
def midExcPolys193 : List (ℤ × Profile) := [(39,[(1,1),(9,2),(19,2),(39,4),(49,4),(59,4)])]
theorem midExcOK193 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp193.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp193 [(.triple 11 0 12 25),(.triple 24 0 11 25),(.triple 26 0 24 25),(.twoPair 0 11 24 26)] midExcPolys193 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys193 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp194 : List Class := [0,11,12,24,26]
def midExcPolys194 : List (ℤ × Profile) := [(39,[(1,1),(9,4),(19,4),(39,4),(49,4)])]
theorem midExcOK194 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp194.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp194 [(.four 0 11 24),(.triple 11 0 12 26),(.four 12 0 11),(.four 24 0 11),(.four 26 0 12),(.twoPair 0 11 24 26)] midExcPolys194 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys194 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp195 : List Class := [0,11,12,25,26]
def midExcPolys195 : List (ℤ × Profile) := [(39,[(1,1),(19,4),(39,4),(49,4),(59,4)])]
theorem midExcOK195 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp195.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp195 [(.four 0 11 25),(.triple 11 0 12 25),(.four 12 0 11),(.four 25 0 11),(.four 26 0 12),(.twoPair 12 11 0 26)] midExcPolys195 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys195 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp196 : List Class := [0,11,13,24,25,26]
def midExcPolys196 : List (ℤ × Profile) := [(39,[(1,1),(9,2),(19,2),(29,4),(39,4),(59,4)])]
theorem midExcOK196 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp196.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp196 [(.triple 11 0 13 26),(.triple 24 0 11 25),(.triple 26 0 13 25),(.twoPair 0 11 24 26)] midExcPolys196 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys196 [2180]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp197 : List Class := [0,11,13,24,26]
def midExcPolys197 : List (ℤ × Profile) := [(39,[(1,1),(9,4),(19,4),(29,4),(39,4)])]
theorem midExcOK197 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp197.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp197 [(.four 0 11 24),(.triple 11 0 13 26),(.four 13 0 11),(.four 24 0 11),(.four 26 0 13),(.twoPair 0 11 24 26)] midExcPolys197 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys197 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp198 : List Class := [0,11,21,22,31]
def midExcPolys198 : List (ℤ × Profile) := [(37,[(1,1),(27,4),(37,4),(45,4),(55,4)])]
theorem midExcOK198 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp198.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp198 [(.four 0 11 21),(.four 11 0 21),(.four 21 11 22),(.triple 22 0 11 21),(.four 31 0 11),(.twoPair 21 22 0 11)] midExcPolys198 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys198 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp199 : List Class := [0,11,23,28,29]
def midExcPolys199 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(19,4),(39,4),(49,4)])]
theorem midExcOK199 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp199.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp199 [(.four 0 11 23),(.four 11 0 28),(.four 23 0 11),(.triple 28 0 11 29),(.four 29 0 11),(.twoPair 11 28 23 29)] midExcPolys199 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys199 [1660]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp200 : List Class := [0,12,13,14,25,26]
def midExcPolys200 : List (ℤ × Profile) := [(53,[(1,1),(7,2),(15,4),(23,4),(45,2),(53,4)])]
theorem midExcOK200 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp200.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp200 [(.triple 12 0 13 14),(.triple 14 0 12 13),(.triple 26 0 13 14),(.twoPair 0 14 12 25)] midExcPolys200 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys200 [2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp201 : List Class := [0,12,13,24,25,26]
def midExcPolys201 : List (ℤ × Profile) := [(41,[(1,1),(3,2),(39,2),(41,4),(43,4),(45,4)]),(41,[(1,2),(3,2),(39,2),(41,4),(43,4),(45,3)]),(47,[(1,1),(11,4),(23,2),(35,4),(47,4),(59,2)]),(41,[(1,2),(3,2),(39,2),(41,4),(43,3),(45,4)]),(29,[(1,1),(13,2),(15,4),(29,4),(43,2),(57,4)]),(47,[(1,2),(11,2),(23,3),(35,4),(47,4),(59,2)]),(47,[(1,1),(11,3),(23,3),(35,4),(47,4),(59,2)]),(47,[(1,2),(11,3),(23,3),(35,3),(47,4),(59,2)]),(29,[(1,1),(13,2),(15,3),(29,4),(43,3),(57,4)]),(47,[(1,1),(11,4),(23,3),(35,3),(47,4),(59,2)]),(47,[(1,1),(11,4),(23,3),(35,4),(47,4),(59,1)]),(5,[(1,2),(3,3),(5,4),(7,4),(9,2),(11,2)]),(29,[(1,1),(13,2),(15,4),(29,4),(43,3),(57,3)]),(19,[(1,1),(17,2),(19,4),(35,2),(37,4),(55,4)]),(47,[(1,1),(11,2),(23,4),(35,4),(47,4),(59,2)]),(47,[(1,2),(11,2),(23,4),(35,3),(47,4),(59,2)]),(29,[(1,1),(13,2),(15,2),(29,4),(43,4),(57,4)]),(47,[(1,1),(11,3),(23,4),(35,3),(47,4),(59,2)]),(47,[(1,1),(11,3),(23,4),(35,4),(47,4),(59,1)]),(5,[(1,2),(3,4),(5,4),(7,3),(9,2),(11,2)]),(29,[(1,1),(13,2),(15,3),(29,4),(43,4),(57,3)]),(47,[(1,1),(11,4),(23,4),(35,2),(47,4),(59,2)]),(47,[(1,1),(11,4),(23,4),(35,3),(47,4),(59,1)]),(5,[(1,1),(3,4),(5,4),(7,4),(9,2),(11,2)]),(29,[(1,1),(13,2),(15,4),(29,4),(43,4),(57,2)])]
theorem midExcOK201 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp201.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp201 [(.triple 24 0 12 13),(.triple 26 0 13 25)] midExcPolys201 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys201 [2160,2260,2280,2300,2320]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp202 : List Class := [0,12,13,24,25]
def midExcPolys202 : List (ℤ × Profile) := [(47,[(1,2),(11,4),(23,3),(35,4),(47,4)]),(47,[(1,2),(11,3),(23,4),(35,4),(47,4)]),(47,[(1,1),(11,4),(23,4),(35,4),(47,4)]),(47,[(1,2),(11,4),(23,4),(35,3),(47,4)])]
theorem midExcOK202 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp202.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp202 [(.four 0 12 24),(.four 12 13 24),(.four 13 0 12),(.triple 24 0 12 13),(.four 25 0 24)] midExcPolys202 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys202 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp203 : List Class := [0,12,13,24,26]
def midExcPolys203 : List (ℤ × Profile) := [(47,[(1,2),(11,4),(23,3),(47,4),(59,4)]),(47,[(1,2),(11,3),(23,4),(47,4),(59,4)]),(47,[(1,1),(11,4),(23,4),(47,4),(59,4)]),(47,[(1,2),(11,4),(23,4),(47,4),(59,3)])]
theorem midExcOK203 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp203.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp203 [(.four 0 12 24),(.four 12 13 24),(.four 13 0 12),(.triple 24 0 12 13),(.four 26 0 12)] midExcPolys203 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys203 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp204 : List Class := [0,12,13,25,26]
def midExcPolys204 : List (ℤ × Profile) := [(29,[(1,2),(15,4),(29,4),(43,3),(57,4)]),(29,[(1,2),(15,3),(29,4),(43,4),(57,4)]),(29,[(1,2),(15,4),(29,4),(43,4),(57,3)]),(29,[(1,1),(15,4),(29,4),(43,4),(57,4)])]
theorem midExcOK204 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp204.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp204 [(.four 0 12 25),(.four 13 0 12),(.triple 26 0 13 25)] midExcPolys204 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys204 [1880,2140,2160]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp205 : List Class := [0,12,14,25,26]
def midExcPolys205 : List (ℤ × Profile) := [(53,[(1,1),(7,4),(15,4),(45,4),(53,4)])]
theorem midExcOK205 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp205.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp205 [(.four 0 12 25),(.four 12 14 25),(.triple 14 0 12 25),(.four 25 0 14),(.four 26 0 12),(.twoPair 0 14 12 25)] midExcPolys205 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys205 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp206 : List Class := [0,13,14,20,21,28]
def midExcPolys206 : List (ℤ × Profile) := [(19,[(1,1),(11,1),(19,4),(39,3),(49,4),(59,4)]),(19,[(1,1),(11,1),(19,4),(39,4),(49,3),(59,4)]),(19,[(1,1),(11,1),(19,4),(39,4),(49,4),(59,3)])]
theorem midExcOK206 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp206.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp206 [(.triple 13 0 14 20),(.triple 20 0 13 14),(.twoPair 0 13 20 28),(.twoPair 14 20 0 13),(.twoPair 28 20 0 21)] midExcPolys206 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys206 [2240]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp207 : List Class := [0,13,14,21,28]
def midExcPolys207 : List (ℤ × Profile) := [(19,[(1,1),(19,4),(39,4),(49,4),(59,4)])]
theorem midExcOK207 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp207.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp207 [(.four 0 13 21),(.triple 13 0 14 21),(.four 14 0 13),(.four 21 13 14),(.four 28 13 14),(.twoPair 21 13 0 14)] midExcPolys207 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys207 [1920]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp208 : List Class := [0,14,15,16,17,30,31]
def midExcPolys208 : List (ℤ × Profile) := [(1,[(1,4),(29,1),(31,2),(33,4),(35,1),(61,1),(63,4)]),(1,[(1,4),(29,1),(31,3),(33,3),(35,1),(61,1),(63,4)]),(1,[(1,4),(29,1),(31,3),(33,4),(35,1),(61,1),(63,3)]),(1,[(1,4),(29,1),(31,3),(33,4),(35,1),(61,2),(63,2)]),(1,[(1,4),(29,1),(31,4),(33,2),(35,1),(61,1),(63,4)]),(1,[(1,4),(29,1),(31,4),(33,3),(35,1),(61,1),(63,3)]),(1,[(1,4),(29,1),(31,4),(33,3),(35,1),(61,2),(63,2)]),(1,[(1,4),(29,1),(31,4),(33,4),(35,1),(61,1),(63,2)]),(1,[(1,4),(29,1),(31,4),(33,4),(35,1),(61,2),(63,1)])]
theorem midExcOK208 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp208.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp208 [(.triple 14 0 15 16),(.triple 17 0 14 15),(.triple 30 0 14 31),(.twoPair 0 14 17 30),(.twoPair 0 17 14 30),(.twoPair 31 30 0 14)] midExcPolys208 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys208 [2420,2440]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp209 : List Class := [0,14,15,16,17,31]
def midExcPolys209 : List (ℤ × Profile) := [(53,[(1,1),(11,4),(21,3),(43,4),(53,4),(63,1)]),(11,[(1,1),(11,4),(21,3),(43,4),(53,4),(63,1)]),(53,[(1,1),(11,3),(21,4),(43,4),(53,4),(63,1)])]
theorem midExcOK209 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp209.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp209 [(.triple 14 0 15 16),(.triple 17 0 14 15),(.twoPair 15 14 0 17),(.twoPair 16 17 0 14),(.twoPair 15 17 0 14),(.twoPair 16 14 0 15)] midExcPolys209 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys209 [2260]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp210 : List Class := [0,14,15,16,30,31]
def midExcPolys210 : List (ℤ × Profile) := [(21,[(1,1),(11,3),(21,4),(31,1),(43,4),(53,4)]),(21,[(1,1),(11,4),(21,4),(31,1),(43,4),(53,3)]),(53,[(1,1),(11,3),(21,4),(33,1),(43,4),(53,4)]),(53,[(1,1),(11,2),(21,4),(33,2),(43,4),(53,4)]),(21,[(1,1),(11,4),(21,4),(31,2),(43,4),(53,2)])]
theorem midExcOK210 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp210.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp210 [(.triple 14 0 15 16),(.triple 30 0 14 31),(.twoPair 16 14 0 15),(.twoPair 31 30 0 14)] midExcPolys210 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys210 [2240,2260]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp211 : List Class := [0,14,15,16,31]
def midExcPolys211 : List (ℤ × Profile) := [(53,[(1,1),(11,4),(21,4),(43,4),(53,4)])]
theorem midExcOK211 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp211.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp211 [(.four 0 14 31),(.triple 14 0 15 16),(.four 15 0 14),(.four 16 0 15),(.four 31 0 14),(.twoPair 16 14 0 15)] midExcPolys211 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys211 [1680]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp212 : List Class := [0,14,20,21,28]
def midExcPolys212 : List (ℤ × Profile) := [(25,[(1,1),(17,4),(25,4),(43,4),(51,4)])]
theorem midExcOK212 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp212.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp212 [(.four 0 14 20),(.four 14 0 21),(.triple 20 0 14 21),(.four 21 14 20),(.four 28 0 20),(.twoPair 14 20 0 21)] midExcPolys212 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys212 [1900]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp213 : List Class := [0,14,21,27,28]
def midExcPolys213 : List (ℤ × Profile) := [(7,[(1,1),(7,4),(15,4),(45,4),(53,4)])]
theorem midExcOK213 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp213.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp213 [(.four 0 14 21),(.four 14 0 21),(.four 21 27 28),(.triple 27 0 14 28),(.four 28 0 27),(.twoPair 14 27 21 28)] midExcPolys213 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys213 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp214 : List Class := [0,15,16,17,30,31]
def midExcPolys214 : List (ℤ × Profile) := [(21,[(1,1),(11,2),(21,4),(33,2),(43,4),(53,4)]),(21,[(1,1),(11,3),(21,4),(33,1),(43,4),(53,4)]),(11,[(1,1),(11,4),(21,3),(31,1),(43,4),(53,4)]),(11,[(1,1),(11,4),(21,4),(31,1),(43,4),(53,3)]),(11,[(1,1),(11,4),(21,4),(31,2),(43,4),(53,2)])]
theorem midExcOK214 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp214.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp214 [(.triple 17 0 15 16),(.triple 30 0 15 16),(.twoPair 15 17 0 16),(.twoPair 31 30 0 15)] midExcPolys214 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys214 [2240,2260]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp215 : List Class := [0,15,16,17,31]
def midExcPolys215 : List (ℤ × Profile) := [(11,[(1,1),(11,4),(21,4),(43,4),(53,4)])]
theorem midExcOK215 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp215.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp215 [(.four 0 15 31),(.four 15 0 16),(.four 16 0 15),(.triple 17 0 15 16),(.four 31 0 15),(.twoPair 15 17 0 16)] midExcPolys215 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys215 [1680]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp216 : List Class := [0,15,16,30,31]
def midExcPolys216 : List (ℤ × Profile) := [(21,[(1,1),(11,4),(21,4),(43,4),(53,4)])]
theorem midExcOK216 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp216.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp216 [(.four 0 15 30),(.four 15 0 16),(.four 16 0 15),(.triple 30 0 15 16),(.four 31 0 15),(.twoPair 31 30 0 15)] midExcPolys216 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys216 [1680]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp217 : List Class := [0,17,18,27,28]
def midExcPolys217 : List (ℤ × Profile) := [(9,[(1,1),(9,4),(17,4),(51,4),(59,4)])]
theorem midExcOK217 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp217.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp217 [(.four 0 17 27),(.four 17 0 18),(.four 18 0 17),(.four 27 0 28),(.triple 28 0 17 27),(.twoPair 27 28 0 17)] midExcPolys217 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys217 [1640]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp218 : List Class := [0,19,20,21,22,23]
def midExcPolys218 : List (ℤ × Profile) := [(49,[(1,1),(9,1),(29,4),(39,3),(49,4),(59,4)]),(49,[(1,1),(9,1),(29,4),(39,4),(49,4),(59,3)]),(49,[(1,1),(9,1),(29,3),(39,4),(49,4),(59,4)]),(49,[(1,1),(9,2),(29,4),(39,2),(49,4),(59,4)]),(49,[(1,1),(9,2),(29,4),(39,3),(49,4),(59,3)]),(49,[(1,1),(9,2),(29,3),(39,3),(49,4),(59,4)]),(49,[(1,1),(9,2),(29,4),(39,4),(49,4),(59,2)]),(49,[(1,1),(9,2),(29,3),(39,4),(49,4),(59,3)]),(49,[(1,1),(9,2),(29,2),(39,4),(49,4),(59,4)])]
theorem midExcOK218 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp218.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp218 [(.triple 19 0 20 21),(.triple 23 0 19 22),(.twoPair 21 23 0 22),(.twoPair 22 23 0 20)] midExcPolys218 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys218 [2180,2200]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp219 : List Class := [0,19,20,21,22]
def midExcPolys219 : List (ℤ × Profile) := [(23,[(1,1),(11,4),(23,4),(35,4),(47,4)]),(23,[(1,2),(11,4),(23,4),(35,4),(47,3)]),(23,[(1,2),(11,4),(23,4),(35,3),(47,4)]),(23,[(1,2),(11,3),(23,4),(35,4),(47,4)])]
theorem midExcOK219 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp219.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp219 [(.four 0 19 22),(.triple 19 0 20 21),(.four 20 0 19),(.four 21 19 20),(.four 22 0 20)] midExcPolys219 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys219 [1700,2080]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcSupp220 : List Class := [0,20,21,22,23]
def midExcPolys220 : List (ℤ × Profile) := [(49,[(1,1),(29,4),(39,4),(49,4),(59,4)])]
theorem midExcOK220 (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = midExcSupp220.toFinset) : Goal A := by
  apply checkMidPoly_sound midExcSupp220 [(.four 0 20 23),(.four 20 0 21),(.four 21 20 23),(.four 22 0 20),(.triple 23 0 20 21),(.twoPair 21 23 0 22)] midExcPolys220 (isAsc_nodup (by decide +kernel))
  · apply all_in_lowBlocks midExcPolys220 [1980]
    decide +kernel
  · decide +kernel
  · exact h
  · exact hocc

def midExcArray : Array (List Class) := #[midExcSupp0,midExcSupp1,midExcSupp2,midExcSupp3,midExcSupp4,midExcSupp5,midExcSupp6,midExcSupp7,midExcSupp8,midExcSupp9,midExcSupp10,midExcSupp11,midExcSupp12,midExcSupp13,midExcSupp14,midExcSupp15,midExcSupp16,midExcSupp17,midExcSupp18,midExcSupp19,midExcSupp20,midExcSupp21,midExcSupp22,midExcSupp23,midExcSupp24,midExcSupp25,midExcSupp26,midExcSupp27,midExcSupp28,midExcSupp29,midExcSupp30,midExcSupp31,midExcSupp32,midExcSupp33,midExcSupp34,midExcSupp35,midExcSupp36,midExcSupp37,midExcSupp38,midExcSupp39,midExcSupp40,midExcSupp41,midExcSupp42,midExcSupp43,midExcSupp44,midExcSupp45,midExcSupp46,midExcSupp47,midExcSupp48,midExcSupp49,midExcSupp50,midExcSupp51,midExcSupp52,midExcSupp53,midExcSupp54,midExcSupp55,midExcSupp56,midExcSupp57,midExcSupp58,midExcSupp59,midExcSupp60,midExcSupp61,midExcSupp62,midExcSupp63,midExcSupp64,midExcSupp65,midExcSupp66,midExcSupp67,midExcSupp68,midExcSupp69,midExcSupp70,midExcSupp71,midExcSupp72,midExcSupp73,midExcSupp74,midExcSupp75,midExcSupp76,midExcSupp77,midExcSupp78,midExcSupp79,midExcSupp80,midExcSupp81,midExcSupp82,midExcSupp83,midExcSupp84,midExcSupp85,midExcSupp86,midExcSupp87,midExcSupp88,midExcSupp89,midExcSupp90,midExcSupp91,midExcSupp92,midExcSupp93,midExcSupp94,midExcSupp95,midExcSupp96,midExcSupp97,midExcSupp98,midExcSupp99,midExcSupp100,midExcSupp101,midExcSupp102,midExcSupp103,midExcSupp104,midExcSupp105,midExcSupp106,midExcSupp107,midExcSupp108,midExcSupp109,midExcSupp110,midExcSupp111,midExcSupp112,midExcSupp113,midExcSupp114,midExcSupp115,midExcSupp116,midExcSupp117,midExcSupp118,midExcSupp119,midExcSupp120,midExcSupp121,midExcSupp122,midExcSupp123,midExcSupp124,midExcSupp125,midExcSupp126,midExcSupp127,midExcSupp128,midExcSupp129,midExcSupp130,midExcSupp131,midExcSupp132,midExcSupp133,midExcSupp134,midExcSupp135,midExcSupp136,midExcSupp137,midExcSupp138,midExcSupp139,midExcSupp140,midExcSupp141,midExcSupp142,midExcSupp143,midExcSupp144,midExcSupp145,midExcSupp146,midExcSupp147,midExcSupp148,midExcSupp149,midExcSupp150,midExcSupp151,midExcSupp152,midExcSupp153,midExcSupp154,midExcSupp155,midExcSupp156,midExcSupp157,midExcSupp158,midExcSupp159,midExcSupp160,midExcSupp161,midExcSupp162,midExcSupp163,midExcSupp164,midExcSupp165,midExcSupp166,midExcSupp167,midExcSupp168,midExcSupp169,midExcSupp170,midExcSupp171,midExcSupp172,midExcSupp173,midExcSupp174,midExcSupp175,midExcSupp176,midExcSupp177,midExcSupp178,midExcSupp179,midExcSupp180,midExcSupp181,midExcSupp182,midExcSupp183,midExcSupp184,midExcSupp185,midExcSupp186,midExcSupp187,midExcSupp188,midExcSupp189,midExcSupp190,midExcSupp191,midExcSupp192,midExcSupp193,midExcSupp194,midExcSupp195,midExcSupp196,midExcSupp197,midExcSupp198,midExcSupp199,midExcSupp200,midExcSupp201,midExcSupp202,midExcSupp203,midExcSupp204,midExcSupp205,midExcSupp206,midExcSupp207,midExcSupp208,midExcSupp209,midExcSupp210,midExcSupp211,midExcSupp212,midExcSupp213,midExcSupp214,midExcSupp215,midExcSupp216,midExcSupp217,midExcSupp218,midExcSupp219,midExcSupp220]

theorem midExcArray_sound (idx : ℕ) (s : List Class) (hs : midExcArray[idx]? = some s)
    (A : Finset ℕ) (u : ℤ) (h : Constraints A u)
    (hocc : occupied (multiplicity A u) = s.toFinset) : Goal A := by
  have hlt : idx < 221 := by
    by_contra hge
    have : midExcArray[idx]? = none := Array.getElem?_eq_none (by simp [midExcArray]; omega)
    rw [this] at hs; contradiction
  by_cases h_0_221 : idx < 110
  ·
    by_cases h_0_110 : idx < 55
    ·
      by_cases h_0_55 : idx < 27
      ·
        by_cases h_0_27 : idx < 13
        ·
          by_cases h_0_13 : idx < 6
          ·
            by_cases h_0_6 : idx < 3
            ·
              by_cases h_0_3 : idx < 1
              ·
                have hidx : idx = 0 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK0 A u h hocc
              ·
                by_cases h_1_3 : idx < 2
                ·
                  have hidx : idx = 1 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK1 A u h hocc
                ·
                  have hidx : idx = 2 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK2 A u h hocc
            ·
              by_cases h_3_6 : idx < 4
              ·
                have hidx : idx = 3 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK3 A u h hocc
              ·
                by_cases h_4_6 : idx < 5
                ·
                  have hidx : idx = 4 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK4 A u h hocc
                ·
                  have hidx : idx = 5 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK5 A u h hocc
          ·
            by_cases h_6_13 : idx < 9
            ·
              by_cases h_6_9 : idx < 7
              ·
                have hidx : idx = 6 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK6 A u h hocc
              ·
                by_cases h_7_9 : idx < 8
                ·
                  have hidx : idx = 7 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK7 A u h hocc
                ·
                  have hidx : idx = 8 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK8 A u h hocc
            ·
              by_cases h_9_13 : idx < 11
              ·
                by_cases h_9_11 : idx < 10
                ·
                  have hidx : idx = 9 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK9 A u h hocc
                ·
                  have hidx : idx = 10 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK10 A u h hocc
              ·
                by_cases h_11_13 : idx < 12
                ·
                  have hidx : idx = 11 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK11 A u h hocc
                ·
                  have hidx : idx = 12 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK12 A u h hocc
        ·
          by_cases h_13_27 : idx < 20
          ·
            by_cases h_13_20 : idx < 16
            ·
              by_cases h_13_16 : idx < 14
              ·
                have hidx : idx = 13 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK13 A u h hocc
              ·
                by_cases h_14_16 : idx < 15
                ·
                  have hidx : idx = 14 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK14 A u h hocc
                ·
                  have hidx : idx = 15 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK15 A u h hocc
            ·
              by_cases h_16_20 : idx < 18
              ·
                by_cases h_16_18 : idx < 17
                ·
                  have hidx : idx = 16 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK16 A u h hocc
                ·
                  have hidx : idx = 17 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK17 A u h hocc
              ·
                by_cases h_18_20 : idx < 19
                ·
                  have hidx : idx = 18 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK18 A u h hocc
                ·
                  have hidx : idx = 19 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK19 A u h hocc
          ·
            by_cases h_20_27 : idx < 23
            ·
              by_cases h_20_23 : idx < 21
              ·
                have hidx : idx = 20 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK20 A u h hocc
              ·
                by_cases h_21_23 : idx < 22
                ·
                  have hidx : idx = 21 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK21 A u h hocc
                ·
                  have hidx : idx = 22 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK22 A u h hocc
            ·
              by_cases h_23_27 : idx < 25
              ·
                by_cases h_23_25 : idx < 24
                ·
                  have hidx : idx = 23 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK23 A u h hocc
                ·
                  have hidx : idx = 24 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK24 A u h hocc
              ·
                by_cases h_25_27 : idx < 26
                ·
                  have hidx : idx = 25 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK25 A u h hocc
                ·
                  have hidx : idx = 26 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK26 A u h hocc
      ·
        by_cases h_27_55 : idx < 41
        ·
          by_cases h_27_41 : idx < 34
          ·
            by_cases h_27_34 : idx < 30
            ·
              by_cases h_27_30 : idx < 28
              ·
                have hidx : idx = 27 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK27 A u h hocc
              ·
                by_cases h_28_30 : idx < 29
                ·
                  have hidx : idx = 28 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK28 A u h hocc
                ·
                  have hidx : idx = 29 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK29 A u h hocc
            ·
              by_cases h_30_34 : idx < 32
              ·
                by_cases h_30_32 : idx < 31
                ·
                  have hidx : idx = 30 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK30 A u h hocc
                ·
                  have hidx : idx = 31 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK31 A u h hocc
              ·
                by_cases h_32_34 : idx < 33
                ·
                  have hidx : idx = 32 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK32 A u h hocc
                ·
                  have hidx : idx = 33 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK33 A u h hocc
          ·
            by_cases h_34_41 : idx < 37
            ·
              by_cases h_34_37 : idx < 35
              ·
                have hidx : idx = 34 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK34 A u h hocc
              ·
                by_cases h_35_37 : idx < 36
                ·
                  have hidx : idx = 35 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK35 A u h hocc
                ·
                  have hidx : idx = 36 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK36 A u h hocc
            ·
              by_cases h_37_41 : idx < 39
              ·
                by_cases h_37_39 : idx < 38
                ·
                  have hidx : idx = 37 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK37 A u h hocc
                ·
                  have hidx : idx = 38 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK38 A u h hocc
              ·
                by_cases h_39_41 : idx < 40
                ·
                  have hidx : idx = 39 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK39 A u h hocc
                ·
                  have hidx : idx = 40 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK40 A u h hocc
        ·
          by_cases h_41_55 : idx < 48
          ·
            by_cases h_41_48 : idx < 44
            ·
              by_cases h_41_44 : idx < 42
              ·
                have hidx : idx = 41 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK41 A u h hocc
              ·
                by_cases h_42_44 : idx < 43
                ·
                  have hidx : idx = 42 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK42 A u h hocc
                ·
                  have hidx : idx = 43 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK43 A u h hocc
            ·
              by_cases h_44_48 : idx < 46
              ·
                by_cases h_44_46 : idx < 45
                ·
                  have hidx : idx = 44 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK44 A u h hocc
                ·
                  have hidx : idx = 45 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK45 A u h hocc
              ·
                by_cases h_46_48 : idx < 47
                ·
                  have hidx : idx = 46 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK46 A u h hocc
                ·
                  have hidx : idx = 47 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK47 A u h hocc
          ·
            by_cases h_48_55 : idx < 51
            ·
              by_cases h_48_51 : idx < 49
              ·
                have hidx : idx = 48 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK48 A u h hocc
              ·
                by_cases h_49_51 : idx < 50
                ·
                  have hidx : idx = 49 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK49 A u h hocc
                ·
                  have hidx : idx = 50 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK50 A u h hocc
            ·
              by_cases h_51_55 : idx < 53
              ·
                by_cases h_51_53 : idx < 52
                ·
                  have hidx : idx = 51 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK51 A u h hocc
                ·
                  have hidx : idx = 52 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK52 A u h hocc
              ·
                by_cases h_53_55 : idx < 54
                ·
                  have hidx : idx = 53 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK53 A u h hocc
                ·
                  have hidx : idx = 54 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK54 A u h hocc
    ·
      by_cases h_55_110 : idx < 82
      ·
        by_cases h_55_82 : idx < 68
        ·
          by_cases h_55_68 : idx < 61
          ·
            by_cases h_55_61 : idx < 58
            ·
              by_cases h_55_58 : idx < 56
              ·
                have hidx : idx = 55 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK55 A u h hocc
              ·
                by_cases h_56_58 : idx < 57
                ·
                  have hidx : idx = 56 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK56 A u h hocc
                ·
                  have hidx : idx = 57 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK57 A u h hocc
            ·
              by_cases h_58_61 : idx < 59
              ·
                have hidx : idx = 58 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK58 A u h hocc
              ·
                by_cases h_59_61 : idx < 60
                ·
                  have hidx : idx = 59 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK59 A u h hocc
                ·
                  have hidx : idx = 60 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK60 A u h hocc
          ·
            by_cases h_61_68 : idx < 64
            ·
              by_cases h_61_64 : idx < 62
              ·
                have hidx : idx = 61 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK61 A u h hocc
              ·
                by_cases h_62_64 : idx < 63
                ·
                  have hidx : idx = 62 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK62 A u h hocc
                ·
                  have hidx : idx = 63 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK63 A u h hocc
            ·
              by_cases h_64_68 : idx < 66
              ·
                by_cases h_64_66 : idx < 65
                ·
                  have hidx : idx = 64 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK64 A u h hocc
                ·
                  have hidx : idx = 65 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK65 A u h hocc
              ·
                by_cases h_66_68 : idx < 67
                ·
                  have hidx : idx = 66 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK66 A u h hocc
                ·
                  have hidx : idx = 67 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK67 A u h hocc
        ·
          by_cases h_68_82 : idx < 75
          ·
            by_cases h_68_75 : idx < 71
            ·
              by_cases h_68_71 : idx < 69
              ·
                have hidx : idx = 68 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK68 A u h hocc
              ·
                by_cases h_69_71 : idx < 70
                ·
                  have hidx : idx = 69 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK69 A u h hocc
                ·
                  have hidx : idx = 70 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK70 A u h hocc
            ·
              by_cases h_71_75 : idx < 73
              ·
                by_cases h_71_73 : idx < 72
                ·
                  have hidx : idx = 71 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK71 A u h hocc
                ·
                  have hidx : idx = 72 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK72 A u h hocc
              ·
                by_cases h_73_75 : idx < 74
                ·
                  have hidx : idx = 73 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK73 A u h hocc
                ·
                  have hidx : idx = 74 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK74 A u h hocc
          ·
            by_cases h_75_82 : idx < 78
            ·
              by_cases h_75_78 : idx < 76
              ·
                have hidx : idx = 75 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK75 A u h hocc
              ·
                by_cases h_76_78 : idx < 77
                ·
                  have hidx : idx = 76 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK76 A u h hocc
                ·
                  have hidx : idx = 77 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK77 A u h hocc
            ·
              by_cases h_78_82 : idx < 80
              ·
                by_cases h_78_80 : idx < 79
                ·
                  have hidx : idx = 78 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK78 A u h hocc
                ·
                  have hidx : idx = 79 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK79 A u h hocc
              ·
                by_cases h_80_82 : idx < 81
                ·
                  have hidx : idx = 80 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK80 A u h hocc
                ·
                  have hidx : idx = 81 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK81 A u h hocc
      ·
        by_cases h_82_110 : idx < 96
        ·
          by_cases h_82_96 : idx < 89
          ·
            by_cases h_82_89 : idx < 85
            ·
              by_cases h_82_85 : idx < 83
              ·
                have hidx : idx = 82 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK82 A u h hocc
              ·
                by_cases h_83_85 : idx < 84
                ·
                  have hidx : idx = 83 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK83 A u h hocc
                ·
                  have hidx : idx = 84 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK84 A u h hocc
            ·
              by_cases h_85_89 : idx < 87
              ·
                by_cases h_85_87 : idx < 86
                ·
                  have hidx : idx = 85 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK85 A u h hocc
                ·
                  have hidx : idx = 86 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK86 A u h hocc
              ·
                by_cases h_87_89 : idx < 88
                ·
                  have hidx : idx = 87 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK87 A u h hocc
                ·
                  have hidx : idx = 88 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK88 A u h hocc
          ·
            by_cases h_89_96 : idx < 92
            ·
              by_cases h_89_92 : idx < 90
              ·
                have hidx : idx = 89 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK89 A u h hocc
              ·
                by_cases h_90_92 : idx < 91
                ·
                  have hidx : idx = 90 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK90 A u h hocc
                ·
                  have hidx : idx = 91 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK91 A u h hocc
            ·
              by_cases h_92_96 : idx < 94
              ·
                by_cases h_92_94 : idx < 93
                ·
                  have hidx : idx = 92 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK92 A u h hocc
                ·
                  have hidx : idx = 93 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK93 A u h hocc
              ·
                by_cases h_94_96 : idx < 95
                ·
                  have hidx : idx = 94 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK94 A u h hocc
                ·
                  have hidx : idx = 95 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK95 A u h hocc
        ·
          by_cases h_96_110 : idx < 103
          ·
            by_cases h_96_103 : idx < 99
            ·
              by_cases h_96_99 : idx < 97
              ·
                have hidx : idx = 96 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK96 A u h hocc
              ·
                by_cases h_97_99 : idx < 98
                ·
                  have hidx : idx = 97 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK97 A u h hocc
                ·
                  have hidx : idx = 98 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK98 A u h hocc
            ·
              by_cases h_99_103 : idx < 101
              ·
                by_cases h_99_101 : idx < 100
                ·
                  have hidx : idx = 99 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK99 A u h hocc
                ·
                  have hidx : idx = 100 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK100 A u h hocc
              ·
                by_cases h_101_103 : idx < 102
                ·
                  have hidx : idx = 101 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK101 A u h hocc
                ·
                  have hidx : idx = 102 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK102 A u h hocc
          ·
            by_cases h_103_110 : idx < 106
            ·
              by_cases h_103_106 : idx < 104
              ·
                have hidx : idx = 103 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK103 A u h hocc
              ·
                by_cases h_104_106 : idx < 105
                ·
                  have hidx : idx = 104 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK104 A u h hocc
                ·
                  have hidx : idx = 105 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK105 A u h hocc
            ·
              by_cases h_106_110 : idx < 108
              ·
                by_cases h_106_108 : idx < 107
                ·
                  have hidx : idx = 106 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK106 A u h hocc
                ·
                  have hidx : idx = 107 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK107 A u h hocc
              ·
                by_cases h_108_110 : idx < 109
                ·
                  have hidx : idx = 108 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK108 A u h hocc
                ·
                  have hidx : idx = 109 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK109 A u h hocc
  ·
    by_cases h_110_221 : idx < 165
    ·
      by_cases h_110_165 : idx < 137
      ·
        by_cases h_110_137 : idx < 123
        ·
          by_cases h_110_123 : idx < 116
          ·
            by_cases h_110_116 : idx < 113
            ·
              by_cases h_110_113 : idx < 111
              ·
                have hidx : idx = 110 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK110 A u h hocc
              ·
                by_cases h_111_113 : idx < 112
                ·
                  have hidx : idx = 111 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK111 A u h hocc
                ·
                  have hidx : idx = 112 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK112 A u h hocc
            ·
              by_cases h_113_116 : idx < 114
              ·
                have hidx : idx = 113 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK113 A u h hocc
              ·
                by_cases h_114_116 : idx < 115
                ·
                  have hidx : idx = 114 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK114 A u h hocc
                ·
                  have hidx : idx = 115 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK115 A u h hocc
          ·
            by_cases h_116_123 : idx < 119
            ·
              by_cases h_116_119 : idx < 117
              ·
                have hidx : idx = 116 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK116 A u h hocc
              ·
                by_cases h_117_119 : idx < 118
                ·
                  have hidx : idx = 117 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK117 A u h hocc
                ·
                  have hidx : idx = 118 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK118 A u h hocc
            ·
              by_cases h_119_123 : idx < 121
              ·
                by_cases h_119_121 : idx < 120
                ·
                  have hidx : idx = 119 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK119 A u h hocc
                ·
                  have hidx : idx = 120 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK120 A u h hocc
              ·
                by_cases h_121_123 : idx < 122
                ·
                  have hidx : idx = 121 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK121 A u h hocc
                ·
                  have hidx : idx = 122 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK122 A u h hocc
        ·
          by_cases h_123_137 : idx < 130
          ·
            by_cases h_123_130 : idx < 126
            ·
              by_cases h_123_126 : idx < 124
              ·
                have hidx : idx = 123 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK123 A u h hocc
              ·
                by_cases h_124_126 : idx < 125
                ·
                  have hidx : idx = 124 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK124 A u h hocc
                ·
                  have hidx : idx = 125 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK125 A u h hocc
            ·
              by_cases h_126_130 : idx < 128
              ·
                by_cases h_126_128 : idx < 127
                ·
                  have hidx : idx = 126 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK126 A u h hocc
                ·
                  have hidx : idx = 127 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK127 A u h hocc
              ·
                by_cases h_128_130 : idx < 129
                ·
                  have hidx : idx = 128 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK128 A u h hocc
                ·
                  have hidx : idx = 129 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK129 A u h hocc
          ·
            by_cases h_130_137 : idx < 133
            ·
              by_cases h_130_133 : idx < 131
              ·
                have hidx : idx = 130 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK130 A u h hocc
              ·
                by_cases h_131_133 : idx < 132
                ·
                  have hidx : idx = 131 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK131 A u h hocc
                ·
                  have hidx : idx = 132 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK132 A u h hocc
            ·
              by_cases h_133_137 : idx < 135
              ·
                by_cases h_133_135 : idx < 134
                ·
                  have hidx : idx = 133 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK133 A u h hocc
                ·
                  have hidx : idx = 134 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK134 A u h hocc
              ·
                by_cases h_135_137 : idx < 136
                ·
                  have hidx : idx = 135 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK135 A u h hocc
                ·
                  have hidx : idx = 136 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK136 A u h hocc
      ·
        by_cases h_137_165 : idx < 151
        ·
          by_cases h_137_151 : idx < 144
          ·
            by_cases h_137_144 : idx < 140
            ·
              by_cases h_137_140 : idx < 138
              ·
                have hidx : idx = 137 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK137 A u h hocc
              ·
                by_cases h_138_140 : idx < 139
                ·
                  have hidx : idx = 138 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK138 A u h hocc
                ·
                  have hidx : idx = 139 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK139 A u h hocc
            ·
              by_cases h_140_144 : idx < 142
              ·
                by_cases h_140_142 : idx < 141
                ·
                  have hidx : idx = 140 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK140 A u h hocc
                ·
                  have hidx : idx = 141 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK141 A u h hocc
              ·
                by_cases h_142_144 : idx < 143
                ·
                  have hidx : idx = 142 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK142 A u h hocc
                ·
                  have hidx : idx = 143 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK143 A u h hocc
          ·
            by_cases h_144_151 : idx < 147
            ·
              by_cases h_144_147 : idx < 145
              ·
                have hidx : idx = 144 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK144 A u h hocc
              ·
                by_cases h_145_147 : idx < 146
                ·
                  have hidx : idx = 145 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK145 A u h hocc
                ·
                  have hidx : idx = 146 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK146 A u h hocc
            ·
              by_cases h_147_151 : idx < 149
              ·
                by_cases h_147_149 : idx < 148
                ·
                  have hidx : idx = 147 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK147 A u h hocc
                ·
                  have hidx : idx = 148 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK148 A u h hocc
              ·
                by_cases h_149_151 : idx < 150
                ·
                  have hidx : idx = 149 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK149 A u h hocc
                ·
                  have hidx : idx = 150 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK150 A u h hocc
        ·
          by_cases h_151_165 : idx < 158
          ·
            by_cases h_151_158 : idx < 154
            ·
              by_cases h_151_154 : idx < 152
              ·
                have hidx : idx = 151 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK151 A u h hocc
              ·
                by_cases h_152_154 : idx < 153
                ·
                  have hidx : idx = 152 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK152 A u h hocc
                ·
                  have hidx : idx = 153 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK153 A u h hocc
            ·
              by_cases h_154_158 : idx < 156
              ·
                by_cases h_154_156 : idx < 155
                ·
                  have hidx : idx = 154 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK154 A u h hocc
                ·
                  have hidx : idx = 155 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK155 A u h hocc
              ·
                by_cases h_156_158 : idx < 157
                ·
                  have hidx : idx = 156 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK156 A u h hocc
                ·
                  have hidx : idx = 157 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK157 A u h hocc
          ·
            by_cases h_158_165 : idx < 161
            ·
              by_cases h_158_161 : idx < 159
              ·
                have hidx : idx = 158 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK158 A u h hocc
              ·
                by_cases h_159_161 : idx < 160
                ·
                  have hidx : idx = 159 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK159 A u h hocc
                ·
                  have hidx : idx = 160 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK160 A u h hocc
            ·
              by_cases h_161_165 : idx < 163
              ·
                by_cases h_161_163 : idx < 162
                ·
                  have hidx : idx = 161 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK161 A u h hocc
                ·
                  have hidx : idx = 162 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK162 A u h hocc
              ·
                by_cases h_163_165 : idx < 164
                ·
                  have hidx : idx = 163 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK163 A u h hocc
                ·
                  have hidx : idx = 164 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK164 A u h hocc
    ·
      by_cases h_165_221 : idx < 193
      ·
        by_cases h_165_193 : idx < 179
        ·
          by_cases h_165_179 : idx < 172
          ·
            by_cases h_165_172 : idx < 168
            ·
              by_cases h_165_168 : idx < 166
              ·
                have hidx : idx = 165 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK165 A u h hocc
              ·
                by_cases h_166_168 : idx < 167
                ·
                  have hidx : idx = 166 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK166 A u h hocc
                ·
                  have hidx : idx = 167 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK167 A u h hocc
            ·
              by_cases h_168_172 : idx < 170
              ·
                by_cases h_168_170 : idx < 169
                ·
                  have hidx : idx = 168 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK168 A u h hocc
                ·
                  have hidx : idx = 169 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK169 A u h hocc
              ·
                by_cases h_170_172 : idx < 171
                ·
                  have hidx : idx = 170 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK170 A u h hocc
                ·
                  have hidx : idx = 171 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK171 A u h hocc
          ·
            by_cases h_172_179 : idx < 175
            ·
              by_cases h_172_175 : idx < 173
              ·
                have hidx : idx = 172 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK172 A u h hocc
              ·
                by_cases h_173_175 : idx < 174
                ·
                  have hidx : idx = 173 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK173 A u h hocc
                ·
                  have hidx : idx = 174 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK174 A u h hocc
            ·
              by_cases h_175_179 : idx < 177
              ·
                by_cases h_175_177 : idx < 176
                ·
                  have hidx : idx = 175 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK175 A u h hocc
                ·
                  have hidx : idx = 176 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK176 A u h hocc
              ·
                by_cases h_177_179 : idx < 178
                ·
                  have hidx : idx = 177 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK177 A u h hocc
                ·
                  have hidx : idx = 178 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK178 A u h hocc
        ·
          by_cases h_179_193 : idx < 186
          ·
            by_cases h_179_186 : idx < 182
            ·
              by_cases h_179_182 : idx < 180
              ·
                have hidx : idx = 179 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK179 A u h hocc
              ·
                by_cases h_180_182 : idx < 181
                ·
                  have hidx : idx = 180 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK180 A u h hocc
                ·
                  have hidx : idx = 181 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK181 A u h hocc
            ·
              by_cases h_182_186 : idx < 184
              ·
                by_cases h_182_184 : idx < 183
                ·
                  have hidx : idx = 182 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK182 A u h hocc
                ·
                  have hidx : idx = 183 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK183 A u h hocc
              ·
                by_cases h_184_186 : idx < 185
                ·
                  have hidx : idx = 184 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK184 A u h hocc
                ·
                  have hidx : idx = 185 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK185 A u h hocc
          ·
            by_cases h_186_193 : idx < 189
            ·
              by_cases h_186_189 : idx < 187
              ·
                have hidx : idx = 186 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK186 A u h hocc
              ·
                by_cases h_187_189 : idx < 188
                ·
                  have hidx : idx = 187 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK187 A u h hocc
                ·
                  have hidx : idx = 188 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK188 A u h hocc
            ·
              by_cases h_189_193 : idx < 191
              ·
                by_cases h_189_191 : idx < 190
                ·
                  have hidx : idx = 189 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK189 A u h hocc
                ·
                  have hidx : idx = 190 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK190 A u h hocc
              ·
                by_cases h_191_193 : idx < 192
                ·
                  have hidx : idx = 191 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK191 A u h hocc
                ·
                  have hidx : idx = 192 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK192 A u h hocc
      ·
        by_cases h_193_221 : idx < 207
        ·
          by_cases h_193_207 : idx < 200
          ·
            by_cases h_193_200 : idx < 196
            ·
              by_cases h_193_196 : idx < 194
              ·
                have hidx : idx = 193 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK193 A u h hocc
              ·
                by_cases h_194_196 : idx < 195
                ·
                  have hidx : idx = 194 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK194 A u h hocc
                ·
                  have hidx : idx = 195 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK195 A u h hocc
            ·
              by_cases h_196_200 : idx < 198
              ·
                by_cases h_196_198 : idx < 197
                ·
                  have hidx : idx = 196 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK196 A u h hocc
                ·
                  have hidx : idx = 197 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK197 A u h hocc
              ·
                by_cases h_198_200 : idx < 199
                ·
                  have hidx : idx = 198 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK198 A u h hocc
                ·
                  have hidx : idx = 199 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK199 A u h hocc
          ·
            by_cases h_200_207 : idx < 203
            ·
              by_cases h_200_203 : idx < 201
              ·
                have hidx : idx = 200 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK200 A u h hocc
              ·
                by_cases h_201_203 : idx < 202
                ·
                  have hidx : idx = 201 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK201 A u h hocc
                ·
                  have hidx : idx = 202 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK202 A u h hocc
            ·
              by_cases h_203_207 : idx < 205
              ·
                by_cases h_203_205 : idx < 204
                ·
                  have hidx : idx = 203 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK203 A u h hocc
                ·
                  have hidx : idx = 204 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK204 A u h hocc
              ·
                by_cases h_205_207 : idx < 206
                ·
                  have hidx : idx = 205 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK205 A u h hocc
                ·
                  have hidx : idx = 206 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK206 A u h hocc
        ·
          by_cases h_207_221 : idx < 214
          ·
            by_cases h_207_214 : idx < 210
            ·
              by_cases h_207_210 : idx < 208
              ·
                have hidx : idx = 207 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK207 A u h hocc
              ·
                by_cases h_208_210 : idx < 209
                ·
                  have hidx : idx = 208 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK208 A u h hocc
                ·
                  have hidx : idx = 209 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK209 A u h hocc
            ·
              by_cases h_210_214 : idx < 212
              ·
                by_cases h_210_212 : idx < 211
                ·
                  have hidx : idx = 210 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK210 A u h hocc
                ·
                  have hidx : idx = 211 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK211 A u h hocc
              ·
                by_cases h_212_214 : idx < 213
                ·
                  have hidx : idx = 212 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK212 A u h hocc
                ·
                  have hidx : idx = 213 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK213 A u h hocc
          ·
            by_cases h_214_221 : idx < 217
            ·
              by_cases h_214_217 : idx < 215
              ·
                have hidx : idx = 214 := by omega
                subst hidx
                simp [midExcArray] at hs; subst hs
                exact midExcOK214 A u h hocc
              ·
                by_cases h_215_217 : idx < 216
                ·
                  have hidx : idx = 215 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK215 A u h hocc
                ·
                  have hidx : idx = 216 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK216 A u h hocc
            ·
              by_cases h_217_221 : idx < 219
              ·
                by_cases h_217_219 : idx < 218
                ·
                  have hidx : idx = 217 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK217 A u h hocc
                ·
                  have hidx : idx = 218 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK218 A u h hocc
              ·
                by_cases h_219_221 : idx < 220
                ·
                  have hidx : idx = 219 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK219 A u h hocc
                ·
                  have hidx : idx = 220 := by omega
                  subst hidx
                  simp [midExcArray] at hs; subst hs
                  exact midExcOK220 A u h hocc

#print axioms midExcArray_sound
end H17Proof
