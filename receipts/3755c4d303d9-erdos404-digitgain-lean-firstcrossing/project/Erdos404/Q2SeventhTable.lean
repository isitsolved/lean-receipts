import Erdos404.Q2JointLift
open Finset
namespace Erdos404.Three.Deep
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000
def band (i : ℕ) := if i%27=26 then 3 else if i%9=8 then 2 else if i%3=2 then 1 else 0
def base (i : ℕ) := i % (9*3^band i)
def price : ℕ → ℕ
  | 0 => 690
  | 1 => 640
  | 3 => 634
  | 4 => 638
  | 6 => 620
  | 7 => 630
  | 2 => 1014
  | 5 => 1248
  | 11 => 948
  | 14 => 930
  | 20 => 780
  | 23 => 1422
  | 8 => 2520
  | 17 => 3006
  | 35 => 2052
  | 44 => 2610
  | 62 => 2124
  | 71 => 2664
  | 26 => 5940
  | 53 => 7722
  | 80 => 5832
  | 107 => 6534
  | 134 => 5832
  | 161 => 6264
  | 188 => 6048
  | 215 => 6102
  | 242 => 6156
  | _ => 0
def ticket (i : ℕ) := (base i, 81*3^band i, price (base i))
def fee (y : ℕ) := price (base (y%243))
def modulus (y : ℕ) := 81*3^band (y%243)

theorem table3_26 : cost 234 2187 = 5940*81 := by decide +kernel
theorem table3_53 : cost 477 2187 = 7722*81 := by decide +kernel
theorem table3_80 : cost 720 2187 = 5832*81 := by decide +kernel
theorem table3_107 : cost 963 2187 = 6534*81 := by decide +kernel
theorem table3_134 : cost 1206 2187 = 5832*81 := by decide +kernel
theorem table3_161 : cost 1449 2187 = 6264*81 := by decide +kernel
theorem table3_188 : cost 1692 2187 = 6048*81 := by decide +kernel
theorem table3_215 : cost 1935 2187 = 6102*81 := by decide +kernel
theorem table3_242 : cost 2178 2187 = 6156*81 := by decide +kernel
lemma cases243 (i : Fin 243) :
    ticket i.val = (0,81,690) ∨
    ticket i.val = (1,81,640) ∨
    ticket i.val = (3,81,634) ∨
    ticket i.val = (4,81,638) ∨
    ticket i.val = (6,81,620) ∨
    ticket i.val = (7,81,630) ∨
    ticket i.val = (2,243,1014) ∨
    ticket i.val = (5,243,1248) ∨
    ticket i.val = (11,243,948) ∨
    ticket i.val = (14,243,930) ∨
    ticket i.val = (20,243,780) ∨
    ticket i.val = (23,243,1422) ∨
    ticket i.val = (8,729,2520) ∨
    ticket i.val = (17,729,3006) ∨
    ticket i.val = (35,729,2052) ∨
    ticket i.val = (44,729,2610) ∨
    ticket i.val = (62,729,2124) ∨
    ticket i.val = (71,729,2664) ∨
    ticket i.val = (26,2187,5940) ∨
    ticket i.val = (53,2187,7722) ∨
    ticket i.val = (80,2187,5832) ∨
    ticket i.val = (107,2187,6534) ∨
    ticket i.val = (134,2187,5832) ∨
    ticket i.val = (161,2187,6264) ∨
    ticket i.val = (188,2187,6048) ∨
    ticket i.val = (215,2187,6102) ∨
    ticket i.val = (242,2187,6156) := by
  revert i
  decide +kernel
lemma raw (i : Fin 243) :
    cost (9*(ticket i.val).1) (ticket i.val).2.1 = (ticket i.val).2.2 * 81 := by
  rcases cases243 i with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact table0_0
  · rw [e]; exact table0_1
  · rw [e]; exact table0_3
  · rw [e]; exact table0_4
  · rw [e]; exact table0_6
  · rw [e]; exact table0_7
  · rw [e]; exact table1_2
  · rw [e]; exact table1_5
  · rw [e]; exact table1_11
  · rw [e]; exact table1_14
  · rw [e]; exact table1_20
  · rw [e]; exact table1_23
  · rw [e]; exact table2_8
  · rw [e]; exact table2_17
  · rw [e]; exact table2_35
  · rw [e]; exact table2_44
  · rw [e]; exact table2_62
  · rw [e]; exact table2_71
  · rw [e]; exact table3_26
  · rw [e]; exact table3_53
  · rw [e]; exact table3_80
  · rw [e]; exact table3_107
  · rw [e]; exact table3_134
  · rw [e]; exact table3_161
  · rw [e]; exact table3_188
  · rw [e]; exact table3_215
  · rw [e]; exact table3_242
def cycleNumerator := (690 * 640 * 634 * 638 * 620 * 630)^27 * (1014 * 1248 * 948 * 930 * 780 * 1422)^9 * (2520 * 3006 * 2052 * 2610 * 2124 * 2664)^3 * (5940 * 7722 * 5832 * 6534 * 5832 * 6264 * 6048 * 6102 * 6156)^1
theorem lookup (y : ℕ) : cost (9*y) (modulus y) = fee y * 81 := by
  let i : Fin 243 := ⟨y%243, Nat.mod_lt _ (by decide)⟩
  have e : 9*y ≡ 9*base (y%243) [MOD modulus y] := by
    unfold base modulus band
    split_ifs <;> norm_num [Nat.ModEq] <;> omega
  change modulus y * pairs (triples (9*y) (modulus y)) = _
  rw [triples_congr e]
  exact raw i

lemma period_check :
    (List.ofFn (fun i : Fin 243 => fee i.val)).prod = cycleNumerator := by decide +kernel

lemma price_min (y : ℕ) : 576 ≤ fee y := by
  have h : ∀ i : Fin 243, 576 ≤ price (base i.val) := by decide +kernel
  exact h ⟨y%243,Nat.mod_lt _ (by decide)⟩

theorem cycle_bound : cycleNumerator^5 < 3^441 * (576^243)^5 := by decide +kernel
end Erdos404.Three.Deep
