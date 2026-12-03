import QuarticBitset

namespace QuarticGreedy
open Finset

/-- All roots from the doubling families at most 40. -/
private def pool : List ℕ :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,
   21,22,23,24,26,27,28,32,34,36,38,40]

private theorem pool_nodup : pool.Nodup := by decide

private theorem pool_root {r : ℕ} (hr : r ∈ pool) : Root r := by
  have h : ∀ x ∈ pool, ∃ u ∈ seeds, ∃ k ∈ range 6, x=u*2^k := by decide
  obtain ⟨u,hu,k,_,he⟩ := h r hr
  exact ⟨u,hu,k,he⟩

private theorem root_pool {r : ℕ} (h : Root r) (hr : r ≤ 40) : r ∈ pool := by
  obtain ⟨u,hu,k,rfl⟩ := h
  have uh := seed_odd hu
  have up : 1 ≤ u := by omega
  have hpow : 2^k ≤ u*2^k := by simpa using Nat.mul_le_mul_right (2^k) up
  have hk : k < 6 := by
    by_contra! hge
    have h64 := Nat.pow_le_pow_right (by decide : 0<2) hge
    norm_num at h64
    omega
  have htest : ∀ u ∈ seeds, ∀ k ∈ range 6, u*2^k ≤ 40 → u*2^k ∈ pool := by decide
  exact htest u hu k (mem_range.mpr hk) hr

/-- Periodic bit pattern 0000000001111000 repeated 2^k times. -/
private def coreBits : ℕ → ℕ
  | 0 => 120
  | k+1 =>
    let b := coreBits k
    b ||| (b <<< (16 * 2^k))

private theorem bit_core {k m : ℕ} (hm : m < 16*2^k) (hc : Core m) :
    (coreBits k).testBit m = true := by
  induction k generalizing m with
  | zero =>
    have hm' : m < 16 := by simpa using hm
    have hsmall : ∀ i ∈ range 16, Core i → (120:ℕ).testBit i = true := by
      unfold Core
      decide
    exact hsmall _ (mem_range.mpr hm') hc
  | succ k ih =>
    rw [coreBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true]
    by_cases h : m < 16 * 2^k
    · exact Or.inl (ih h hc)
    · have hle : 16*2^k ≤ m := by omega
      have he : 16*2^k+(m-16*2^k)=m := by omega
      have hmod : (m-16*2^k)%16 = m%16 := by
        calc
          _ = (16*2^k+(m-16*2^k))%16 := by simp [Nat.add_mod]
          _ = _ := by rw [he]
      refine Or.inr ⟨decide_eq_true hle,ih ?_ ?_⟩
      · rw [pow_succ] at hm
        omega
      · simpa only [Core,hmod] using hc

private def coreWindow : ℕ := coreBits 20 &&& ((2^9500000 - 1) <<< 500000)

private theorem coreWindow_bit {m : ℕ} (lo : 500000 ≤ m) (hi : m < 10000000) (hc : Core m) :
    coreWindow.testBit m = true := by
  rw [coreWindow,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    bit_core (k:=20) (by norm_num; omega) hc]
  simp [lo,show m-500000<9500000 by omega]

set_option exponentiation.threshold 20000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem core_verified : quarticBits pool &&& coreWindow = coreWindow := by decide +kernel

theorem base_core (m : ℕ) (lo : 500000 ≤ m) (hi : m < 10000000) (hc : Core m) : Rep m := by
  have h := congrArg (fun z => Nat.testBit z m) core_verified
  simp only [Nat.testBit_and,coreWindow_bit lo hi hc,Bool.and_true] at h
  obtain ⟨s,hs,he⟩ := (bit_iff pool_nodup m).mp h
  exact ⟨s,fun r hr => pool_root (hs r hr),he⟩

set_option exponentiation.threshold 20000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem odd_verified : ∀ a ∈ range 57, a%2=1 →
    ((quarticBits (pool.filter (·<a))).testBit (a^4) = true ↔ a∉seeds) := by decide +kernel

theorem base_odd (a : ℕ) (ho : a%2=1) (hi : a^4<10000000) : SmallRep a ↔ a∉seeds := by
  have hlt : a < 57 := by
    by_contra! hge
    have hpow := Nat.pow_le_pow_left hge 4
    norm_num at hpow
    omega
  have code := (bit_iff (pool_nodup.filter (·<a)) (a^4)).symm.trans
    (odd_verified a (mem_range.mpr hlt) ho)
  constructor
  · rintro ⟨s,hs,he⟩ ha
    have bound : ∀ u ∈ seeds, u ≤ 27 := by decide
    have hb := bound a ha
    apply (code.mp ⟨s,?_,he⟩) ha
    intro r hr
    obtain ⟨hrt,hra⟩ := hs r hr
    exact List.mem_filter.mpr ⟨root_pool hrt (by omega),decide_eq_true hra⟩
  · intro ha
    obtain ⟨s,hs,he⟩ := code.mpr ha
    refine ⟨s,fun r hr => ?_,he⟩
    obtain ⟨hro,hlt⟩ := List.mem_filter.mp (hs r hr)
    exact ⟨pool_root hro,of_decide_eq_true hlt⟩

#print axioms base_core
#print axioms base_odd
end QuarticGreedy
