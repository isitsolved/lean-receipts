import HarperTables

open Finset BigOperators

namespace SubsetSums153

/-! ### 512-bit SWAR popcount (15 GMP ops total) and exact equivalence to `popBits 64` -/

def SWAR_M1 : Nat := 4469269309980865699858008332735282042493121940197464459241187147907254676691182325600624766055634475896677286062162016951251294270648856648811216335361365
def SWAR_M2 : Nat := 2681561585988519419914804999641169225495873164118478675544712288744352806014709395360374859633380685538006371637297210170750776562389313989286729801216819
def SWAR_M4 : Nat := 788694584114270417622001470482696831028197989446611375160209496689515531180796880988345546950994319275884226952146238285514934283055680585084332294475535
def SWAR_M8 : Nat := 52170458871371973150093482483291230068013096578180518979469110675960171323243373450590950576524916061050707619402669458574917831953099493954994743214335
def SWAR_M16 : Nat := 204590034789694012353307774444279333600051359130119682272427885003765377738209307649376276770685945337453755370206546896372226791972939191980371542017

/-- 512-bit SWAR popcount in 15 GMP operations (zero recursion!). -/
def pop512SWAR (x : Nat) : Nat :=
  let x1 := x - ((x >>> 1) &&& SWAR_M1)
  let x2 := (x1 &&& SWAR_M2) + ((x1 >>> 2) &&& SWAR_M2)
  let x3 := (x2 + (x2 >>> 4)) &&& SWAR_M4
  let x4 := (x3 + (x3 >>> 8)) &&& SWAR_M8
  ((x4 * SWAR_M16) >>> 496) &&& 0xffff

private def pop8 (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
  ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1)

private def repByte (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => c + 256 * repByte c n

private def repWord (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => c + 65536 * repWord c n

private theorem SWAR_M1_eq : SWAR_M1 = repByte 0x55 64 := by decide +kernel
private theorem SWAR_M2_eq : SWAR_M2 = repByte 0x33 64 := by decide +kernel
private theorem SWAR_M4_eq : SWAR_M4 = repByte 0x0f 64 := by decide +kernel
private theorem SWAR_M8_eq : SWAR_M8 = repWord 0x00ff 32 := by decide +kernel
private theorem SWAR_M16_eq : SWAR_M16 = repWord 1 32 := by decide +kernel

private theorem pop8_swar_byte_ok :
    (List.range 256).all (fun b =>
      let b1 := b - ((b >>> 1) &&& 0x55)
      let b2 := (b1 &&& 0x33) + ((b1 >>> 2) &&& 0x33)
      let b3 := (b2 + (b2 >>> 4)) &&& 0x0f
      decide (((b >>> 1) &&& 0x55) ≤ b) &&
      decide (b1 < 256) &&
      decide (b2 < 256) &&
      decide (b3 == pop8 b) &&
      decide (pop8 b ≤ 8)) = true := by
  decide +kernel

private lemma land_add_mul_pow2 {a b c d k : Nat} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + 2 ^ k * b) &&& (c + 2 ^ k * d) = (a &&& c) + 2 ^ k * (b &&& d) := by
  have h1 : ∀ (u v : Nat), u < 2 ^ k → ∀ i,
      Nat.testBit (u + 2 ^ k * v) i = if i < k then Nat.testBit u i else Nat.testBit v (i - k) := by
    intro u v hu i
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    split_ifs with hik
    · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, show i + (k - i) = k by omega]
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have hge1 : 1 ≤ k - i := by omega
      have h2 : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := h2
      rw [ht, mul_assoc, Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, show k + (i - k) = i by omega]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hu, zero_add]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, h1 a b ha i, h1 c d hc i,
      h1 (a &&& c) (b &&& d) (Nat.lt_of_le_of_lt Nat.and_le_left ha) i]
  split_ifs <;> rw [Nat.testBit_and]

private lemma shiftRight_add_mul_pow2 {a b k r : Nat} (hr : r ≤ k) :
    (a + 2 ^ k * b) >>> r = (a >>> r) + 2 ^ (k - r) * b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by rw [← pow_add, show r + (k - r) = k by omega]
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r)]

private lemma byte_land_shift {a b c d r : Nat} (ha : a < 256) (hc : c < 256) (hr : r ≤ 8)
    (hmask : (c >>> (8 - r)) = 0) :
    ((a + 256 * b) >>> r) &&& (c + 256 * d) = ((a >>> r) &&& c) + 256 * ((b >>> r) &&& d) := by
  have ha' : a < 2 ^ 8 := ha
  have hc' : c < 2 ^ 8 := hc
  change ((a + 2 ^ 8 * b) >>> r) &&& (c + 2 ^ 8 * d) = ((a >>> r) &&& c) + 2 ^ 8 * ((b >>> r) &&& d)
  rw [shiftRight_add_mul_pow2 hr]
  have hsplit : (a >>> r) + 2 ^ (8 - r) * b =
      ((a >>> r) + 2 ^ (8 - r) * (b % 2 ^ r)) + 2 ^ 8 * (b / 2 ^ r) := by
    have hb := Nat.div_add_mod b (2 ^ r)
    have hpow : 2 ^ 8 = 2 ^ (8 - r) * 2 ^ r := by rw [← pow_add, show 8 - r + r = 8 by omega]
    calc (a >>> r) + 2 ^ (8 - r) * b
        = (a >>> r) + 2 ^ (8 - r) * (2 ^ r * (b / 2 ^ r) + b % 2 ^ r) := by rw [hb]
      _ = ((a >>> r) + 2 ^ (8 - r) * (b % 2 ^ r)) + 2 ^ 8 * (b / 2 ^ r) := by rw [hpow]; ring
  have hlo_lt : (a >>> r) + 2 ^ (8 - r) * (b % 2 ^ r) < 2 ^ 8 := by
    have h1 : a >>> r < 2 ^ (8 - r) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by rw [← pow_add, show 8 - r + r = 8 by omega]; exact ha')
    have h2 : b % 2 ^ r < 2 ^ r := Nat.mod_lt b (Nat.two_pow_pos r)
    have hpow : 2 ^ 8 = 2 ^ (8 - r) * 2 ^ r := by rw [← pow_add, show 8 - r + r = 8 by omega]
    have hmul : 2 ^ (8 - r) * (b % 2 ^ r) + 2 ^ (8 - r) ≤ 2 ^ 8 := by
      have : 2 ^ (8 - r) * (b % 2 ^ r + 1) ≤ 2 ^ (8 - r) * 2 ^ r := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one, ← hpow] at this; exact this
    omega
  rw [hsplit]
  change (((a >>> r) + 2 ^ (8 - r) * (b % 2 ^ r)) + 2 ^ 8 * (b / 2 ^ r)) &&& (c + 2 ^ 8 * d) =
    ((a >>> r) &&& c) + 2 ^ 8 * ((b >>> r) &&& d)
  rw [land_add_mul_pow2 hlo_lt hc', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  congr 1
  have hc_lt : c < 2 ^ (8 - r) := by
    by_contra hnot
    have hge : 2 ^ (8 - r) ≤ c := Nat.le_of_not_lt hnot
    have hdiv : 1 ≤ c / 2 ^ (8 - r) := Nat.div_pos hge (Nat.two_pow_pos _)
    rw [Nat.shiftRight_eq_div_pow] at hmask; omega
  have h1 : a >>> r < 2 ^ (8 - r) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by rw [← pow_add, show 8 - r + r = 8 by omega]; exact ha')
  have h := land_add_mul_pow2 (k := 8 - r) (a := a >>> r) (b := b % 2 ^ r) (c := c) (d := 0) h1 hc_lt
  rw [Nat.shiftRight_eq_div_pow] at h
  simpa using h

/-- Step 1-3: `x3` holds `pop8` of every byte of `x` in its corresponding byte position! -/
private def bytePopPack : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => pop8 (x % 256) + 256 * bytePopPack n (x / 256)

private lemma swar_x3_eq (n : Nat) : ∀ x < 2 ^ (8 * n),
    let x1 := x - ((x >>> 1) &&& repByte 0x55 n)
    let x2 := (x1 &&& repByte 0x33 n) + ((x1 >>> 2) &&& repByte 0x33 n)
    (x2 + (x2 >>> 4)) &&& repByte 0x0f n = bytePopPack n x := by
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; rfl
  | succ k ih =>
    intro x hx
    set b := x % 256
    set q := x / 256
    have hb : b < 256 := Nat.mod_lt x (by omega)
    have hq : q < 2 ^ (8 * k) := by
      have : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by rw [mul_add, pow_add]; norm_num
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hx_eq : x = b + 256 * q := by omega
    have hbyte := List.all_eq_true.mp pop8_swar_byte_ok b (List.mem_range.mpr hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbyte
    rcases hbyte with ⟨⟨⟨⟨hb_le, hb1_lt⟩, hb2_lt⟩, hb3_eq⟩, hpop_le⟩
    -- Step 1: x1 splits cleanly at byte 0!
    have hstep1 : (x >>> 1) &&& repByte 0x55 (k + 1) =
        ((b >>> 1) &&& 0x55) + 256 * ((q >>> 1) &&& repByte 0x55 k) := by
      rw [hx_eq, repByte]
      exact byte_land_shift hb (by omega) (by omega) (by decide)
    have hq1_le : (q >>> 1) &&& repByte 0x55 k ≤ q := by
      calc (q >>> 1) &&& repByte 0x55 k ≤ q >>> 1 := Nat.and_le_left
      _ ≤ q := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self q _
    set b1 := b - ((b >>> 1) &&& 0x55)
    set q1 := q - ((q >>> 1) &&& repByte 0x55 k)
    have hx1 : x - ((x >>> 1) &&& repByte 0x55 (k + 1)) = b1 + 256 * q1 := by
      rw [hstep1, hx_eq]; omega
    -- Step 2: x2 splits cleanly at byte 0!
    have hstep2a : (b1 + 256 * q1) &&& repByte 0x33 (k + 1) =
        (b1 &&& 0x33) + 256 * (q1 &&& repByte 0x33 k) := by
      rw [repByte]; exact land_add_mul_pow2 (k := 8) hb1_lt (by omega)
    have hstep2b : ((b1 + 256 * q1) >>> 2) &&& repByte 0x33 (k + 1) =
        ((b1 >>> 2) &&& 0x33) + 256 * ((q1 >>> 2) &&& repByte 0x33 k) := by
      rw [repByte]; exact byte_land_shift hb1_lt (by omega) (by omega) (by decide)
    set b2 := (b1 &&& 0x33) + ((b1 >>> 2) &&& 0x33)
    set q2 := (q1 &&& repByte 0x33 k) + ((q1 >>> 2) &&& repByte 0x33 k)
    have hx2 : (x - ((x >>> 1) &&& repByte 0x55 (k + 1)) &&& repByte 0x33 (k + 1)) +
        ((x - ((x >>> 1) &&& repByte 0x55 (k + 1))) >>> 2 &&& repByte 0x33 (k + 1)) = b2 + 256 * q2 := by
      rw [hx1, hstep2a, hstep2b]; ring
    -- Step 3: `(x2 + (x2 >>> 4)) &&& repByte 0x0f (k + 1)` splits cleanly at byte 0!
    have hstep3 : ((b2 + 256 * q2) + ((b2 + 256 * q2) >>> 4)) &&& repByte 0x0f (k + 1) =
        ((b2 + (b2 >>> 4)) &&& 0x0f) + 256 * ((q2 + (q2 >>> 4)) &&& repByte 0x0f k) := by
      have hsh4 : (b2 + 256 * q2) >>> 4 = (b2 >>> 4) + 2 ^ (8 - 4) * q2 :=
        shiftRight_add_mul_pow2 (k := 8) (by omega : 4 ≤ 8)
      rw [hsh4]
      -- Split `q2 = 16 * (q2 / 16) + q2 % 16`:
      have hq2_eq : q2 = 16 * (q2 / 16) + q2 % 16 := (Nat.div_add_mod q2 16).symm
      have hrearr : (b2 + 256 * q2) + ((b2 >>> 4) + 2 ^ (8 - 4) * q2) =
          ((b2 + (b2 >>> 4) + 16 * (q2 % 16)) % 256) + 256 * (q2 + q2 / 16 + (b2 + (b2 >>> 4) + 16 * (q2 % 16)) / 256) := by
        have h1 : 2 ^ (8 - 4) = 16 := by norm_num
        rw [h1]
        have hmod := Nat.div_add_mod (b2 + (b2 >>> 4) + 16 * (q2 % 16)) 256
        dsimp only [q2]; rw [Nat.add_mod]; omega
      -- Actually, even simpler: `(b2 + (b2 >>> 4) + 16 * (q2 % 16)) &&& 0x0f = (b2 + (b2 >>> 4)) &&& 0x0f`!
      -- Wait: what if `b2 + (b2 >>> 4)` overflows 256? Check: `b2 ≤ 0x44 + 0x44 = 0x88 = 136`, `b2 >>> 4 ≤ 8`, so `b2 + (b2 >>> 4) ≤ 144 < 256`!
      -- Wait: `16 * (q2 % 16)` CAN make `b2 + (b2 >>> 4) + 16 * (q2 % 16) ≥ 256` and carry into `q2`!!
      -- WAIT A SECOND!! CHECK IF `16 * (q2 % 16)` CAN CARRY INTO `q2`!!
      -- In `q2`, bit 0..3 of `q2` is at most 4 (`0x04`)! Because each nibble of `q2` is ≤ 4 (`pop4 ≤ 4`)!
      -- So `q2 % 16 ≤ 4`, `16 * (q2 % 16) ≤ 64`, and `b2 + (b2 >>> 4) + 64 ≤ 144 + 64 = 208 < 256`!! ZERO CARRY!!
      have hb2_bound : b2 ≤ 136 := by
        have h1 : b1 &&& 0x33 ≤ 0x33 := Nat.and_le_right
        have h2 : (b1 >>> 2) &&& 0x33 ≤ 0x33 := Nat.and_le_right
        omega
      have hq2_mod : q2 % 16 ≤ 6 := by
        have hq1_and : (q1 &&& repByte 0x33 k) % 16 ≤ 3 := by
          have : (q1 &&& repByte 0x33 k) % 16 = (q1 % 16) &&& (repByte 0x33 k % 16) := by
            have := Nat.and_two_pow_sub_one_eq_mod (q1 &&& repByte 0x33 k) 4
            have h1 := Nat.and_two_pow_sub_one_eq_mod q1 4
            have h2 := Nat.and_two_pow_sub_one_eq_mod (repByte 0x33 k) 4
            have h15 : (2 ^ 4 - 1 : Nat) = 15 := by norm_num
            rw [h15] at this h1 h2
            rw [← this, ← h1, ← h2]
            apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]; cases Nat.testBit q1 i <;> cases Nat.testBit (repByte 0x33 k) i <;> cases Nat.testBit 15 i <;> rfl
          have hr : repByte 0x33 k % 16 ≤ 3 := by
            cases k with
            | zero => simp [repByte]
            | succ k' => simp [repByte]; omega
          rw [this]; exact le_trans Nat.and_le_right hr
        have hq2_and : ((q1 >>> 2) &&& repByte 0x33 k) % 16 ≤ 3 := by
          have : ((q1 >>> 2) &&& repByte 0x33 k) % 16 = ((q1 >>> 2) % 16) &&& (repByte 0x33 k % 16) := by
            have := Nat.and_two_pow_sub_one_eq_mod ((q1 >>> 2) &&& repByte 0x33 k) 4
            have h1 := Nat.and_two_pow_sub_one_eq_mod (q1 >>> 2) 4
            have h2 := Nat.and_two_pow_sub_one_eq_mod (repByte 0x33 k) 4
            have h15 : (2 ^ 4 - 1 : Nat) = 15 := by norm_num
            rw [h15] at this h1 h2
            rw [← this, ← h1, ← h2]
            apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_and]
            cases Nat.testBit (q1 >>> 2) i <;> cases Nat.testBit (repByte 0x33 k) i <;> cases Nat.testBit 15 i <;> rfl
          have hr : repByte 0x33 k % 16 ≤ 3 := by
            cases k with
            | zero => simp [repByte]
            | succ k' => simp [repByte]; omega
          rw [this]; exact le_trans Nat.and_le_right hr
        dsimp only [q2]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hlo_lt : b2 + (b2 >>> 4) + 16 * (q2 % 16) < 256 := by
        have : b2 >>> 4 ≤ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
        omega
      have hre : (b2 + 256 * q2) + ((b2 >>> 4) + 2 ^ (8 - 4) * q2) =
          (b2 + (b2 >>> 4) + 16 * (q2 % 16)) + 256 * (q2 + (q2 >>> 4)) := by
        have h1 : 2 ^ (8 - 4) = 16 := by norm_num
        rw [h1, Nat.shiftRight_eq_div_pow]
        have : 2 ^ 4 = 16 := by norm_num
        rw [this]; omega
      rw [hre, repByte]
      change ((b2 + (b2 >>> 4) + 16 * (q2 % 16)) + 2 ^ 8 * (q2 + (q2 >>> 4))) &&& (0x0f + 2 ^ 8 * repByte 0x0f k) =
        ((b2 + (b2 >>> 4)) &&& 0x0f) + 2 ^ 8 * ((q2 + (q2 >>> 4)) &&& repByte 0x0f k)
      rw [land_add_mul_pow2 (k := 8) hlo_lt (by omega)]
      congr 1
      -- Show `(b2 + (b2 >>> 4) + 16 * (q2 % 16)) &&& 0x0f = (b2 + (b2 >>> 4)) &&& 0x0f`!
      have h15 : (0x0f : Nat) = 2 ^ 4 - 1 := by norm_num
      rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      have : (2 ^ 4 : Nat) = 16 := by norm_num
      rw [this, Nat.add_mul_mod_self_left]
    dsimp only
    rw [hx2, hstep3, hb3_eq, ih q hq, bytePopPack]

/-- Step 4: `x4` packs pairs of adjacent byte popcounts into 32 16-bit words! -/
private def wordPopPack : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (pop8 (x % 256) + pop8 ((x / 256) % 256)) + 65536 * wordPopPack n (x / 65536)

private lemma bytePopPack_two (k x : Nat) :
    bytePopPack (2 * (k + 1)) x =
      (pop8 (x % 256) + 256 * pop8 ((x / 256) % 256)) + 65536 * bytePopPack (2 * k) (x / 65536) := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, bytePopPack, bytePopPack]
  have hdiv : (x / 256) / 256 = x / 65536 := by rw [Nat.div_div_eq_div_mul]
  rw [hdiv]; ring

private lemma pop8_le_8 (b : Nat) : pop8 b ≤ 8 := by
  unfold pop8
  have h : ∀ t, (b >>> t) &&& 1 ≤ 1 := fun _ => Nat.and_le_right
  have h0 : b &&& 1 ≤ 1 := Nat.and_le_right
  have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
  omega

private lemma swar_x4_eq (n : Nat) : ∀ x,
    (bytePopPack (2 * n) x + (bytePopPack (2 * n) x >>> 8)) &&& repWord 0x00ff n = wordPopPack n x := by
  induction n with
  | zero => intro x; simp [bytePopPack, repWord, wordPopPack]
  | succ k ih =>
    intro x
    rw [bytePopPack_two, wordPopPack, repWord]
    set a0 := pop8 (x % 256)
    set a1 := pop8 ((x / 256) % 256)
    set Q := bytePopPack (2 * k) (x / 65536)
    have ha0 : a0 ≤ 8 := pop8_le_8 _
    have ha1 : a1 ≤ 8 := pop8_le_8 _
    have hQ_mod : Q % 256 ≤ 8 := by
      cases k with
      | zero => simp [Q, bytePopPack]
      | succ k' =>
        have h1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        simp only [Q, h1, bytePopPack]
        have : pop8 ((x / 65536) % 256) < 256 := lt_of_le_of_lt (pop8_le_8 _) (by omega)
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]; exact pop8_le_8 _
    have hsh : (a0 + 256 * a1 + 65536 * Q) >>> 8 = a1 + 256 * Q := by
      rw [Nat.shiftRight_eq_div_pow]
      have h28 : (2 ^ 8 : Nat) = 256 := by norm_num
      rw [h28]; omega
    have hre : (a0 + 256 * a1 + 65536 * Q) + (a1 + 256 * Q) =
        (a0 + a1 + 256 * (a1 + Q % 256)) + 65536 * (Q + (Q >>> 8)) := by
      rw [Nat.shiftRight_eq_div_pow]
      have h28 : (2 ^ 8 : Nat) = 256 := by norm_num
      rw [h28]
      have hdiv := Nat.div_add_mod Q 256; omega
    have hlo_lt : a0 + a1 + 256 * (a1 + Q % 256) < 2 ^ 16 := by omega
    rw [hsh, hre]
    change ((a0 + a1 + 256 * (a1 + Q % 256)) + 2 ^ 16 * (Q + (Q >>> 8))) &&& (0x00ff + 2 ^ 16 * repWord 0x00ff k) =
      (a0 + a1) + 2 ^ 16 * wordPopPack k (x / 65536)
    rw [land_add_mul_pow2 hlo_lt (by omega), ih (x / 65536)]
    congr 1
    have hff : (0x00ff : Nat) = 2 ^ 8 - 1 := by norm_num
    rw [hff, Nat.and_two_pow_sub_one_eq_mod]
    have : (2 ^ 8 : Nat) = 256 := by norm_num
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Step 5: multiplying `wordPopPack 32 x` by `repWord 1 32` and shifting right by 496 extracts the sum! -/
private def popBitsBytes : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => pop8 (x % 256) + popBitsBytes n (x / 256)

private lemma popBits_eq_popBitsBytes (n : Nat) : ∀ x, popBits n x = popBitsBytes n x := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    unfold popBits popBitsBytes
    by_cases hx : x = 0
    · subst hx
      have h0 : pop8 0 = 0 := by decide
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_mod, h0, Nat.zero_div, zero_add]
      clear ih
      induction k with
      | zero => rfl
      | succ k' ih' =>
        unfold popBitsBytes
        rw [Nat.zero_mod, Nat.zero_div, h0, zero_add, ← ih']
    · have hne : (x == 0) = false := beq_false_of_ne hx
      rw [if_neg (by simp [hne])]
      have hmask : x &&& 255 = x % 256 := by
        have : (255 : Nat) = 2 ^ 8 - 1 := by norm_num
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      have hsh : x >>> 8 = x / 256 := by rw [Nat.shiftRight_eq_div_pow]
      rw [hmask, hsh, ih (x / 256)]; rfl

private lemma wordPopPack_eq_sum (n : Nat) : ∀ x,
    wordPopPack n x = ∑ i ∈ Finset.range n, (pop8 ((x / 65536 ^ i) % 256) + pop8 (((x / 65536 ^ i) / 256) % 256)) * 65536 ^ i := by
  induction n with
  | zero => intro _; simp [wordPopPack]
  | succ k ih =>
    intro x
    rw [wordPopPack, ih (x / 65536), Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.div_div_eq_div_mul, pow_succ']; ring

private lemma popBitsBytes_two (n : Nat) : ∀ x,
    popBitsBytes (2 * n) x = ∑ i ∈ Finset.range n, (pop8 ((x / 65536 ^ i) % 256) + pop8 (((x / 65536 ^ i) / 256) % 256)) := by
  induction n with
  | zero => intro _; simp [popBitsBytes]
  | succ k ih =>
    intro x
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, popBitsBytes, popBitsBytes, Nat.div_div_eq_div_mul, ih (x / 65536), Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    rw [← add_assoc, add_comm (pop8 (x % 256) + pop8 ((x / 256) % 256))]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.div_div_eq_div_mul, pow_succ']

private lemma repWord_one_eq_sum (n : Nat) :
    repWord 1 n = ∑ j ∈ Finset.range n, 65536 ^ j := by
  induction n with
  | zero => simp [repWord]
  | succ k ih =>
    rw [repWord, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [pow_succ']

/-- Main theorem: `pop512SWAR x = popBits 64 x` for every 512-bit integer `x < 2 ^ 512`! -/
theorem pop512SWAR_eq (x : Nat) (hx : x < 2 ^ 512) : pop512SWAR x = popBits 64 x := by
  unfold pop512SWAR
  rw [SWAR_M1_eq, SWAR_M2_eq, SWAR_M4_eq, SWAR_M8_eq, SWAR_M16_eq]
  have hx3 := swar_x3_eq 64 x hx
  dsimp only at hx3 ⊢
  rw [hx3]
  have hx4 := swar_x4_eq 32 x
  have h64 : (64 : Nat) = 2 * 32 := by norm_num
  rw [h64, hx4, popBits_eq_popBitsBytes, popBitsBytes_two, wordPopPack_eq_sum, repWord_one_eq_sum]
  set a : Nat → Nat := fun i => pop8 ((x / 65536 ^ i) % 256) + pop8 (((x / 65536 ^ i) / 256) % 256)
  have ha_le : ∀ i, a i ≤ 16 := fun i => by
    dsimp only [a]
    have h1 := pop8_le_8 ((x / 65536 ^ i) % 256)
    have h2 := pop8_le_8 (((x / 65536 ^ i) / 256) % 256)
    omega
  set S := ∑ i ∈ Finset.range 32, a i
  have hS_le : S ≤ 512 := by
    calc S ≤ ∑ _i ∈ Finset.range 32, 16 := Finset.sum_le_sum (fun i _ => ha_le i)
    _ = 512 := by simp
  -- Expand `(∑_{i<32} a i * 65536^i) * (∑_{j<32} 65536^j)` into low (< 31), mid (= 31), high (> 31)!
  have hprod : (∑ i ∈ Finset.range 32, a i * 65536 ^ i) * (∑ j ∈ Finset.range 32, 65536 ^ j) =
      (∑ i ∈ Finset.range 32, a i * (∑ j ∈ Finset.range (31 - i), 65536 ^ (i + j))) +
      S * 65536 ^ 31 +
      65536 ^ 32 * (∑ i ∈ Finset.range 32, a i * (∑ j ∈ (Finset.range 32).filter (fun j => 31 - i < j), 65536 ^ (i + j - 32))) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range 32, 65536 ^ i * 65536 ^ j =
        (∑ j ∈ Finset.range (31 - i), 65536 ^ (i + j)) + 65536 ^ 31 +
        65536 ^ 32 * (∑ j ∈ (Finset.range 32).filter (fun j => 31 - i < j), 65536 ^ (i + j - 32)) := by
      have hpart1 : Finset.range 32 = Finset.range (31 - i) ∪ insert (31 - i) ((Finset.range 32).filter (fun j => 31 - i < j)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]; omega
      have hdisj1 : Disjoint (Finset.range (31 - i)) (insert (31 - i) ((Finset.range 32).filter (fun j => 31 - i < j))) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter] at hj1 hj2; omega
      have hnotmem : (31 - i) ∉ (Finset.range 32).filter (fun j => 31 - i < j) := by simp
      conv_lhs => rw [hpart1]
      rw [Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
      have hmid : 65536 ^ i * 65536 ^ (31 - i) = 65536 ^ 31 := by rw [← pow_add, show i + (31 - i) = 31 by omega]
      have hlow : ∑ j ∈ Finset.range (31 - i), 65536 ^ i * 65536 ^ j = ∑ j ∈ Finset.range (31 - i), 65536 ^ (i + j) :=
        Finset.sum_congr rfl (fun j _ => (pow_add 65536 i j).symm)
      have hhi : ∑ j ∈ (Finset.range 32).filter (fun j => 31 - i < j), 65536 ^ i * 65536 ^ j =
          65536 ^ 32 * ∑ j ∈ (Finset.range 32).filter (fun j => 31 - i < j), 65536 ^ (i + j - 32) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
        have hgt := (Finset.mem_filter.mp hj).2
        rw [← pow_add, ← pow_add, show 32 + (i + j - 32) = i + j by omega]
      rw [hmid, hlow, hhi]; ring
    rw [hsplit]; ring
  set L := ∑ i ∈ Finset.range 32, a i * (∑ j ∈ Finset.range (31 - i), 65536 ^ (i + j))
  set H := ∑ i ∈ Finset.range 32, a i * (∑ j ∈ (Finset.range 32).filter (fun j => 31 - i < j), 65536 ^ (i + j - 32))
  have hL_lt : L < 65536 ^ 31 := by
    have hinner : ∀ i < 32, ∑ j ∈ Finset.range (31 - i), 65536 ^ (i + j) ≤ 31 * 65536 ^ 30 := by
      intro i hi
      calc ∑ j ∈ Finset.range (31 - i), 65536 ^ (i + j)
          ≤ ∑ _j ∈ Finset.range (31 - i), 65536 ^ 30 := Finset.sum_le_sum (fun j hj => by
            rw [Finset.mem_range] at hj
            exact Nat.pow_le_pow_right (by omega : 1 ≤ 65536) (by omega))
        _ = (31 - i) * 65536 ^ 30 := by simp
        _ ≤ 31 * 65536 ^ 30 := Nat.mul_le_mul_right _ (by omega)
    calc L ≤ ∑ i ∈ Finset.range 32, 16 * (31 * 65536 ^ 30) :=
          Finset.sum_le_sum (fun i hi => Nat.mul_le_mul (ha_le i) (hinner i (Finset.mem_range.mp hi)))
      _ = 15872 * 65536 ^ 30 := by simp
      _ < 65536 * 65536 ^ 30 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 65536 ^ 31 := by ring
  rw [hprod]
  have h496 : (2 ^ 496 : Nat) = 65536 ^ 31 := by
    have : (65536 : Nat) = 2 ^ 16 := by norm_num
    rw [this, ← pow_mul]
  have h65536_32 : (65536 ^ 32 : Nat) = 65536 ^ 31 * 65536 := by rw [pow_succ]
  have hffff : (0xffff : Nat) = 2 ^ 16 - 1 := by norm_num
  rw [Nat.shiftRight_eq_div_pow, h496, h65536_32, hffff, Nat.and_two_pow_sub_one_eq_mod]
  have hdiv : (L + S * 65536 ^ 31 + 65536 ^ 31 * 65536 * H) / 65536 ^ 31 = S + 65536 * H := by
    have hre : L + S * 65536 ^ 31 + 65536 ^ 31 * 65536 * H = L + 65536 ^ 31 * (S + 65536 * H) := by ring
    rw [hre, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hL_lt, zero_add]
  rw [hdiv]
  have h16 : (2 ^ 16 : Nat) = 65536 := by norm_num
  rw [h16, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end SubsetSums153
