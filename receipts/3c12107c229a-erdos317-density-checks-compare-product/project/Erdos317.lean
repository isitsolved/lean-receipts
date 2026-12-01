import Mathlib

open Finset
namespace Erdos317Density

def scale (n : ℕ) := (Icc 1 n).lcm id

def signed (a : ℤ) := a = 0 ∨ a = 1 ∨ a = -1

def weight (n k : ℕ) : ℕ := scale n / k

def num (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ k ∈ Icc 1 n, f k*(weight n k : ℕ)
def value (n : ℕ) (f : ℕ → ℤ) : ℚ := ∑ k ∈ Icc 1 n, (f k : ℚ)/k

theorem scale_pos (n : ℕ) : 0 < scale n := by
  apply Nat.pos_of_ne_zero
  simp [scale, Finset.lcm_eq_zero_iff]

theorem scale_mul (n : ℕ) (f : ℕ → ℤ) :
    (num n f : ℚ) = (scale n : ℚ) * value n f := by
  unfold num value
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, weight]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hd : k ∣ scale n := Finset.dvd_lcm (f:=id) hk
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
  have he : (↑(scale n/k) : ℚ)*k = scale n := by exact_mod_cast Nat.div_mul_cancel hd
  field_simp
  linear_combination (f k : ℚ) * he

theorem single {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) (hlt : n < 2*p) (f : ℕ → ℤ) :
    (num n f : ZMod p) = (f p : ZMod p) * (↑(scale n/p) : ZMod p) := by
  unfold num
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, weight]
  apply Finset.sum_eq_single p
  · intro j hj hjp
    obtain ⟨hj0,hjn⟩ := Finset.mem_Icc.mp hj
    have hnd : ¬p ∣ j := by
      rintro ⟨a,ha⟩
      rcases a with _|_|a
      · simp at ha; omega
      · simp at ha; contradiction
      · have : 2*p ≤ j := by rw [ha]; nlinarith
        omega
    have hd : j ∣ scale n := Finset.dvd_lcm (f:=id) hj
    have hpd : p ∣ scale n := Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hp.one_le,hle⟩)
    rw [← Nat.div_mul_cancel hd] at hpd
    rw [(ZMod.natCast_eq_zero_iff ..).mpr ((hp.dvd_mul.mp hpd).resolve_right hnd),mul_zero]
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨hp.one_le,hle⟩)).elim

/-- Two projections onto the same three residues put a prime into a product of four factors. -/
theorem collision {K : Type*} [CommRing K] (r u v w i j : K)
    (hi : i=0 ∨ i=1 ∨ i=-1) (hj : j=0 ∨ j=1 ∨ j=-1)
    (ha : u=i*w) (hb : v=j*(r*w)) : u*v*((r*u)^2-v^2)=0 := by
  subst u v
  rcases hi with h|h|h <;> rcases hj with h'|h'|h' <;> rw [h,h'] <;> ring

theorem compare_num {n m p R : ℕ} (hp : p.Prime) (hn : p ≤ n) (hnm : n ≤ m)
    (hm : m < 2*p) (hR : scale m = R * scale n) (f g : ℕ → ℤ)
    (hf : signed (f p)) (hg : signed (g p)) :
    (p : ℤ) ∣ (num n f)*(num m g)*(((R : ℤ)*num n f)^2-(num m g)^2) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  have hpn : p ∣ scale n := Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hp.one_le,hn⟩)
  have he : scale m/p=R*(scale n/p) := by
    rw [hR,Nat.mul_div_assoc _ hpn]
  apply collision (r:=(R : ZMod p)) (w:=(↑(scale n/p) : ZMod p)) (i:=(f p : ZMod p)) (j:=(g p : ZMod p))
  · rcases hf with h|h|h <;> simp [h]
  · rcases hg with h|h|h <;> simp [h]
  · exact single hp hn (by omega) f
  · rw [single hp (hn.trans hnm) hm g,he,Nat.cast_mul]

def upperPrimes (n m : ℕ) := (Icc (m/2+1) n).filter Nat.Prime

theorem compare_product {n m R : ℕ} (hnm : n ≤ m) (hR : scale m = R * scale n)
    (f g : ℕ → ℤ) (hf : ∀ k ∈ Icc 1 n, signed (f k)) (hg : ∀ k ∈ Icc 1 m, signed (g k)) :
    ((∏ p ∈ upperPrimes n m, p : ℕ) : ℤ) ∣
      (num n f)*(num m g)*(((R : ℤ)*num n f)^2-(num m g)^2) := by
  apply Int.natCast_dvd.mpr
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hb
    exact Int.natCast_dvd.mp (compare_num hp hhi hnm (by omega) hR f g
      (hf p (Finset.mem_Icc.mpr ⟨hp.one_le,hhi⟩))
      (hg p (Finset.mem_Icc.mpr ⟨hp.one_le,hhi.trans hnm⟩)))

theorem strict_of_prime {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) (hlt : n < 2*p)
    (hw : (↑(scale n/p) : ZMod p) ≠ 1 ∧ (↑(scale n/p) : ZMod p) ≠ -1)
    (f : ℕ → ℤ) (hf : signed (f p)) (hnz : value n f ≠ 0) : 1/(scale n : ℚ) < |value n f| := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := single hp hle hlt f
  have hex : num n f ≠ 1 ∧ num n f ≠ -1 := by
    constructor <;> intro H <;> rw [H] at he <;>
      rcases hf with h|h|h <;> simp_all [eq_comm,neg_eq_iff_eq_neg]
  have hpos : (0 : ℚ) < scale n := by exact_mod_cast scale_pos n
  have hz : num n f ≠ 0 := by
    intro h
    have := scale_mul n f
    rw [h,Int.cast_zero] at this
    exact (mul_ne_zero hpos.ne' hnz) this.symm
  have htwo : 1 < |num n f| := by
    rcases le_total 0 (num n f) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  apply (div_lt_iff₀ hpos).mpr
  rw [← abs_of_pos hpos,← abs_mul,mul_comm,← scale_mul]
  exact_mod_cast htwo

def fastScale : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1).lcm (fastScale n)

theorem fastScale_eq (n : ℕ) : fastScale n = scale n := by
  induction n with
  | zero => simp [fastScale,scale]
  | succ n ih =>
    have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    unfold scale at ih ⊢
    rw [fastScale,ih,h,Finset.lcm_insert]
    rfl

def hasCheck (n : ℕ) : Bool :=
  let L := fastScale n
  (List.range' (n/2+1) (n-n/2)).any fun p =>
    decide (p.Prime ∧ p ≤ n ∧ n < 2*p ∧ (L/p)%p ≠ 1 ∧ (L/p)%p ≠ p-1)

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem block_5 : ∀ n ∈ Icc 5 29, hasCheck n = true := by decide +kernel
private theorem block_30 : ∀ n ∈ Icc 30 54, hasCheck n = true := by decide +kernel
private theorem block_55 : ∀ n ∈ Icc 55 79, hasCheck n = true := by decide +kernel
private theorem block_80 : ∀ n ∈ Icc 80 104, hasCheck n = true := by decide +kernel
private theorem block_105 : ∀ n ∈ Icc 105 129, hasCheck n = true := by decide +kernel
private theorem block_130 : ∀ n ∈ Icc 130 154, hasCheck n = true := by decide +kernel
private theorem block_155 : ∀ n ∈ Icc 155 179, hasCheck n = true := by decide +kernel
private theorem block_180 : ∀ n ∈ Icc 180 204, hasCheck n = true := by decide +kernel
private theorem block_205 : ∀ n ∈ Icc 205 229, hasCheck n = true := by decide +kernel
private theorem block_230 : ∀ n ∈ Icc 230 254, hasCheck n = true := by decide +kernel
private theorem block_255 : ∀ n ∈ Icc 255 279, hasCheck n = true := by decide +kernel
private theorem block_280 : ∀ n ∈ Icc 280 304, hasCheck n = true := by decide +kernel
private theorem block_305 : ∀ n ∈ Icc 305 329, hasCheck n = true := by decide +kernel
private theorem block_330 : ∀ n ∈ Icc 330 354, hasCheck n = true := by decide +kernel
private theorem block_355 : ∀ n ∈ Icc 355 379, hasCheck n = true := by decide +kernel
private theorem block_380 : ∀ n ∈ Icc 380 404, hasCheck n = true := by decide +kernel
private theorem block_405 : ∀ n ∈ Icc 405 429, hasCheck n = true := by decide +kernel
private theorem block_430 : ∀ n ∈ Icc 430 454, hasCheck n = true := by decide +kernel
private theorem block_455 : ∀ n ∈ Icc 455 479, hasCheck n = true := by decide +kernel
private theorem block_480 : ∀ n ∈ Icc 480 500, hasCheck n = true := by decide +kernel

theorem check_500 : ∀ n ∈ Icc 5 500, hasCheck n = true := by
  intro n hn
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
  by_cases h_29 : n ≤ 29
  · exact block_5 n (Finset.mem_Icc.mpr ⟨by omega,h_29⟩)
  by_cases h_54 : n ≤ 54
  · exact block_30 n (Finset.mem_Icc.mpr ⟨by omega,h_54⟩)
  by_cases h_79 : n ≤ 79
  · exact block_55 n (Finset.mem_Icc.mpr ⟨by omega,h_79⟩)
  by_cases h_104 : n ≤ 104
  · exact block_80 n (Finset.mem_Icc.mpr ⟨by omega,h_104⟩)
  by_cases h_129 : n ≤ 129
  · exact block_105 n (Finset.mem_Icc.mpr ⟨by omega,h_129⟩)
  by_cases h_154 : n ≤ 154
  · exact block_130 n (Finset.mem_Icc.mpr ⟨by omega,h_154⟩)
  by_cases h_179 : n ≤ 179
  · exact block_155 n (Finset.mem_Icc.mpr ⟨by omega,h_179⟩)
  by_cases h_204 : n ≤ 204
  · exact block_180 n (Finset.mem_Icc.mpr ⟨by omega,h_204⟩)
  by_cases h_229 : n ≤ 229
  · exact block_205 n (Finset.mem_Icc.mpr ⟨by omega,h_229⟩)
  by_cases h_254 : n ≤ 254
  · exact block_230 n (Finset.mem_Icc.mpr ⟨by omega,h_254⟩)
  by_cases h_279 : n ≤ 279
  · exact block_255 n (Finset.mem_Icc.mpr ⟨by omega,h_279⟩)
  by_cases h_304 : n ≤ 304
  · exact block_280 n (Finset.mem_Icc.mpr ⟨by omega,h_304⟩)
  by_cases h_329 : n ≤ 329
  · exact block_305 n (Finset.mem_Icc.mpr ⟨by omega,h_329⟩)
  by_cases h_354 : n ≤ 354
  · exact block_330 n (Finset.mem_Icc.mpr ⟨by omega,h_354⟩)
  by_cases h_379 : n ≤ 379
  · exact block_355 n (Finset.mem_Icc.mpr ⟨by omega,h_379⟩)
  by_cases h_404 : n ≤ 404
  · exact block_380 n (Finset.mem_Icc.mpr ⟨by omega,h_404⟩)
  by_cases h_429 : n ≤ 429
  · exact block_405 n (Finset.mem_Icc.mpr ⟨by omega,h_429⟩)
  by_cases h_454 : n ≤ 454
  · exact block_430 n (Finset.mem_Icc.mpr ⟨by omega,h_454⟩)
  by_cases h_479 : n ≤ 479
  · exact block_455 n (Finset.mem_Icc.mpr ⟨by omega,h_479⟩)
  exact block_480 n (Finset.mem_Icc.mpr ⟨by omega,hhi⟩)

theorem strict_500 (n : ℕ) (hn : n ∈ Icc 5 500) (f : ℕ → ℤ)
    (hf : ∀ k ∈ Icc 1 n, signed (f k)) (hnz : value n f ≠ 0) : 1/(scale n : ℚ) < |value n f| := by
  have hc := check_500 n hn
  unfold hasCheck at hc
  obtain ⟨p,_,h⟩ := List.any_eq_true.mp hc
  obtain ⟨hp,hle,hlt,hplus,hminus⟩ := of_decide_eq_true h
  rw [fastScale_eq] at hplus hminus
  letI : Fact p.Prime := ⟨hp⟩
  apply strict_of_prime hp hle hlt _ f (hf p (Finset.mem_Icc.mpr ⟨hp.one_le,hle⟩)) hnz
  constructor
  · intro he
    apply hplus
    simpa [ZMod.val_natCast,ZMod.val_one'' hp.ne_one] using congrArg ZMod.val he
  · intro he
    apply hminus
    cases p with
    | zero => exact (Nat.not_prime_zero hp).elim
    | succ k => simpa [ZMod.val_natCast,ZMod.val_neg_one] using congrArg ZMod.val he

#print axioms compare_num
#print axioms compare_product
#print axioms strict_500
end Erdos317Density
