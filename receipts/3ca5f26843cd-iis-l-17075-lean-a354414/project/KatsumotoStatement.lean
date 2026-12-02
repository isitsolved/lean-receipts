import KatsumotoLucas
import KatsumotoCoin

namespace Katsumoto

open Nat (fib)

private theorem little {n x : ℕ} (hx : 0 < x) (hxn : x ≤ n) : Reached n x := by
  exact ⟨0,x,x,hx,le_rfl,hxn,by simp⟩

/-- All the earlier Fibonacci strips are completely covered. -/
private theorem earlierStrips {n x : ℕ} (hx : 0 < x) : ∀ k, fib k ≤ n → x ≤ n*fib k → Reached n x
  | 0, _, h => by simp at h; omega
  | 1, _, h => little hx (by simpa using h)
  | 2, _, h => little hx (by simpa [Nat.fib] using h)
  | k+3, hn, hh => by
    by_cases hl : x ≤ n*fib (k+2)
    · exact earlierStrips hx (k+2) ((Nat.fib_le_fib_succ).trans hn) hl
    · apply (strip_gap (l:=k+2) (by omega) (by omega) hh).mpr
      intro ⟨s,t,hs⟩
      have ha : 0 < (fib (k+2):ℤ) := by exact_mod_cast Nat.fib_pos.mpr (show 0 < k+2 by omega)
      have hbn : (fib (k+3):ℤ)≤n := by exact_mod_cast hn
      have hh' : (x:ℤ) ≤ (n:ℤ)*fib (k+3) := by exact_mod_cast hh
      change (x:ℤ) - cut n (fib (k+2)) (fib (k+3)) = _ at hs
      unfold cut at hs
      nlinarith [mul_nonneg (sub_nonneg.mpr hbn) ha.le,
        mul_nonneg ha.le (Nat.cast_nonneg s : 0 ≤ (s:ℤ)),
        mul_nonneg (Nat.cast_nonneg (fib (k+3)) : 0 ≤ (fib (k+3):ℤ))
          (Nat.cast_nonneg t : 0 ≤ (t:ℤ))]

/-- A354414, for every pair of consecutive Fibonacci numbers bracketing the seed bound. -/
theorem leastMissing_formula {n k : ℕ} (hk : 2 ≤ k) (ha : fib k ≤ n) (hb : n < fib (k+1)) :
    (leastMissing n : ℤ) = cut n (fib k) (fib (k+1)) := by
  by_cases hn : 2 ≤ n
  · let m := cut n (fib k) (fib (k+1))
    have hbpos : 0 < (fib (k+1) : ℤ) := by exact_mod_cast Nat.fib_pos.mpr (show 0 < k+1 by omega)
    have ha' : (fib k:ℤ)≤n := by exact_mod_cast ha
    have big : (n:ℤ)*fib k < m := by
      dsimp [m,cut]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha') hbpos.le,
        (Nat.cast_nonneg (fib k) : 0 ≤ (fib k:ℤ))]
    have hpos : 0 < m := lt_of_le_of_lt (by positivity) big
    have hto : (m.toNat : ℤ)=m := Int.toNat_of_nonneg hpos.le
    have hgt : n*fib k < m.toNat := by exact_mod_cast big.trans_eq hto.symm
    have ht : leastMissing n=m.toNat := by
      apply leastMissing_eq (by omega)
      · intro h
        have := (critical hn hk ha hb hgt (by exact hto.le)).mp h
        omega
      · intro x hx hxm
        by_cases hl : x ≤ n*fib k
        · exact earlierStrips hx k ha hl
        · have hlt : (x:ℤ) < m := by omega
          exact (critical hn hk ha hb (by omega) hlt.le).mpr hlt
    rw [ht, hto]
  · have htwo : fib 2 ≤ fib k := Nat.fib_mono hk
    have hfk : 1 ≤ fib k := by simpa [Nat.fib] using htwo
    have hn' : n=1 := by omega
    have hkeq : k=2 := by
      by_contra! hk'
      have h3 := Nat.fib_mono (show 3 ≤ k by omega)
      change 2 ≤ fib k at h3
      omega
    subst n k
    rw [leastMissing_one]
    decide

/-- Katsumoto's conjecture on the first differences of the least missing integer. -/
theorem first_difference {n k : ℕ} (hk : 2 ≤ k) (ha : fib k ≤ n) (hb : n < fib (k+1)) :
    (leastMissing n : ℤ) - leastMissing (n-1) = fib (k+2) := by
  have hn : 0 < n := (Nat.fib_pos.mpr (by omega : 0 < k)).trans_le ha
  have hn' : ((n-1:ℕ):ℤ)=(n:ℤ)-1 := by omega
  rw [leastMissing_formula hk ha hb, Nat.fib_add_two]
  by_cases h : fib k < n
  · rw [leastMissing_formula hk (by omega : fib k ≤ n-1) (by omega), cut,cut,hn']
    push_cast
    ring
  · have hnre : n=fib k := by omega
    by_cases h2 : k=2
    · subst k
      norm_num [Nat.fib] at hnre
      subst n
      rw [leastMissing_zero]
      decide
    · obtain ⟨p,rfl⟩ : ∃ p, k=p+1 := ⟨k-1,by omega⟩
      have hp : 2 ≤ p := by omega
      have hau : fib p < n := (Nat.fib_lt_fib_succ hp).trans_eq hnre.symm
      rw [leastMissing_formula hp (by omega : fib p ≤ n-1) (by omega)]
      have hrec : (fib (p+1+1):ℤ) = (fib p:ℤ)+fib (p+1) := by exact_mod_cast (@Nat.fib_add_two p)
      simp only [cut,hn',Nat.cast_add]
      rw [hnre,hrec]
      ring

/-- The consecutive indices carrying the difference `F(k+2)` number `F(k-1)`. -/
theorem run_length {k : ℕ} (hk : 2 ≤ k) :
    (Finset.Ico (fib k) (fib (k+1))).card = fib (k-1) := by
  obtain ⟨p,rfl⟩ : ∃ p, k=p+1 := ⟨k-1,by omega⟩
  rw [Nat.card_Ico, Nat.add_sub_cancel, show fib (p+1+1) = fib p + fib (p+1) from Nat.fib_add_two]
  omega

/-- Every positive seed bound has a bracketing pair of consecutive Fibonacci numbers. -/
theorem exists_bracket : ∀ n : ℕ, 0 < n → ∃ k, 2 ≤ k ∧ fib k ≤ n ∧ n < fib (k+1)
  | 0, h => by omega
  | 1, _ => ⟨2, by decide, by decide, by decide⟩
  | n+2, _ => by
    obtain ⟨k,hk,ha,hb⟩ := exists_bracket (n+1) (by omega)
    by_cases h : n+2 < fib (k+1)
    · exact ⟨k,hk,by omega,h⟩
    · have he : n+2 = fib (k+1) := by omega
      exact ⟨k+1,by omega,he.ge,he.trans_lt (Nat.fib_lt_fib_succ (by omega))⟩

/-- The exact level set of each predicted difference. -/
theorem difference_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    (leastMissing n : ℤ) - leastMissing (n-1) = fib (k+2) ↔ fib k ≤ n ∧ n < fib (k+1) := by
  constructor
  · intro he
    obtain ⟨j,hj,ha,hb⟩ := exists_bracket n hn
    have hFib : fib (j+2) = fib (k+2) := by
      exact_mod_cast (first_difference hj ha hb).symm.trans he
    have hjk := Nat.fib_add_two_strictMono.injective hFib
    exact hjk ▸ ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact first_difference hk ha hb

theorem A354414 {n k : ℕ} (hk : 2 ≤ k) (ha : fib k ≤ n) (hb : n < fib (k+1)) :
    leastMissing n = (n+1)*fib (k+2) - fib k*fib (k+1) := by
  have he := leastMissing_formula hk ha hb
  unfold cut at he
  have eq : leastMissing n + fib k*fib (k+1) = (n+1)*(fib k+fib (k+1)) := by
    exact_mod_cast (show (leastMissing n : ℤ)+(fib k:ℤ)*fib (k+1) =
        ((n:ℤ)+1)*((fib k:ℤ)+fib (k+1)) by linarith)
  rw [Nat.fib_add_two,← eq,Nat.add_sub_cancel]

#print axioms A354414
#print axioms difference_iff
#print axioms leastMissing_formula
#print axioms first_difference
#print axioms run_length
end Katsumoto
