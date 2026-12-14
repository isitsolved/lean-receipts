import PrimeMultiples

/-! Finite version of the small-ratio argument in section 6 of
Finiteness-Trinomials. The real approximation, trace congruences and
product bound are inputs. The conclusion does not assume a rank relation. -/

namespace Trinomial.FiniteRank
open Trinomial.PrimeMultiples

theorem int_small {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
  have hc : |z| < 1 := by exact_mod_cast hz
  have := abs_lt.mp hc
  omega

theorem det_zero (x y u v : ℤ) (a B ε : ℝ)
    (hB : 0 ≤ B) (hs : 4*B*ε < 1)
    (hx : |(x : ℝ)| ≤ B) (hy : |(y : ℝ)| ≤ B)
    (hu : |(u : ℝ) - a*x| ≤ 2*ε)
    (hv : |(v : ℝ) - a*y| ≤ 2*ε) :
    x*v = y*u := by
  apply sub_eq_zero.mp
  apply int_small
  push_cast
  have f : ∀ (b r : ℝ), |b| ≤ B → |r| ≤ 2*ε → |b*r| ≤ B*(2*ε) := by
    intro b r hb hr
    rw [abs_mul]
    exact mul_le_mul hb hr (abs_nonneg r) hB
  rw [show (x : ℝ)*v-y*u = x*((v : ℝ)-a*y)-y*((u : ℝ)-a*x) by ring]
  apply lt_of_le_of_lt (abs_sub _ _)
  have h := add_le_add (f _ _ hx hv) (f _ _ hy hu)
  exact lt_of_le_of_lt h (by linarith)

theorem first_zero (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D Y : ℕ → ℤ) (a t ε : ℝ) (B : ℕ)
    (hB : 1 ≤ B) (he' : 2*ε < 1) (hs : 4*(B : ℝ)*ε < 1)
    (hg : ∀ p ∈ P, (p : ℤ) ∣ D p - D 1)
    (hy : ∀ p ∈ P, (p : ℤ) ∣ Y p)
    (hsize : B*(Y 1).natAbs < modulus P)
    (hb : ∀ p ∈ P, (D p-D 1).natAbs ≤ B)
    (hf1 : |(Y 1 : ℝ)-a*(D 1-t)| ≤ ε)
    (hf : ∀ p ∈ P, |(Y p : ℝ)-a*(D p-t)| ≤ ε) :
    Y 1 = 0 := by
  have hd (p : ℕ) (h : p ∈ P) :
      |((Y p-Y 1 : ℤ) : ℝ)-a*((D p-D 1 : ℤ) : ℝ)| ≤ 2*ε := by
    push_cast
    rw [show (Y p : ℝ)-Y 1-a*(D p-D 1) =
        (Y p-a*((D p : ℝ)-t))-(Y 1-a*((D 1 : ℝ)-t)) by ring]
    exact le_trans (abs_sub _ _) (by linarith [hf p h])
  by_cases h : ∀ p ∈ P, D p-D 1 = 0
  · apply primes_force_zero P hp
    · intro p hP
      have hi := hd p hP
      rw [h p hP, Int.cast_zero, mul_zero, sub_zero] at hi
      have hy' := sub_eq_zero.mp (int_small (lt_of_le_of_lt hi he'))
      rw [← hy']
      exact hy p hP
    · exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hB) hsize
  push Not at h
  obtain ⟨q,hq,hne⟩ := h
  have hc (p : ℕ) (h : p ∈ P) : |((D p-D 1 : ℤ) : ℝ)| ≤ B := by
    have ha := hb p h
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs]
    exact_mod_cast ha
  have ht : (D q-D 1)*Y 1 = 0 := by
    apply primes_force_zero P hp
    · intro p hP
      have eq := det_zero _ _ _ _ a B ε (Nat.cast_nonneg _) hs (hc q hq)
        (hc p hP) (hd q hq) (hd p hP)
      have div := dvd_sub (dvd_mul_of_dvd_right (hy p hP) (D q-D 1))
        (dvd_mul_of_dvd_left (hg p hP) (Y q-Y 1))
      rw [← eq] at div
      rw [show (D q-D 1)*Y p - (D q-D 1)*(Y p-Y 1) = (D q-D 1)*Y 1 by ring] at div
      exact div
    · rw [Int.natAbs_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hb q hq)) hsize
  exact (mul_eq_zero.mp ht).resolve_left hne

/-- If Y(1) vanishes, the approximation pins down D(1), and then S(1). -/
theorem pin_down (D S Y : ℤ) (a t ε : ℝ)
    (hy : Y = 0) (hid : Y = 2*S-D) (ha : 1 ≤ a)
    (ht : 0 ≤ t) (hm : t+ε < 1)
    (hf : |(Y : ℝ)-a*(D-t)| ≤ ε) : D = 0 ∧ S = 0 := by
  rw [hy, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < a)] at hf
  have h : |(D : ℝ)-t| ≤ ε := le_trans
    (le_mul_of_one_le_left (abs_nonneg _) ha) hf
  have hd : D = 0 := by
    apply int_small
    have hi := abs_le.mp h
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨hd, by omega⟩

theorem trace_zero (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D Y : ℕ → ℤ) (a t ε : ℝ) (B : ℕ)
    (hB : 1 ≤ B) (he' : 2*ε < 1) (hs : 4*(B : ℝ)*ε < 1)
    (hg : ∀ p ∈ P, (p : ℤ) ∣ D p - D 1)
    (hy : ∀ p ∈ P, (p : ℤ) ∣ Y p)
    (hsize : B*(Y 1).natAbs < modulus P)
    (hb : ∀ p ∈ P, (D p-D 1).natAbs ≤ B)
    (hf1 : |(Y 1 : ℝ)-a*(D 1-t)| ≤ ε)
    (hf : ∀ p ∈ P, |(Y p : ℝ)-a*(D p-t)| ≤ ε)
    (S₁ : ℤ) (hid : Y 1 = 2*S₁-D 1) (ha : 1 ≤ a)
    (ht : 0 ≤ t) (hm : t+ε < 1) :
    D 1 = 0 ∧ S₁ = 0 := by
  have hy1 := first_zero P hp D Y a t ε B hB he' hs hg hy hsize hb hf1 hf
  exact pin_down _ _ _ _ _ _ hy1 hid ha ht hm hf1

#print axioms int_small
#print axioms det_zero
#print axioms first_zero
#print axioms pin_down
#print axioms trace_zero

end Trinomial.FiniteRank
