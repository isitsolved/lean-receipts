import HMatrixDefs
import Mathlib.Tactic.Ring

/-! Cancellation and congruence lemmas for the exact power of two. -/
namespace Han.Exact

theorem zero_iff {a : ℤ} : Exact 0 a ↔ ¬ 2 ∣ a := by
  unfold Exact
  simp only [pow_zero, one_mul]
  constructor
  · rintro ⟨k,hk⟩
    omega
  · intro h
    exact ⟨a / 2,by omega⟩

theorem mul {e f : ℕ} {a b : ℤ} (ha : Exact e a) (hb : Exact f b) : Exact (e+f) (a*b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨2*u*v+u+v, ?_⟩
  rw [pow_add]
  ring

theorem iff_dvd {e : ℕ} {a : ℤ} : Exact e a ↔ (2:ℤ)^(e+1) ∣ a - 2^e := by
  rw [pow_succ]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,by ring⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [← sub_add_cancel a (2^e), hk]; ring⟩

theorem odd_mul {e : ℕ} {a b : ℤ} (ha : Exact 0 a) : Exact e (a*b) ↔ Exact e b := by
  constructor
  · induction e generalizing b with
    | zero =>
      intro hab
      rw [zero_iff] at hab ⊢
      exact fun hb => hab (dvd_mul_of_dvd_right hb a)
    | succ e ih =>
      rintro ⟨k,hk⟩
      rw [pow_succ] at hk
      have he : 2 ∣ a*b := ⟨2^e*(2*k+1),by rw [hk]; ring⟩
      have hb : 2 ∣ b := by
        by_contra h
        have q := mul ha (zero_iff.mpr h)
        exact (zero_iff.mp q) he
      obtain ⟨u,rfl⟩ := hb
      have H : Exact e (a*u) := by
        refine ⟨k, mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide) ?_⟩
        calc 2*(a*u) = a*(2*u) := by ring
             _ = _ := hk.trans (by ring)
      obtain ⟨v,hv⟩ := ih H
      exact ⟨v,by rw [hv,pow_succ]; ring⟩
  · intro hb
    simpa only [zero_add] using mul ha hb

theorem pow_odd {a : ℤ} (ha : Exact 0 a) (n : ℕ) : Exact 0 (a^n) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih => rw [pow_succ]; exact mul ih ha

theorem change {e : ℕ} {a b : ℤ} (ha : Exact e a)
    (h : (2:ℤ)^(e+1) ∣ a - b) : Exact e b := by
  rw [iff_dvd] at ha ⊢
  have h' : b - 2^e = (a - 2^e) - (a-b) := by ring
  rw [h']
  exact dvd_sub ha h

end Han.Exact
