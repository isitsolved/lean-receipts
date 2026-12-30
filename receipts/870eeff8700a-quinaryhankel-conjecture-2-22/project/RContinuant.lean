import RContState

/-! The extra factor of two in the shifted determinant has no eventual period. -/
namespace FiveHan

theorem extra_five (n : ℕ) : extra (5*n) = extra n := by
  unfold extra
  rw [D_five]

theorem extra_five_two (n : ℕ) (hn : 1 ≤ n) : extra (5*n+2) = extra n := by
  unfold extra
  rw [D_five_two n hn]

private lemma translate_extra {p N : ℕ} (h : ∀ n ≥ N, extra (n+p) = extra n)
    (n : ℕ) (hn : N ≤ n) (k : ℕ) : extra (n+k*p) = extra n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ←Nat.add_assoc, h _ (by omega), ih]

/-- With 5 not dividing the step, a forward progression hits a multiple of 5. -/
private lemma hit_five (n p : ℕ) (hp : ¬ 5 ∣ p) : ∃ k : ℕ, 5 ∣ n+k*p := by
  have hi : ∃ j : ℕ, 5 ∣ 1+j*p := by
    have h : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    rcases h with h | h | h | h
    · exact ⟨4, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨j,hj⟩ := hi
  refine ⟨n*j, ?_⟩
  rw [show n + n*j*p = n*(1+j*p) by ring]
  exact dvd_mul_of_dvd_right hj n

private lemma period_two {p N : ℕ} (hp : 0 < p) (h : ∀ n ≥ N, extra (n+p) = extra n) :
    ∀ n ≥ N+1, extra (n+2) = extra n := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hd : 5 ∣ p
    · obtain ⟨q,rfl⟩ := hd
      apply ih q (by omega) (by omega)
      intro n hn
      have e := h (5*n) (by omega)
      rw [← Nat.mul_add, extra_five, extra_five] at e
      exact e
    intro n hn
    obtain ⟨k,q,hq⟩ := hit_five n p hd
    have he := translate_extra h n (by omega) k
    have hf := translate_extra h (n+2) (by omega) k
    rw [hq, extra_five] at he
    rw [show n+2+k*p = 5*q+2 by omega, extra_five_two q (by omega)] at hf
    exact hf.symm.trans he

private lemma large_witness (N : ℕ) :
    ∃ k : ℕ, N < k ∧ extra (2*k) = 1 ∧ extra (4*k) = 0 := by
  induction N with
  | zero =>
    obtain ⟨_, _, h₂, _, h₄, _⟩ := D_base
    refine ⟨1, by decide, ?_⟩
    change extra 2 = 1 ∧ extra 4 = 0
    unfold extra
    rw [h₂, h₄]
    decide
  | succ N ih =>
    obtain ⟨k,hk,h₂,h₄⟩ := ih
    refine ⟨5*k, by omega, ?_⟩
    rw [show 2*(5*k) = 5*(2*k) by omega, show 4*(5*k) = 5*(4*k) by omega,
      extra_five, extra_five]
    exact ⟨h₂,h₄⟩

theorem extra_nonperiodic :
    ¬ ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N, extra (n+p) = extra n := by
  rintro ⟨p,N,hp,h⟩
  obtain ⟨k,hk,h₂,h₄⟩ := large_witness N
  have he := translate_extra (period_two hp h) (2*k) (by omega) k
  rw [show 2*k+k*2=4*k by omega, h₂,h₄] at he
  contradiction

end FiveHan
