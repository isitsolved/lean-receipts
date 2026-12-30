import RJacShift

/-! Orthogonality is proved by a recurrence on the column index. -/
namespace BinaryHan.Jacobi

noncomputable section
variable {c : ℝ} {f w b : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

/-- The combination at twice the index decimates to the original row. -/
theorem double_row (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    T w r n (2*k) = 2*r n k ∧
    T w r n (2*k+1) = r n (k+1) + c*r n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n
      constructor
      · rw [T_two law hr, hr.two,
          show 2*k+4=2*(k+2) by omega, show 2*k+2=2*(k+1) by omega,
          hf.even, hf.even, hf.even]
        ring
      · rw [T_two law hr, hr.two, hr.two,
          show 2*k+1+4=2*(k+2)+1 by omega, show 2*k+1+2=2*(k+1)+1 by omega,
          hf.odd, hf.odd, hf.odd]
        ring
    by_cases h3 : n = 3
    · subst n
      have q := ih 2 (by decide) (by decide) k
      have t := ih 2 (by decide) (by decide) (k+1)
      constructor
      · rw [T_three law hr, hr.three, show 2*k+2=2*(k+1) by omega,
          t.1, q.1, hf.even]
        ring
      · rw [T_three law hr, hr.three, hr.three, show 2*k+1+2=2*(k+1)+1 by omega,
          t.2, q.2, hf.odd]
        ring
    obtain ⟨m, rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
    have h : 3 ≤ m := by omega
    have q := ih m (by omega) (by omega) k
    have t := ih m (by omega) (by omega) (k+1)
    have v := ih (m-1) (by omega) (by omega) k
    constructor
    · rw [T_step law hr m h, hr.step m h, show 2*k+2=2*(k+1) by omega, t.1, q.1, v.1]
      ring
    · rw [T_step law hr m h, hr.step m h, hr.step m h, show 2*k+1+2=2*(k+1)+1 by omega,
        t.2, q.2, v.2]
      ring

lemma row_two_initial (hf : Moments c f) (hr : Rows c f w b r) :
    r 2 0 = 0 ∧ r 2 1 = 0 ∧ r 2 2 = -4*(c-1) := by
  have h2 : f 2 = 2 := by
    rw [show 2=2*1 by decide, hf.even, hf.one, mul_one]
  have h3 : f 3 = 2 + c := by
    rw [show 3=2*1+1 by decide, hf.odd, show 1+1=2 by decide, h2, hf.one, mul_one]
  have h4 : f 4 = 4 := by
    rw [show 4=2*2 by decide, hf.even, h2]
    norm_num
  simp only [hr.two]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hf.zero, hf.one, h2, h3, h4]
  <;> ring

lemma first_column (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (n : ℕ) (hn : 2 ≤ n) : r n 0 = 0 := by
  obtain ⟨h20, h21, _⟩ := row_two_initial hf hr
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · exact h2 ▸ h20
    by_cases h3 : n = 3
    · subst n
      simp [hr.three, h20, h21, hf.zero]
    obtain ⟨m, hm, hcase⟩ : ∃ m, 2 ≤ m ∧ (n=2*m ∨ n=2*m+1) :=
      ⟨n/2, by omega, by omega⟩
    have q := double_row hf law hr m hm 0
    change r (2*m) 0 + (2-w m)*r (2*m-1) 0 = 2*r m 0 ∧
      r (2*m) 1 + (2-w m)*r (2*m-1) 1 = r m 1 + c*r m 0 at q
    rcases hcase with h | h
    · subst n
      have t := q.1
      rw [ih (2*m-1) (by omega) (by omega), ih m (by omega) hm] at t
      simpa using t
    · subst n
      have small (i : ℕ) (hi : 2 ≤ i) (hi' : i < 2*m) : r i 1 = 0 := by
        by_cases hi2 : i=2
        · exact hi2 ▸ h21
        have a := hr.step i (by omega) 0
        rw [ih (i+1) (by omega) (by omega), ih i (by omega) hi,
          ih (i-1) (by omega) (by omega)] at a
        simpa using a.symm
      have a := q.2
      rw [small (2*m-1) (by omega) (by omega), small m hm (by omega),
        ih m (by omega) hm] at a
      have h1 : r (2*m) 1 = 0 := by simpa using a
      rw [hr.step (2*m) (by omega), ih (2*m) (by omega) (by omega),
        ih (2*m-1) (by omega) (by omega)]
      simp [h1]

/-- All entries strictly below the main diagonal vanish after the initial pair of rows. -/
theorem lower_zero (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) : r n k = 0 := by
  induction k generalizing n with
  | zero => exact first_column hf law hr n hn
  | succ k ih =>
    by_cases h : n=2
    · subst n
      have : k=0 := by omega
      subst k
      exact (row_two_initial hf hr).2.1
    have a := hr.step n (by omega) k
    rw [ih (n+1) (by omega) (by omega), ih n hn (by omega),
      ih (n-1) (by omega) (by omega)] at a
    simpa using a.symm

lemma diag_step (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (n : ℕ) (hn : 3 ≤ n) : r n n = V c w b n * r (n-1) (n-1) := by
  have a := hr.step n hn (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
    lower_zero hf law hr (n+1) (n-1) (by omega) (by omega),
    lower_zero hf law hr n (n-1) (by omega) (by omega)] at a
  simpa using sub_eq_zero.mp (show r n n - V c w b n * r (n-1) (n-1) = 0 by simpa using a.symm)

end
end BinaryHan.Jacobi
