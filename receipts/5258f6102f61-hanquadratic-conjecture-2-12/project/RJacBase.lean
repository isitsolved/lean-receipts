import RCore

/-!
A shift form of the Jacobi recurrence. Rows are functions of the column index.
This allows a first pivot block of order two, even though the initial moment vanishes.
-/
namespace BinaryHan.Jacobi

noncomputable section

variable {c : ℝ} {f w b : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

/-- The two scalar coefficients at an index. -/
def U (c : ℝ) (w b : ℕ → ℝ) (n : ℕ) : ℝ :=
  w n * (1 - b n) - c + (2 - w n) * (1 + b (n-1))

def V (c : ℝ) (w b : ℕ → ℝ) (n : ℕ) : ℝ :=
  -((2 - w n) * w (n-1) * ((b (n-1))^2 + (c-1)))

lemma U_two (law : Laws c w b) : U c w b 2 = -1-b 1 := by
  unfold U
  rw [law.firstU]
  norm_num
  ring

lemma U_even (law : Laws c w b) (n : ℕ) (hn : 2 ≤ n) :
    U c w b (2*n) = w n - 1 - b n := by
  unfold U
  rw [law.evenU n hn]
  ring

lemma V_even (law : Laws c w b) (n : ℕ) (hn : 2 ≤ n) :
    V c w b (2*n) = w n * (2-w n) := by
  unfold V
  rw [law.evenV n hn, neg_neg]

lemma U_odd (law : Laws c w b) (n : ℕ) (hn : 1 ≤ n) :
    U c w b (2*n+1) = 1 + b n - w (n+1) := by
  unfold U
  rw [Nat.add_sub_cancel, law.oddU n hn]
  ring

lemma V_odd (law : Laws c w b) (n : ℕ) (hn : 1 ≤ n) :
    V c w b (2*n+1) = -((b n)^2 + (c-1)) := by
  unfold V
  rw [Nat.add_sub_cancel, law.oddV n hn]

/-- The first two rows are left unchanged.  All later rows have leading
coefficient one in the shifts of the input sequence. -/
structure Rows (c : ℝ) (f w b : ℕ → ℝ) (r : ℕ → ℕ → ℝ) : Prop where
  first : ∀ k, r 0 k = f k
  second : ∀ k, r 1 k = f (k+1)
  two : ∀ k, r 2 k = f (k+2) - 2*f (k+1) + (2-c)*f k
  three : ∀ k, r 3 k = r 2 (k+1) + (1+b 1)*r 2 k + 4*(c-1)*f k
  step : ∀ n, 3 ≤ n → ∀ k,
    r (n+1) k = r n (k+1) - U c w b n * r n k - V c w b n * r (n-1) k

def row (c : ℝ) (f w b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | 1 => fun k => f (k+1)
  | 2 => fun k => f (k+2) - 2*f (k+1) + (2-c)*f k
  | 3 => fun k => row c f w b 2 (k+1) + (1+b 1)*row c f w b 2 k + 4*(c-1)*f k
  | n+4 => fun k => row c f w b (n+3) (k+1) - U c w b (n+3)*row c f w b (n+3) k -
      V c w b (n+3)*row c f w b (n+2) k

theorem row_spec (c : ℝ) (f w b : ℕ → ℝ) : Rows c f w b (row c f w b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; simp only [row]
  · intro k; simp only [row]
  · intro k; simp only [row]
  · intro k; simp only [row]
  · intro n hn k
    obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    rw [show m+3-1 = m+2 by omega, show m+3+1 = m+4 by omega, row]

/-- The combination of consecutive rows that equals a doubled shift. -/
def T (w : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  r (2*n) k + (2-w n)*r (2*n-1) k

lemma odd_row (law : Laws c w b) (hr : Rows c f w b r) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    r (2*n+1) k = r (2*n) (k+1) + (1+b n)*r (2*n) k - w n * T w r n k := by
  rw [hr.step (2*n) (by omega), U_even law n hn, V_even law n hn]
  unfold T
  ring

lemma even_row (law : Laws c w b) (hr : Rows c f w b r) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    T w r (n+1) k = r (2*n+1) (k+1) + (1-b n)*r (2*n+1) k +
      ((b n)^2+(c-1))*r (2*n) k := by
  unfold T
  rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.add_sub_cancel, hr.step (2*n+1) (by omega),
    U_odd law n hn, V_odd law n hn, Nat.add_sub_cancel]
  ring

end
end BinaryHan.Jacobi
