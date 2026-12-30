import RJacBase
import Mathlib.Tactic.LinearCombination

/-! Doubling the shift recurrence, without a polynomial division. -/
namespace BinaryHan.Jacobi

noncomputable section

variable {c : ℝ} {f w b : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

/-- Apply the quadratic shift operator to a row. -/
def L (c : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  x (k+2) + 2*x (k+1) + c*x k

lemma T_step1 (law : Laws c w b) (hr : Rows c f w b r) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    T w r (n+1) k = L c (r (2*n)) k - w n*(T w r n (k+1) + (1-b n)*T w r n k) := by
  rw [even_row law hr n (by omega), odd_row law hr n hn (k+1), odd_row law hr n hn k]
  unfold L
  ring

lemma T_step2 (law : Laws c w b) (hr : Rows c f w b r) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    L c (r (2*n+1)) k =
      T w r (n+1) (k+1) + (1+b n)*T w r (n+1) k -
        w n*((b n)^2+(c-1))*T w r n k := by
  rw [even_row law hr n (by omega) (k+1), even_row law hr n (by omega) k]
  unfold L
  rw [odd_row law hr n hn k]
  ring

lemma L_row (c : ℝ) (w : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (n k : ℕ) :
    L c (r (2*n)) k = L c (T w r n) k - (2-w n)*L c (r (2*n-1)) k := by
  unfold L T
  ring

/-- The Jacobi recurrence with the shift squared. -/
lemma T_step (law : Laws c w b) (hr : Rows c f w b r) (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    T w r (n+1) k = T w r n (k+2) - U c w b n*T w r n k - V c w b n*T w r (n-1) k := by
  have aux := T_step2 law hr (n-1) (by omega) k
  rw [show 2*(n-1)+1=2*n-1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] at aux
  rw [T_step1 law hr n (by omega), L_row, aux]
  unfold L U V
  ring

lemma T_two (law : Laws c w b) (hr : Rows c f w b r) (k : ℕ) :
    T w r 2 k = f (k+4) - 2*f (k+2) + (2-c)*f k := by
  rw [even_row law hr 1 (by decide)]
  change r 3 (k+1) + (1-b 1)*r 3 k + ((b 1)^2+(c-1))*r 2 k = _
  simp only [hr.three, hr.two, law.b1]
  ring

lemma T_three (law : Laws c w b) (hr : Rows c f w b r) (k : ℕ) :
    T w r 3 k = T w r 2 (k+2) + (1+b 1)*T w r 2 k + 4*(c-1)*f k := by
  have aux : L c (r 3) k = T w r 2 (k+1) + (1+b 1)*T w r 2 k +
       4*(c-1)*((b 1)^2+(c-1))*f k := by
    rw [even_row law hr 1 (by decide) (k+1), even_row law hr 1 (by decide) k]
    unfold L
    change r 3 (k+2) + 2*r 3 (k+1) + c*r 3 k =
      (r 3 (k+1+1) + (1-b 1)*r 3 (k+1) + ((b 1)^2+(c-1))*r 2 (k+1)) +
      (1+b 1)*(r 3 (k+1) + (1-b 1)*r 3 k + ((b 1)^2+(c-1))*r 2 k) +
      4*(c-1)*((b 1)^2+(c-1))*f k
    rw [hr.three k]
    ring
  rw [T_step1 law hr 2 (by decide), L_row]
  change L c (T w r 2) k - (2-w 2)*L c (r 3) k -
      w 2*(T w r 2 (k+1)+(1-b 2)*T w r 2 k) = _
  rw [aux]
  unfold L
  linear_combination -T w r 2 k * law.firstU - (4*(c-1)*f k) * law.firstV

end
end BinaryHan.Jacobi
