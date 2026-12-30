import RCore
import Mathlib.Tactic.Positivity

/-! Positive scalar orbits. The second coordinate is the scaled value
  x = -s b, with a = s(c-1) and d = s a. -/
namespace BinaryHan.Scalar
noncomputable section

structure Point where
  w : ℝ
  x : ℝ

def jump (s d w m y : ℝ) : ℝ := s^2*w*(2-w)/(m*(y^2+d))

def mass (d M R : ℝ) : ℝ := R^2+d*M^2

def oddPoint (s a d x p M R : ℝ) : Point :=
  let T := mass d M R
  let N := x^2+d
  ⟨2-M*N/T, ((a-x-s*p)*T+N*R)/(2*T-M*N)⟩

def advance (s a d : ℝ) (u v r : Point) : Point × Point :=
  let k := jump s d u.w r.w r.x
  let M := 2+k
  let R := a+u.x-s*(2-u.w)-k*r.x
  (⟨M,R/M⟩, oddPoint s a d u.x v.w M R)

def orbit (s a d : ℝ) (i j : Point) (n : ℕ) : Point :=
  if n < 4 then if n = 2 then i else j else
    let k := n/2
    let z := advance s a d (orbit s a d i j k) (orbit s a d i j (k+1))
        (orbit s a d i j (2*k-1))
    if n%2 = 0 then z.1 else z.2
termination_by n
decreasing_by all_goals omega

variable {s a d : ℝ} {i j : Point}

theorem atTwo (s a d : ℝ) (i j : Point) : orbit s a d i j 2 = i := by
  rw [orbit]
  simp

theorem atThree (s a d : ℝ) (i j : Point) : orbit s a d i j 3 = j := by
  rw [orbit]
  simp

theorem pair (s a d : ℝ) (i j : Point) (n : ℕ) (hn : 2 ≤ n) :
    (orbit s a d i j (2*n), orbit s a d i j (2*n+1)) =
      advance s a d (orbit s a d i j n) (orbit s a d i j (n+1))
        (orbit s a d i j (2*n-1)) := by
  conv => lhs; lhs; rw [orbit]
  conv => lhs; rhs; rw [orbit]
  simp only [if_neg (show ¬2*n < 4 by omega), if_neg (show ¬2*n+1 < 4 by omega),
    show 2*n/2 = n by omega, show (2*n+1)/2 = n by omega,
    if_pos (show 2*n%2 = 0 by omega), if_neg (show ¬ (2*n+1)%2 = 0 by omega),
    Prod.mk.eta]

theorem cover {k : ℕ} (hk : 2 ≤ k) (P : ℕ → Point → Prop)
    (base : ∀ n, k ≤ n → n < 2*k → P n (orbit s a d i j n))
    (step : ∀ n, k ≤ n → ∀ u v r : Point, P n u → P (n+1) v → P (2*n-1) r →
      P (2*n) (advance s a d u v r).1 ∧ P (2*n+1) (advance s a d u v r).2)
    (n : ℕ) (hn : k ≤ n) : P n (orbit s a d i j n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2*k
    · exact base n hn h
    let m := n/2
    have hm : k ≤ m := by dsimp [m]; omega
    have h2 : 2 ≤ m := by omega
    have hm' : 2*m ≤ n := by dsimp [m]; omega
    have both := step m hm _ _ _ (ih m (by omega) hm)
      (ih (m+1) (by omega) (by omega)) (ih (2*m-1) (by omega) (by omega))
    rw [← pair s a d i j m h2] at both
    by_cases he : n % 2 = 0
    · exact (show 2*m = n by dsimp [m]; omega) ▸ both.1
    · exact (show 2*m+1 = n by dsimp [m]; omega) ▸ both.2

end
end BinaryHan.Scalar
