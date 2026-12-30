import RBridgeDefs

noncomputable section
namespace BinaryHan.Two

def seed2 : State := ⟨-1/5, 4/3, 27/11, 5/12⟩
def seed3 : State := ⟨5/12, 509/132, 1241/1212, 12/25⟩

/-- At index n the stored real coordinate is the preceding value q_(n-1). -/
structure Table where
  s : ℕ → State
  r : ℕ → ℝ
  base2 : s 2 = seed2
  base3 : s 3 = seed3
  start : r 2 = 29/28
  next : ∀ n, 2 ≤ n → r (n+1) = Q (s n) (r n)
  even : ∀ n, 2 ≤ n → s (2*n) = evenStep (s n) (r n)
  odd : ∀ n, 2 ≤ n → s (2*n+1) = oddStep (s n) (r n)

private def raw (n : ℕ) : State × ℝ :=
  if _ : n ≤ 2 then (seed2, 29/28)
  else
    let prev := raw (n-1)
    let par := raw (n/2)
    (if n = 3 then seed3
     else if n%2 = 0 then evenStep par.1 par.2
     else oddStep par.1 par.2, Q prev.1 prev.2)
termination_by n
decreasing_by all_goals omega

def table : Table where
  s n := (raw n).1
  r n := (raw n).2
  base2 := by rw [raw]; simp
  base3 := by rw [raw]; norm_num
  start := by rw [raw]; simp
  next n hn := by
    rw [raw, dif_neg (by omega : ¬ n+1 ≤ 2)]
    simp only [Nat.add_sub_cancel]
  even n hn := by
    rw [raw, dif_neg (by omega : ¬ 2*n ≤ 2)]
    simp only [if_neg (by omega : ¬ 2*n = 3), if_pos (by omega : (2*n)%2=0),
      show 2*n/2 = n by omega]
  odd n hn := by
    rw [raw, dif_neg (by omega : ¬ 2*n+1 ≤ 2)]
    simp only [if_neg (by omega : ¬ 2*n+1 = 3), if_neg (by omega : ¬ (2*n+1)%2=0),
      show (2*n+1)/2 = n by omega]

end BinaryHan.Two
