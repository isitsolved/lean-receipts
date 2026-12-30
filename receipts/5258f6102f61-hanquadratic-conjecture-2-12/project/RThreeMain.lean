import RThreeCases
import RLargeLaws

namespace BinaryHan.Three
open BinaryHan.Scalar
noncomputable section

def slot : ℕ → Point → Prop
  | 0 => Tile 1679 2198 1103 2724
  | 1 => Tile 1262 1756 (-824) 681
  | 2 => Tile 2091 2369 98 1230
  | _ => Tile 1363 1755 (-472) 711

def Valid (n : ℕ) (u : Point) : Prop := slot (n%4) u

private theorem transition (n : ℕ) (hn : 3 ≤ n) (u v r : Point)
    (hu : Valid n u) (hv : Valid (n+1) v) (hr : Valid (2*n-1) r) :
    Valid (2*n) (advance 1 2 2 u v r).1 ∧ Valid (2*n+1) (advance 1 2 2 u v r).2 := by
  unfold Valid at *
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h|h|h|h
  · rw [h] at hu
    rw [show (n+1)%4 = 1 by omega] at hv
    rw [show (2*n-1)%4 = 3 by omega] at hr
    rw [show (2*n)%4 = 0 by omega,show (2*n+1)%4 = 1 by omega]
    exact case0 u v r hu hv hr
  · rw [h] at hu
    rw [show (n+1)%4 = 2 by omega] at hv
    rw [show (2*n-1)%4 = 1 by omega] at hr
    rw [show (2*n)%4 = 2 by omega,show (2*n+1)%4 = 3 by omega]
    exact case1 u v r hu hv hr
  · rw [h] at hu
    rw [show (n+1)%4 = 3 by omega] at hv
    rw [show (2*n-1)%4 = 3 by omega] at hr
    rw [show (2*n)%4 = 0 by omega,show (2*n+1)%4 = 1 by omega]
    exact case2 u v r hu hv hr
  · rw [h] at hu
    rw [show (n+1)%4 = 0 by omega] at hv
    rw [show (2*n-1)%4 = 1 by omega] at hr
    rw [show (2*n)%4 = 2 by omega,show (2*n+1)%4 = 3 by omega]
    exact case3 u v r hu hv hr

private theorem positive {n : ℕ} {u : Point} (h : Valid n u) : 0 < u.w := by
  unfold Valid at h
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with k|k|k|k
  all_goals
    rw [k] at h
    apply lt_of_lt_of_le _ h.1.1
    norm_num [milli]

private def i : Point := ⟨98/41,-75/392⟩
private def j : Point := ⟨11248/7633,20267/115292⟩

private theorem start : Start 3 1 i j := by
  constructor <;> norm_num [i,j]

set_option maxHeartbeats 1200000 in
private theorem bases (n : ℕ) (hn : 3 ≤ n) (hm : n < 2*3) :
    Valid n (orbit 1 2 2 i j n) := by
  have e := pair 1 2 2 i j 2 (by omega)
  change (orbit 1 2 2 i j 4,orbit 1 2 2 i j 5) =
    advance 1 2 2 (orbit 1 2 2 i j 2) (orbit 1 2 2 i j 3) (orbit 1 2 2 i j 3) at e
  rw [atTwo,atThree] at e
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl
  · rw [atThree]
    norm_num [Valid,slot,Tile,Band,milli,j]
  · have h : orbit 1 2 2 i j 4 = (advance 1 2 2 i j j).1 := congrArg Prod.fst e
    rw [h]
    norm_num [Valid,slot,Tile,Band,milli,i,j,advance,jump]
  · have h : orbit 1 2 2 i j 5 = (advance 1 2 2 i j j).2 := congrArg Prod.snd e
    rw [h]
    norm_num [Valid,slot,Tile,Band,milli,i,j,advance,jump,oddPoint,mass]

theorem result : ∃ w b, Laws 3 w b := by
  apply toLaws (a:=2) (d:=2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) start
  intro n hn
  by_cases h : n = 2
  · subst n
    rw [atTwo]
    norm_num [i]
  · exact positive (cover (k:=3) (by omega) Valid bases transition n (by omega))

end
end BinaryHan.Three

namespace BinaryHan
theorem laws_three : ∃ w b, Laws 3 w b := Three.result
end BinaryHan
