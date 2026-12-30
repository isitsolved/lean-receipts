import RBridgeRegular
import RBridgeAlgebra

noncomputable section
namespace BinaryHan.Two

def Aligned (s v : State) : Prop := s.t = v.u ∧ v.y = X s

theorem siblings (s : State) (r : ℝ) :
    Aligned (evenStep s r) (oddStep s r) := ⟨rfl,rfl⟩

theorem nextPair (s v : State) (r : ℝ) (hs : Regular s r)
    (hv : Regular v (Q s r)) (h : Aligned s v) :
    Aligned (oddStep s r) (evenStep v (Q s r)) := by
  have he : P v (Q s r) = 8+(X s-2)*R s r := by
    have hz := hs.hz
    unfold P X R
    rw [← h.1]
    field_simp
    ring
  constructor
  · change U (X s) = U v.y
    rw [h.2]
  · have hy := hv.hyp
    rw [h.2] at hy
    change -E (B v.y (P v (Q s r))) (-v.y) =
      2+U (X s)*((-2+(5/2)*(4+(X s-1)*(R s r-1))/(5+(X s-2)*R s r))+2)
    rw [h.2]
    exact evenY_next (X s) (P v (Q s r)) (R s r) hv.hp hy he

namespace Table
variable (T : Table)

theorem aligned (cert : Certified) (n : ℕ) (hn : 2 ≤ n) :
    Aligned (T.s n) (T.s (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 4
    · interval_cases n
      · rw [T.ds2, show 2+1=3 by decide, T.ds3]
        norm_num [Aligned, X]
      · rw [T.ds3, show 3+1=4 by decide, T.ds4]
        norm_num [Aligned, X]
    let m := n/2
    have hm : 2 ≤ m := by unfold m; omega
    rcases (show n=2*m ∨ n=2*m+1 by unfold m; omega) with he | ho
    · rw [he, T.odd m hm, T.even m hm]
      exact siblings _ _
    · have hv := T.regular cert (m+1) (by omega)
      rw [T.next m hm] at hv
      rw [ho, show 2*m+1+1=2*(m+1) by omega, T.odd m hm, T.even (m+1) (by omega), T.next m hm]
      exact nextPair _ _ _ (T.regular cert m hm) hv (ih m (by omega) hm)

def weight (n : ℕ) : ℝ := W (T.s n).u
def beta (n : ℕ) : ℝ := if n=1 then 1 else B (T.s n).y (T.s n).z

theorem weight_pos (cert : Certified) (n : ℕ) (hn : 2 ≤ n) : 0 < T.weight n :=
  div_pos (by norm_num) (T.regular cert n hn).hu

theorem beta_eq (n : ℕ) (hn : 2 ≤ n) :
    T.beta n = B (T.s n).y (T.s n).z := if_neg (by omega)

theorem beta_even (cert : Certified) (n : ℕ) (hn : 2 ≤ n) :
    T.beta (2*n) = BE (T.s n).y (T.s n).z := by
  have h := T.regular cert n hn
  have hp := (T.regular cert (2*n) (by omega)).hyz
  rw [T.even n hn] at hp
  rw [T.beta_eq _ (by omega), T.even n hn]
  exact evenB _ _ (M (T.s n) (T.r n)) h.hyz (denY _ _ h.hp h.hyp) (denZ _ _ h.hmz h.hq) hp

theorem beta_odd (cert : Certified) (n : ℕ) (hn : 2 ≤ n) :
    T.beta (2*n+1) = BO (T.s n).z (T.s n).t := by
  have h := T.regular cert n hn
  have hp := (T.regular cert (2*n+1) (by omega)).hyz
  rw [T.odd n hn] at hp
  rw [T.beta_eq _ (by omega), T.odd n hn]
  exact oddB_aux _ _ (Q (T.s n) (T.r n)) _ _ h.hz h.ht h.hq h.hr
    (oddY _ _ h.hz h.hmz h.hq) rfl hp

theorem weight_even (n : ℕ) (hn : 2 ≤ n) :
    T.weight (2*n) = W (U (T.s n).y) := by
  unfold weight
  rw [T.even n hn]
  rfl

theorem weight_odd (n : ℕ) (hn : 2 ≤ n) :
    T.weight (2*n+1) = W (V (T.s n).z) := by
  unfold weight
  rw [T.odd n hn]
  rfl

end Table
end BinaryHan.Two
