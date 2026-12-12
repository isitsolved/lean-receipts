import Hobbs.R2.HRead

/-! Consistency of the numeric slots used by the rim constraints. -/
namespace Hobbs.RimWord.Model
open Hobbs.Expressions
variable {z : Word} {i j r s n : Nat}

def code (i j : Nat) := max i j * (max i j - 1) / 2 + min i j

theorem pair_bound (hi : i < n) (hj : j < n) (ne : i ≠ j) : code i j < n*(n-1)/2 := by
  have lt : min i j < max i j := by omega
  have l : max i j + 1 ≤ n := by omega
  have b : max i j ≤ n-1 := by omega
  have h := Nat.mul_le_mul l b
  let m := max i j
  have eq : (m+1)*m = m*(m-1)+2*m := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left m (show 1 ≤ m by unfold m; omega)
    rw [Nat.mul_one] at this
    omega
  change (m+1)*m ≤ _ at h
  rw [eq] at h
  change m*(m-1)/2 + min i j < _
  change min i j < m at lt
  omega

theorem code_injective (a : i ≠ j) (b : r ≠ s) (h : code i j = code r s) :
    (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  have same : max i j = max r s := by
    rcases (show max i j < max r s ∨ max i j = max r s ∨ max r s < max i j by omega)
      with t|t|t
    · have := pair_bound (n := max r s) (by omega) (by omega) a
      rw [h,code] at this
      omega
    · exact t
    · have := pair_bound (n := max i j) (by omega) (by omega) b
      rw [← h,code] at this
      omega
  unfold code at h
  rw [same] at h
  omega

theorem encode (z : Word) (v : Nat) (A U : Nat → Nat) (E : Nat → Nat → Nat)
    (Y : Nat → Nat) (sym : ∀ i j, E i j = E j i) :
    ∃ x, Bounded (dim z) x ∧ Reads z x v A U E Y := by
  classical
  let good (t r s : Nat) := r ≠ s ∧ code r s = t
  let f (t : Nat) := if g : ∃ r s, good t r s then
      E (Classical.choose g) (Classical.choose (Classical.choose_spec g)) else 0
  have pair {i j} (ne : i ≠ j) : f (code i j) = E i j := by
    have g : ∃ r s, good (code i j) r s := ⟨i,j,ne,rfl⟩
    rw [show f (code i j) = _ from dif_pos g]
    have u := Classical.choose_spec (Classical.choose_spec g)
    rcases code_injective u.1 ne u.2 with ⟨a,b⟩|⟨a,b⟩
    · rw [b,a]
    · rw [b,a,sym]
  let L := z.order.length
  let B := z.kinds.length
  let R := 1 + 2*L + B
  let y := fun i : Nat => if i = 0 then v else
      if i < 1+L then A (i-1) else
      if i < 1+2*L then U (i-(1+L)) else
      if i < R then Y (i-(1+2*L)) else f (i-R)
  let x := fun i => if i < dim z then ((y i) : Int) else 0
  refine ⟨x,fun i hi => if_neg (by omega),?_⟩
  have d : dim z = R + L*(L-1)/2 := rfl
  have h : R ≤ dim z := by omega
  have r : R = 1+2*L+B := rfl
  constructor
  · change x 0 = _
    simp [x,show 0 < dim z by omega,y]
  · intro i hi
    change i < L at hi
    change x (1+i) = _
    simp [x,y,show 1+i < dim z by omega,hi]
  · intro i hi
    change i < L at hi
    change x (1+L+i) = _
    simp only [x,y,if_pos (show 1+L+i < dim z by omega), if_neg (show 1+L+i ≠ 0 by omega),
      if_neg (show ¬1+L+i < 1+L by omega),if_pos (show 1+L+i < 1+2*L by omega),
      Nat.add_sub_cancel_left]
  · intro i j hi hj ne
    have bd : code i j < L*(L-1)/2 := pair_bound hi hj ne
    have q : x (R+code i j) = (E i j : Int) := by
      simp only [x,y,if_pos (show R+code i j < dim z by omega),
        if_neg (show R+code i j ≠ 0 by omega),if_neg (show ¬ R+code i j < 1+L by omega),
        if_neg (show ¬ R+code i j < 1+2*L by omega), if_neg (show ¬ R+code i j < R by omega),
        Nat.add_sub_cancel_left,pair ne]
    unfold code at q
    rw [← Nat.add_assoc] at q
    exact q
  · intro i hi
    change i < B at hi
    change x (1+2*L+i) = _
    simp only [x,y,if_pos (show 1+2*L+i < dim z by omega), if_neg (show 1+2*L+i ≠ 0 by omega),
      if_neg (show ¬1+2*L+i < 1+L by omega),if_neg (show ¬1+2*L+i < 1+2*L by omega),
      if_pos (show 1+2*L+i < R by omega),Nat.add_sub_cancel_left]

end Hobbs.RimWord.Model
