import Swap
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
variable {s t : Board} {w v : Word} {x y z a : Nat}
def down (s : Board) : Nat → Word → Word
 | 0,w => w
 | k+1,w => down s k (bk s k w)
def up (s : Board) : Nat → Word → Word
 | 0,w => w
 | k+1,w => bk s k (up s k w)
@[simp] theorem ud (s : Board) (k : Nat) (w : Word) : up s k (down s k w)=w := by
  induction k generalizing w <;> simp_all [up,down,bkTwice]
@[simp] theorem du (s : Board) (k : Nat) (w : Word) : down s k (up s k w)=w := by
  induction k <;> simp_all [up,down,bkTwice]
theorem downDes (h : Edge s x y) (k : Nat) (w : Word) :
    down s k w x > down s k w y ↔ w x > w y := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [down,ih,bkDes h]
theorem downSame {r : Spin s t} (k : Nat) (h : Same r w v) : Same r (down s k w) (down t k v) := by
  induction k generalizing w v with
  | zero => exact h
  | succ k ih => exact ih (bkSame h k)
theorem downFreq (s : Board) (k : Nat) (w : Word) (j : Nat) :
    freq s (down s k w) j = freq s w (if j=0 then k else if j≤k then j-1 else j) := by
  induction k generalizing w with
  | zero => simp [down]; split <;> simp_all
  | succ k ih =>
    rw [down,ih,bkFreq]; congr 1; unfold sw; grind
theorem upFreq (s : Board) (k : Nat) (w : Word) (j : Nat) :
    freq s (up s k w) j = freq s w (if j=k then 0 else if j<k then j+1 else j) := by
  have h := downFreq s k (up s k w) (if j=k then 0 else if j<k then j+1 else j)
  rw [du] at h
  rw [h]; congr 1; grind
theorem downOff (hx : x ∉ s) (k : Nat) (w : Word) : down s k w x=w x := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [down,ih,bk,if_neg (fun h => hx h.1)]
theorem upOff (hx : x ∉ s) (k : Nat) (w : Word) : up s k w x=w x := by
  simpa using (downOff hx k (up s k w)).symm
theorem freq_pos (s : Board) (w : Word) (a : Nat) :
    0 < freq s w a ↔ ∃ i ∈ s, w i=a := by
  rw [freq,List.count_pos_iff,List.mem_map]; rfl
theorem rollBound (s : Board) (k : Nat) (w : Word) (h : ∀ i ∈ s, w i ≤ k) :
    (∀ i ∈ s, down s k w i ≤ k) ∧ (∀ i ∈ s, up s k w i ≤ k) := by
  have aux (v : Word) (a : ∀ j, k < j → freq s v j = freq s w j) (i : Nat) (hi : i ∈ s) :
      v i ≤ k := by
    by_cases b : k < v i
    · have f := (freq_pos s v (v i)).mpr ⟨i,hi,rfl⟩
      rw [a _ b] at f
      obtain ⟨j,hj,e⟩ := (freq_pos _ _ _).mp f
      exact e ▸ h j hj
    · omega
  constructor
  · apply aux; intro j hj; rw [downFreq]; congr 1; grind
  · apply aux; intro j hj; rw [upFreq]; congr 1; grind
end
end Orbit
