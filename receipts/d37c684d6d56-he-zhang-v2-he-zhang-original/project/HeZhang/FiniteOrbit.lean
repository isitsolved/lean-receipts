import Std

namespace HeZhang

def advance (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (advance f x n)

theorem advance_add (f : α → α) (x : α) (m n : Nat) :
    advance f x (m+n) = advance f (advance f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem advance_comm (f : α → α) (x : α) (n : Nat) :
    advance f (f x) n = f (advance f x n) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg f ih

/-- An infinite sequence in a listed finite set repeats a value. -/
private theorem repeat_value (alphabet : List α) (seq : Nat → α)
    (covers : ∀ i, seq i ∈ alphabet) : ∃ i j, i < j ∧ seq i = seq j := by
  classical
  by_cases early : ∃ j, seq 0 = seq (j+1)
  · obtain ⟨j, h⟩ := early
    exact ⟨0, j+1, by omega, h⟩
  · have tailCovers (i : Nat) : seq (i+1) ∈ alphabet.erase (seq 0) := by
      apply (List.mem_erase_of_ne _).mpr (covers _)
      exact fun h => early ⟨i, h.symm⟩
    obtain ⟨i, j, hlt, heq⟩ := repeat_value (alphabet.erase (seq 0)) (fun n => seq (n+1)) tailCovers
    exact ⟨i+1, j+1, by omega, heq⟩
termination_by alphabet.length
decreasing_by
  classical
  rw [List.length_erase_of_mem (covers 0)]
  have := List.length_pos_of_mem (covers 0)
  omega

/-- An injective self-map of a finite set returns every point to itself. -/
theorem finite_return (alphabet : List α) (covers : ∀ x, x ∈ alphabet)
    (f : α → α) (inj : ∀ {x y}, f x = f y → x = y) (x : α) :
    ∃ n, 0 < n ∧ advance f x n = x := by
  obtain ⟨i,j,lt,eq⟩ := repeat_value alphabet (advance f x) (fun n => covers _)
  have cancel (k : Nat) {a b : α} (e : advance f a k = advance f b k) : a = b := by
    induction k with
    | zero => exact e
    | succ k ih => exact ih (inj e)
  refine ⟨j-i, by omega, cancel i ?_⟩
  rw [← advance_add, show j-i+i = j by omega]
  exact eq.symm

end HeZhang
