import Transport
namespace CS
-- Read from left to right. A chosen pair consumes both positions.
inductive Picks (d : Bool) : Word → Nat → Prop
 | empty : Picks d [] 0
 | skip {x w k} : Picks d w k → Picks d (x::w) k
 | take {x y w k} : fits d x (y::w) → Picks d w k → Picks d (x::y::w) (k+1)

variable {d : Bool} {x y k : Nat} {w : Word}
theorem mono (d : Bool) (x : Nat) (w : Word) :
    runs d half w ≤ runs d half (x::w) := by
  by_cases h : fits d x w <;> simp [runs,rest,lead,half,h] <;> omega
theorem hit (h : fits d x (y::w)) :
    runs d half (x::y::w) = runs d half w + 1 := by
  by_cases t : fits d y w <;> simp [runs,rest,lead,half,h,t] <;> omega
theorem miss (h : fits d x w = false) :
    runs d half (x::w) = runs d half w := by simp [runs,rest,lead,half,h]
theorem bound (h : Picks d w k) : k ≤ runs d half w := by
  induction h with
  | empty => exact Nat.zero_le _
  | skip _ ih => exact Nat.le_trans ih (mono _ _ _)
  | take u _ ih => rw [hit u]; omega
theorem attain (d : Bool) (w : Word) : Picks d w (runs d half w) := by
  match w with
  | [] => simp [runs,half,lead,rest]; exact .empty
  | [_] => simp [runs,half,lead,rest,fits]; exact .skip .empty
  | x::y::t =>
    cases h : fits d x (y::t) with
    | false => rw [miss h]; exact .skip (attain d (y::t))
    | true => rw [hit h]; exact .take h (attain d t)
theorem maximum_pairs (d : Bool) (w : Word) :
    Picks d w (runs d half w) ∧ ∀ k, Picks d w k → k ≤ runs d half w :=
  ⟨attain d w,fun _ => bound⟩
end CS
